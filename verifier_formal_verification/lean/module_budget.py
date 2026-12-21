#!/usr/bin/env python3
"""Module build budget (docs/shared/lean-strategies.md 2): every module of ours compiles in at most 30 s of CPU on the
reference machine. `check` first times a pinned calibration file and scales the limit by its CPU time here / on the
reference machine (CALIBRATION_* below; README "Build budget").

The metric is the CPU time (user + sys) of the module's `lean` process, compiled alone with its imports built.
Not wall time: wall time under parallel load is off by 2-4x, and a module that elaborates in parallel can finish
in less wall time than it costs. CPU time barely depends on load; what remains (threads on efficiency cores, shared
caches) only inflates it, so a module under budget under load is under budget alone.

Three stages, each paying only for what the previous one could not settle:
  1. `build <lake build args>`: runs `lake build` while sampling (ps, every 0.5 s) the CPU time of each `lean`
     process compiling one of our files. Free: the build runs anyway. `watch` samples the same way beside a `lake
     build` started by someone else (a development wrapper around `lake`; not CI), so narrow builds fill the ledger.
     A row is written only for a module whose trace Lake rewrote after its process was first seen.
  2. `check`: every module of ours (`SRC_DIRS`; verify.sh builds them all) is looked up in
     a ledger keyed by (module, Lake input hash `depHash`). The input hash covers the source and every import, so
     an entry is valid exactly as long as Lake would not rebuild the module. A module without an entry (restored
     from Lake's artifact cache, or built outside verify.sh) is compiled again outside Lake, several at a time,
     with exact CPU from wait4.
  3. A module over budget in 1 or 2 is compiled again alone, up to twice; the minimum is its time. Over budget
     alone fails the check.
`check` also writes the unused-code report, `.lake/unused-proofs.txt`: the declarations of proof/ that no claim's
proof and no spec declaration reaches (listed by budget_unused.lean when Lake builds it), per module with its CPU time,
and prints one summary line. A report: it never fails the check.
Stage 1 and stage 2 times of a short module are not comparable: a statement-only module costs ~3 s of CPU in stage 2
(two thirds sys time, mapping its ~4200 imported .olean files) where stage 1's sampling read ~2 s (same on Lean 4.34.1
and 4.35.0, measured alone).
The ledger is shared by the worktrees that share Lake's artifact cache (next to it, never inside), so a module
is measured once per input hash on this machine. Without the cache (or with the ledger lost) stage 2 measures
every module once: about a cold build's CPU.

Usage (from verifier_formal_verification/lean; verify.sh runs both):
  module_budget.py build <lake build targets>
  module_budget.py check [--jobs N] [--table FILE]
  module_budget.py time <Module>...   (one module alone, no ledger: before/after a change)
  module_budget.py watch <stop file> <pid>   (beside a `lake build`: until the file exists or pid exits)
Environment: MODULE_BUDGET_S (default 30), MODULE_BUDGET_LEDGER (ledger path), MODULE_BUDGET_JOBS (default 4).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
# Our Lake source directories (`srcDir`s, relative to lean/); `NOT_MODULES`: files below them that `lake build` does
# not build: the generators' Lean scripts (run with `lake env lean`). `lake comparator`'s files (generated/comparator/,
# written by safety/gen/comparator.sh and built only by independent-verify.sh) are in no directory listed here.
SRC_DIRS = ("spec", "proof", "safety", "generated/verifier-binaries", "generated/expected-outputs")
NOT_MODULES = ("proof/gen", "safety/gen")
# Modules of ours directly in lean/ (library BudgetUnused); budget_calibration.lean is not one (no library builds it)
TOP_MODULES = ("budget_unused",)
BUILD = ROOT / ".lake" / "build"
BUDGET = float(os.environ.get("MODULE_BUDGET_S", "30"))
# The budget is CPU time on the reference machine. The check scales it by a pinned calibration workload's CPU time
# here / there (budget_calibration.lean, Lean core only): a machine twice as slow per core gets 60 s.
CALIBRATION = ROOT / "budget_calibration.lean"
CALIBRATION_SHA256 = "45aa2de95e7e061ea316fc116e4524448eb8f99c881f36fc4373411f5985781d"
# Lowest of 8 runs of `calibrate` (three copies at once, as `check` runs it) on the reference machine: 2.62-3.01 s
# (Lean 4.37.0, 2026-12-16; 2.97-3.07 s on Lean 4.35.0). Toolchain-dependent: re-measure on each upgrade.
CALIBRATION_REFERENCE_S = 2.6
CALIBRATION_REFERENCE_MACHINE = "Apple M3 Max, 14 cores, macOS arm64, Lean 4.37.0 (2026-12-16)"
CALIBRATION_REFERENCE_ID = "Darwin arm64 Apple M3 Max 14"
CALIBRATION_CLAMP = (0.5, 4.0)
# On the reference machine itself the factor is 1 by definition; load and thermal throttling inflate the measurement
# (seen 1.0-1.23 there), so it is capped at 1.05.
CALIBRATION_REFERENCE_CAP = 1.05


def machine_id() -> str:
    import platform
    brand = ""
    if platform.system() == "Darwin":
        brand = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()
    else:
        try:
            brand = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")
        except OSError:
            pass
    return f"{platform.system()} {platform.machine()} {brand} {os.cpu_count()}"


def ledger_path() -> Path:
    if p := os.environ.get("MODULE_BUDGET_LEDGER"):
        return Path(p)
    cache = os.environ.get("LAKE_CACHE_DIR")
    if cache and os.environ.get("LAKE_ARTIFACT_CACHE", "").lower() in ("1", "true"):
        c = Path(cache.rstrip("/"))
        return c.parent / (c.name + ".module-cpu.tsv")
    return ROOT / ".lake" / "module-cpu.tsv"


def ledger_append(rows: list[tuple[str, str, float, str]]) -> None:
    """One short line per write with O_APPEND: concurrent writers (two build slots) do not interleave."""
    p = ledger_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(p, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
    try:
        for mod, h, cpu, how in rows:
            os.write(fd, f"{mod}\t{h}\t{cpu:.1f}\t{how}\t{int(time.time())}\n".encode())
    finally:
        os.close(fd)


def ledger_read() -> dict[tuple[str, str], dict[str, list[float]]]:
    out: dict[tuple[str, str], dict[str, list[float]]] = {}
    p = ledger_path()
    if not p.exists():
        return out
    for line in p.read_text().splitlines():
        f = line.split("\t")
        if len(f) < 4:
            continue
        try:
            out.setdefault((f[0], f[1]), {}).setdefault(f[3], []).append(float(f[2]))
        except ValueError:
            continue
    return out


def src_of(mod: str) -> Path | None:
    rel = Path(*mod.split(".")).with_suffix(".lean")
    if mod in TOP_MODULES:
        return ROOT / rel
    for d in SRC_DIRS:
        if (ROOT / d / rel).exists():
            return ROOT / d / rel
    return None


def mod_of(path: Path) -> str | None:
    try:
        rel = path.resolve().relative_to(ROOT)
    except ValueError:
        return None
    if rel.suffix != ".lean" or any(rel.is_relative_to(x) for x in NOT_MODULES):
        return None
    if len(rel.parts) == 1 and rel.stem in TOP_MODULES:
        return rel.stem
    d = next((d for d in SRC_DIRS if rel.is_relative_to(d)), None)
    return ".".join(rel.relative_to(d).with_suffix("").parts) if d else None


def all_modules() -> list[str]:
    return sorted([m for d in SRC_DIRS for p in (ROOT / d).rglob("*.lean") if (m := mod_of(p))] + list(TOP_MODULES))


def targets() -> list[str]:
    """Every module of ours (`SRC_DIRS`): `verify.sh` builds them all (no unused Lean, docs/lean-strategies.md 2.6)."""
    return all_modules()


def dep_hash(mod: str) -> str | None:
    t = BUILD / "lib" / "lean" / Path(*mod.split(".")).with_suffix(".trace")
    try:
        return json.loads(t.read_text())["depHash"]
    except (OSError, ValueError, KeyError):
        return None


# ---------------------------------------------------------------- stage 1: sample the build


def cpu_secs(t: str) -> float:
    d = 0
    if "-" in t:
        dd, t = t.split("-", 1)
        d = int(dd)
    s = 0.0
    for x in t.split(":"):
        s = s * 60 + float(x)
    return d * 86400 + s


def sample(stop: threading.Event, seen: dict[str, float], first: dict[str, float]) -> None:
    """Every 0.5 s: the CPU time (`ps` TIME: user + sys, all threads) of each `lean` process compiling one of our
    files, the largest value read per file, and when the process was first seen."""
    roots = tuple(str(ROOT / d) + "/" for d in SRC_DIRS) + tuple(str(ROOT / m) + ".lean" for m in TOP_MODULES)
    while not stop.is_set():
        now = time.time()
        try:
            ps = subprocess.run(["ps", "-axo", "time=,command="], capture_output=True, text=True).stdout
        except OSError:
            ps = ""
        for line in ps.splitlines():
            f = line.split()
            if len(f) < 3 or not f[1].endswith("/bin/lean"):
                continue
            src = next((a for a in f[2:] if a.endswith(".lean")), None)
            if src and src.startswith(roots):
                seen[src] = max(seen.get(src, 0.0), cpu_secs(f[0]))
                first.setdefault(src, now)
        stop.wait(0.5)


def record_compiled(seen: dict[str, float], first: dict[str, float]) -> int:
    """Ledger rows (kind `build`) for the modules sampled while Lake compiled them. Only a module whose trace Lake wrote
    after its `lean` process was first seen counts: a compile that failed or was interrupted leaves the previous trace,
    whose input hash is not the one compiled."""
    rows = []
    for src, cpu in seen.items():
        mod = mod_of(Path(src))
        if not mod:
            continue
        t = BUILD / "lib" / "lean" / Path(*mod.split(".")).with_suffix(".trace")
        try:
            written = t.stat().st_mtime
            d = json.loads(t.read_text())
        except (OSError, ValueError):
            continue
        h = d.get("depHash")
        if not h or d.get("synthetic") or written < first[src]:
            continue
        rows.append((mod, h, cpu, "build"))
    if rows:
        ledger_append(rows)
    return len(rows)


def cmd_build(args: list[str]) -> int:
    seen: dict[str, float] = {}
    first: dict[str, float] = {}
    stop = threading.Event()
    th = threading.Thread(target=sample, args=(stop, seen, first), daemon=True)
    th.start()
    log = ROOT / ".lake" / f"verify-build-{args[0] if args else 'default'}.log"
    # MODULE_BUDGET_SAMPLING: a development `lake` wrapper that samples builds itself (`watch`) leaves this one alone
    env = dict(os.environ, MODULE_BUDGET_SAMPLING="1")
    with open(log, "w") as f:
        rc = subprocess.run(["lake", "build", *args], stdout=f, stderr=subprocess.STDOUT, cwd=ROOT, env=env).returncode
    stop.set()
    th.join()
    n = record_compiled(seen, first)
    tail = log.read_text().splitlines()[-1:] or [""]
    print(tail[0])
    print(f"budget: {n} modules compiled and timed (log: {log.relative_to(ROOT)})")
    if rc != 0:
        print("\n".join(l for l in log.read_text().splitlines() if "error" in l)[-4000:])
    return rc


def cmd_watch(stop_file: str, pid: int) -> int:
    """Stage 1 for a `lake build` run outside verify.sh: a development wrapper around `lake` starts this beside the
    build (never in CI). Samples like `build` until `stop_file` exists or process `pid` (the wrapper) is gone, then
    records what Lake compiled. Never fails the build: errors are reported and ignored."""
    seen: dict[str, float] = {}
    first: dict[str, float] = {}
    stop = threading.Event()
    th = threading.Thread(target=sample, args=(stop, seen, first), daemon=True)
    th.start()

    def running() -> bool:
        try:
            os.kill(pid, 0)
        except OSError:
            return False
        return not os.path.exists(stop_file)

    try:
        while running():
            time.sleep(0.5)
        stop.set()
        th.join()
        n = record_compiled(seen, first)
        if n:
            print(f"budget: {n} modules compiled and timed (ledger {ledger_path()})", file=sys.stderr)
    except Exception as e:  # noqa: BLE001
        print(f"budget: not recorded: {e!r}", file=sys.stderr)
    return 0


# ---------------------------------------------------------------- stages 2 and 3: measure outside Lake


def lean_env() -> tuple[str, dict[str, str]]:
    out = subprocess.run(["lake", "env", "printenv"], capture_output=True, text=True, cwd=ROOT, check=True).stdout
    env = dict(os.environ)
    for line in out.splitlines():
        k, _, v = line.partition("=")
        if k in ("LEAN_PATH", "LEAN_SYSROOT", "PATH", "LEAN", "LAKE", "LAKE_HOME", "DYLD_LIBRARY_PATH"):
            env[k] = v
    lean = shutil.which("lean", path=env["PATH"]) or "lean"
    return lean, env


def compile_alone(mod: str, lean: str, env: dict[str, str], tmp: Path) -> tuple[float, int, str]:
    """Compile like Lake does (olean, ilean and C outputs, into a scratch dir). Returns (CPU s, exit code, output)."""
    o = tmp / mod
    args = [lean, str(src_of(mod)), "-o", f"{o}.olean", "-i", f"{o}.ilean", "-c", f"{o}.c"]
    res = run_timed(args, env)
    for ext in (".olean", ".ilean", ".c"):
        try:
            os.unlink(f"{o}{ext}")
        except OSError:
            pass
    return res


def run_timed(args: list[str], env: dict[str, str]) -> tuple[float, int, str]:
    """Run a process; (its CPU time from wait4, exit code, output)."""
    p = subprocess.Popen(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out_chunks: list[bytes] = []
    reader = threading.Thread(target=lambda: out_chunks.append(p.stdout.read()), daemon=True)
    reader.start()
    _, status, ru = os.wait4(p.pid, 0)
    reader.join()
    p.returncode = os.waitstatus_to_exitcode(status)
    return ru.ru_utime + ru.ru_stime, p.returncode, b"".join(out_chunks).decode(errors="replace")


def calibrate(lean: str, env: dict[str, str], tmp: Path) -> tuple[float, float]:
    """(this machine's calibration CPU time, the limit's scale factor). The lowest of three runs (a run can land on an
    efficiency core or a throttled one); on the reference machine the factor is at most CALIBRATION_REFERENCE_CAP."""
    import hashlib
    if hashlib.sha256(CALIBRATION.read_bytes()).hexdigest() != CALIBRATION_SHA256:
        raise RuntimeError(f"{CALIBRATION.name} changed: measure a new CALIBRATION_REFERENCE_S and pin its sha256")
    # the three runs at once (single-threaded elaboration; CPU time, not wall time, is what counts)
    results: list[tuple[float, int, str]] = []

    def one(k: int) -> None:
        o = tmp / f"calibration{k}"
        results.append(run_timed([lean, str(CALIBRATION), "-o", f"{o}.olean", "-i", f"{o}.ilean", "-c", f"{o}.c"], env))

    ths = [threading.Thread(target=one, args=(k,)) for k in range(3)]
    for t in ths:
        t.start()
    for t in ths:
        t.join()
    for cpu, rc, out in results:
        if rc != 0:
            raise RuntimeError(f"calibration failed to compile:\n{out[-2000:]}")
    best = min(cpu for cpu, _, _ in results)
    lo, hi = CALIBRATION_CLAMP
    if machine_id() == CALIBRATION_REFERENCE_ID:
        hi = CALIBRATION_REFERENCE_CAP
    return best, min(hi, max(lo, best / CALIBRATION_REFERENCE_S))


def verdict(entries: dict[str, list[float]]) -> tuple[float, str]:
    if "alone" in entries:
        return min(entries["alone"]), "alone"
    best = min((min(v), k) for k, v in entries.items())
    return best


def cmd_check(jobs: int, table: Path | None) -> int:
    mods = targets()
    hashes = {m: dep_hash(m) for m in mods}
    unbuilt = [m for m, h in hashes.items() if h is None]
    if unbuilt:
        print(f"budget: FAIL {len(unbuilt)} target modules have no build trace (build first): {unbuilt[:5]}")
        return 1
    led = ledger_read()
    missing = [m for m in mods if (m, hashes[m]) not in led]
    lean, env = lean_env()
    tmp = Path(tempfile.mkdtemp(prefix="module-budget-"))
    failed: list[str] = []
    try:
        cal, scale = calibrate(lean, env, tmp)
        limit = BUDGET * scale
        print(f"budget: calibration {cal:.1f} s CPU on {machine_id()} (reference {CALIBRATION_REFERENCE_S:g} s on "
              f"{CALIBRATION_REFERENCE_MACHINE}): limit {BUDGET:g} s x {scale:.2f} = {limit:.1f} s", flush=True)
        if missing:
            print(f"budget: measuring {len(missing)} modules not in the ledger ({jobs} at a time)", flush=True)
            lock = threading.Lock()
            queue = list(missing)
            done = [0]

            def worker() -> None:
                while True:
                    with lock:
                        if not queue:
                            return
                        m = queue.pop(0)
                    cpu, rc, out = compile_alone(m, lean, env, tmp)
                    with lock:
                        done[0] += 1
                        if rc != 0:
                            failed.append(m)
                            print(f"budget: {m} failed to compile:\n{out[-2000:]}", flush=True)
                            continue
                        ledger_append([(m, hashes[m], cpu, "par" if jobs > 1 else "alone")])
                        led.setdefault((m, hashes[m]), {}).setdefault("par" if jobs > 1 else "alone", []).append(cpu)
                        if done[0] % 50 == 0:
                            print(f"budget: {done[0]}/{len(missing)}", flush=True)

            ths = [threading.Thread(target=worker) for _ in range(max(1, jobs))]
            for t in ths:
                t.start()
            for t in ths:
                t.join()
        if failed:
            print(f"budget: FAIL {len(failed)} modules did not compile outside Lake")
            return 1
        # stage 3: anything over budget that was not timed alone, alone, up to twice
        for m in mods:
            for _ in range(2):
                cpu, how = verdict(led[(m, hashes[m])])
                if cpu <= limit or (how == "alone" and len(led[(m, hashes[m])]["alone"]) >= 2):
                    break
                print(f"budget: re-timing {m} alone ({cpu:.1f} s {how})", flush=True)
                c, rc, out = compile_alone(m, lean, env, tmp)
                if rc != 0:
                    print(f"budget: {m} failed to compile:\n{out[-2000:]}")
                    return 1
                ledger_append([(m, hashes[m], c, "alone")])
                led[(m, hashes[m])].setdefault("alone", []).append(c)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    rows = sorted(((verdict(led[(m, hashes[m])]), m) for m in mods), reverse=True)
    if table:
        with open(table, "w") as f:
            f.write("module\tcpu_s\tmeasured\n")
            for (cpu, how), m in rows:
                f.write(f"{m}\t{cpu:.1f}\t{how}\n")
            f.write(f"# limit {limit:.1f} s = {BUDGET:g} s x {scale:.2f} (calibration {cal:.1f} s, reference "
                    f"{CALIBRATION_REFERENCE_S:g} s)\n")
    try:
        unused_report({m: cpu for (cpu, _), m in rows})
    except Exception as e:  # noqa: BLE001 (a report: never fails the check)
        print(f"unused in proof/: not reported: {e!r}")
    over = [(c, m) for (c, _), m in rows if c > limit]
    n15 = sum(1 for (c, _), _ in rows if c > 15)
    n10 = sum(1 for (c, _), _ in rows if c > 10)
    top = ", ".join(f"{m} {c:.1f}" for (c, _), m in rows[:3])
    print(f"budget: {len(mods)} modules, CPU > 10 s: {n10}, > 15 s: {n15}, > {limit:.1f} s: {len(over)}; top: {top}")
    if over:
        for c, m in over:
            print(f"  over budget: {m} {c:.1f} s CPU alone")
        print(f"budget: FAIL {len(over)} modules over {limit:.1f} s ({BUDGET:g} s on the reference machine; "
              "lean-strategies.md 2: restructure, do not raise)")
        return 1
    return 0


# ---------------------------------------------------------------- the unused-code report


UNUSED_DATA = ROOT / ".lake" / "budget-unused.tsv"  # written by budget_unused.lean when Lake builds it
UNUSED_LIST = ROOT / ".lake" / "unused-proofs.txt"


def generator_of(mod: str) -> str | None:
    """The generator under proof/gen/ that wrote this module, as its header says (None: written by hand)."""
    src = src_of(mod)
    if src is None:
        return None
    with open(src) as f:
        head = "".join(f.readline() for _ in range(20))
    m = re.search(r"(?i)generated by (?:lean/)?proof/gen/([\w.]+)", head)
    return m.group(1) if m else None


def unused_report(cpu: dict[str, float]) -> None:
    """The declarations of proof/ that no claim's proof and no spec declaration reaches (budget_unused.lean): writes
    UNUSED_LIST, a table by module then the full list, and prints one summary line. Never fails."""
    if not UNUSED_DATA.exists():
        print(f"unused in proof/: no data ({UNUSED_DATA.relative_to(ROOT.parent)} is missing: Lake restored "
              "budget_unused from its cache; delete its build output and rebuild for the list)")
        return
    counts: dict[str, tuple[int, int]] = {}
    unused: dict[str, list[str]] = {}
    for line in UNUSED_DATA.read_text().splitlines():
        f = line.split("\t")
        if f[0] == "count" and len(f) == 4:
            counts[f[1]] = (int(f[2]), int(f[3]))
        elif f[0] == "unused" and len(f) == 3:
            unused.setdefault(f[1], []).append(f[2])
    decode = other_gen = hand = 0
    for mod, names in unused.items():
        gen = generator_of(mod)
        if gen is None:
            hand += len(names)
        elif gen == "words.sh" and mod.startswith("Proof.RV.Code."):
            n = sum(1 for x in names if x.rsplit(".", 1)[-1].startswith("decode_"))
            decode += n
            other_gen += len(names) - n
        else:
            other_gen += len(names)
    order = sorted(counts, key=lambda m: (-counts[m][0], m))
    with open(UNUSED_LIST, "w") as out:
        out.write("# The declarations of proof/ that no claim's proof and no spec declaration reaches "
                  "(budget_unused.lean)\n# module\tunused / total\tmodule CPU in s\n")
        for m in order:
            if counts[m][0]:
                c = f"{cpu[m]:.1f}" if m in cpu else "?"
                out.write(f"{m}\t{counts[m][0]} / {counts[m][1]}\t{c}\n")
        for m in order:
            if m in unused:
                out.write(f"\n## {m} ({generator_of(m) or 'by hand'})\n")
                out.writelines(f"{x}\n" for x in sorted(unused[m]))
    parts = [f"{hand:,} hand-written lemmas and definitions",
             f"{decode:,} generated instruction-decoding facts for the binaries"]
    if other_gen:
        parts.append(f"{other_gen:,} other generated declarations")
    print(f"unused in proof/: {', '.join(parts)} (list: {UNUSED_LIST.relative_to(ROOT.parent)})")


def cmd_time(mods: list[str]) -> int:
    """Time modules alone (imports must be built), without the ledger: for profiling a change."""
    lean, env = lean_env()
    tmp = Path(tempfile.mkdtemp(prefix="module-budget-"))
    rc = 0
    try:
        for m in mods:
            if src_of(m) is None:
                print(f"{m}: no such module")
                rc = 1
                continue
            cpu, r, out = compile_alone(m, lean, env, tmp)
            if r != 0:
                print(out[-3000:])
                rc = 1
            print(f"{m}\t{cpu:.1f} s CPU" + ("" if r == 0 else " (FAILED)"), flush=True)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return rc


def main() -> int:
    if len(sys.argv) > 1 and sys.argv[1] == "build":
        return cmd_build(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == "watch":
        return cmd_watch(sys.argv[2], int(sys.argv[3]))
    if len(sys.argv) > 1 and sys.argv[1] == "time":
        return cmd_time(sys.argv[2:])
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["check"])
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("MODULE_BUDGET_JOBS", "4")))
    ap.add_argument("--table", type=Path, default=ROOT / ".lake" / "module-budget.tsv")
    a = ap.parse_args()
    return cmd_check(a.jobs, a.table)


if __name__ == "__main__":
    sys.exit(main())
