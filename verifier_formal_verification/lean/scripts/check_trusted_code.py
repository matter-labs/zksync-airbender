#!/usr/bin/env python3
"""Source scan (verify.sh) for what `human/Human/Trust.lean` promises and the environment check
(`check/TrustCheck.lean`) cannot see, since it reads only the declarations the build produced:
1. no source of ours (`human/`, `slop/`, `test/`, `check/`, `image/`) declares an axiom, uses `sorry`, native
   evaluation, `bv_decide`, or adds declarations without the kernel (`skipKernelTC`, `addDeclWithoutChecking`);
2. `unsafe`, `partial`, `implemented_by` and `extern` occur only in `Trust.tacticModules`, and each listed module uses
   one (string literals count: tactic code can emit them as code);
3. `human/` defines no command, elaborator or macro (they could add declarations that are not in its source text).
Comments are skipped."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DIRS = ('human', 'slop', 'test', 'check', 'image')
FORBIDDEN = re.compile(r'\b(?:axiom|sorry|native_decide|bv_decide|skipKernelTC|addDeclWithoutChecking)\b')
RESTRICTED = re.compile(r'\b(?:unsafe|partial|implemented_by|extern)\b')
COMMANDS = re.compile(
    r'\b(?:syntax|macro|macro_rules|elab|elab_rules|command_elab|addDecl|addAndCompile|compileDecl|elabCommand|'
    r'modifyEnv|setEnv|run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b')


def scan(text, i, visible, code, close=False):
    """Copy `text[i:]` without comments into `visible` (with string literals) and `code` (without), up to the `}`
    that closes an interpolation when `close`; return the index after it."""
    depth = 0
    while i < len(text):
        c = text[i]
        if text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text.startswith('/-', i):
            nest, i = 1, i + 2
            while i < len(text) and nest:
                nest += text.startswith('/-', i) - text.startswith('-/', i)
                i += 2 if text.startswith(('/-', '-/'), i) else 1
            visible.append(' ')
            code.append(' ')
        elif c == '"':
            interpolated = text[i - 1:i] == '!'
            visible.append(c)
            code.append(' ')
            i += 1
            while i < len(text) and text[i] != '"':
                if text[i] == '\\':
                    visible.append(text[i:i + 2])
                    i += 2
                elif interpolated and text[i] == '{':
                    i = scan(text, i + 1, visible, code, close=True)
                else:
                    visible.append(text[i])
                    i += 1
            visible.append('"')
            i += 1
        else:
            if close and c in '{}':
                depth += 1 if c == '{' else -1
                if depth < 0:
                    return i + 1
            visible.append(c)
            code.append(c)
            i += 1
    return i


def tactic_modules():
    text = (ROOT / 'human/Human/Trust.lean').read_text()
    match = re.search(r'\bdef tacticModules : List Name :=\s*\[([^\]]*)\]', text)
    names = re.findall(r'`([A-Za-z_][\w.]*)', match[1]) if match else []
    if not names or len(names) != len(set(names)):
        raise SystemExit('FAIL: Trust.tacticModules must be a non-empty literal list of distinct names')
    return set(names)


def main():
    allowed = tactic_modules()
    errors, used, modules = [], set(), 0
    for directory in DIRS:
        for path in sorted((ROOT / directory).rglob('*.lean')):
            module = '.'.join(path.relative_to(ROOT / directory).with_suffix('').parts)
            modules += 1
            visible, code = [], []
            scan(path.read_text(), 0, visible, code)
            visible, code = ''.join(visible), ''.join(code)
            if match := FORBIDDEN.search(code):
                errors.append(f'{path.relative_to(ROOT)}: prohibited {match[0]}')
            if match := RESTRICTED.search(visible):
                if module in allowed:
                    used.add(module)
                else:
                    errors.append(f'{path.relative_to(ROOT)}: {match[0]} outside Trust.tacticModules')
            if directory == 'human' and (match := COMMANDS.search(code)):
                errors.append(f'{path.relative_to(ROOT)}: the spec defines a command or elaborator ({match[0]})')
    if stale := allowed - used:
        errors.append('Trust.tacticModules lists modules without unsafe/partial code: ' + ', '.join(sorted(stale)))
    if errors:
        raise SystemExit('FAIL: trusted code\n' + '\n'.join(errors))
    print(f'trusted code: OK ({modules} source files, {len(allowed)} tactic modules)')


if __name__ == '__main__':
    main()
