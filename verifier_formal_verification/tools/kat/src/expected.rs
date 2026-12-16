//! `cargo run --offline -- expected > ../../lean/generated/expected-outputs/ExpectedOutputs.lean`: the expected
//! outputs of `lean/spec/Machine/Checks.lean`, as a Lean file. Every value comes from Airbender's own Rust: the guest
//! binaries `demo/build/app.bin` and `app_mop.bin` and the delegation calls run on the `riscv_transpiler` VM, the
//! guest's inputs (the Fiat–Shamir claim, the Merkle roots) by the `field` and `blake2s_u32` crates. Where two
//! sources exist they are compared here (an `assert!` stops the run): both images, the VM against the crates, the
//! Keccak-f1600 circuits against special5. What the VM rejects is printed by hand (see `bigint`).
use blake2s_u32::{mixing_function, Blake2sState, SIGMAS};
use common_constants::keccak_f1600::{keccak_f1600_call_csr, NUM_KECCAK_F1600_CALLS};
use common_constants::rom::ROM_SECOND_WORD_BITS;
use field::baby_bear::base::BabyBearField as B;
use field::baby_bear::ext4::BabyBearExt4 as E4;
use field::{Field, FieldExtension, PrimeField};
use riscv_transpiler::abstractions::non_determinism::QuasiUARTSource;
use riscv_transpiler::ir::simple_instruction_set::preprocess_bytecode;
use riscv_transpiler::ir::FullUnsignedMachineDecoderConfig;
use riscv_transpiler::vm::{DelegationsCounters, RamPeek, RamWithRomRegion, SimpleTape, State, RAM, VM};
use std::panic::AssertUnwindSafe;

type Ram = RamWithRomRegion<{ ROM_SECOND_WORD_BITS }>;

/// The guest's RAM base for the delegation runs (the address the old executable test used: `.bss`).
const BASE: u32 = 0x1401000;
/// BabyBear's and Mersenne31's moduli.
const P_BB: u32 = 2013265921;
const P_M31: u32 = (1 << 31) - 1;

/// Runs `rom` (words from address 0; the first `text_len` decoded as code) on the VM from address 0 until it jumps to
/// itself: the registers `regs` and the RAM words `ram_init` set first, `input` the non-determinism source. `Err`
/// with the panic message if the VM rejects the run (an illegal instruction, a delegation's assertion).
fn vm_run(rom: &[u32], text_len: usize, regs: &[(usize, u32)], ram_init: &[(u32, u32)], input: Vec<u32>)
    -> Result<(u32, [u32; 32], Ram), String> {
    std::panic::catch_unwind(AssertUnwindSafe(|| {
        let instructions = preprocess_bytecode::<FullUnsignedMachineDecoderConfig, true>(&rom[..text_len]);
        let tape = SimpleTape::new(&instructions);
        let mut ram = Ram::from_rom_content(rom, 1 << 30);
        for &(a, w) in ram_init {
            ram.write_word(a, w, 0);
        }
        let mut state = State::initial_with_counters(DelegationsCounters::default());
        for &(r, v) in regs {
            state.registers[r].value = v;
        }
        let mut nd = QuasiUARTSource::new_with_reads(input);
        let done = VM::<DelegationsCounters>::run_basic_unrolled::<_, _, _, B>(
            &mut state, &mut ram, &mut (), &tape, 1 << 24, &mut nd);
        assert!(done, "no self-jump within 2^24 cycles");
        (state.pc, core::array::from_fn(|i| state.registers[i].value), ram)
    }))
    .map_err(|e| {
        e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_default()
    })
}

/// `n` delegation calls (CSR words `csr(i)`), then a self-jump, from `x10 … x12` and the words `ws` at `BASE`:
/// the final registers and the `out` words at `BASE`, or the VM's rejection.
fn calls(n: usize, csr: impl Fn(usize) -> u32, x10: u32, x11: u32, x12: u32, ws: &[u32], out: usize)
    -> Result<([u32; 32], Vec<u32>), String> {
    let mut code: Vec<u32> = (0..n).map(|i| (csr(i) << 20) | (0b001 << 12) | 0x73).collect();
    code.push(0x6f); // jal x0, 0
    let ram_init: Vec<(u32, u32)> = ws.iter().enumerate().map(|(i, &w)| (BASE + 4 * i as u32, w)).collect();
    let len = code.len();
    vm_run(&code, len, &[(10, x10), (11, x11), (12, x12)], &ram_init, vec![])
        .map(|(_, r, ram)| (r, (0..out).map(|i| ram.peek_word(BASE + 4 * i as u32)).collect()))
}

// ---- Lean literals (lines of at most 120 characters) ----
fn w(x: u32) -> String {
    format!("0x{x:08x}")
}
/// `open` the items `close`, broken into lines of at most 120 characters, continuation lines at `indent`.
fn wrap(open: &str, items: &[String], close: &str, indent: usize) -> String {
    let mut out = String::new();
    let mut line = open.to_string();
    for (i, it) in items.iter().enumerate() {
        let piece = if i + 1 < items.len() { format!("{it},") } else { format!("{it}{close}") };
        if line.len() + 1 + piece.len() > 120 && !line.trim().is_empty() && !line.ends_with('[') {
            out.push_str(line.trim_end());
            out.push('\n');
            line = " ".repeat(indent);
        } else if !line.ends_with('[') && !line.ends_with(' ') && !line.is_empty() {
            line.push(' ');
        }
        line.push_str(&piece);
    }
    if items.is_empty() {
        line.push_str(close);
    }
    out.push_str(&line);
    out
}
fn vec(ws: &[u32], open: &str, close: &str, indent: usize) -> String {
    wrap(&format!("{open}#v["), &ws.iter().map(|&x| w(x)).collect::<Vec<_>>(), &format!("]{close}"), indent)
}
fn list(ws: &[u32], open: &str, close: &str, indent: usize) -> String {
    wrap(&format!("{open}["), &ws.iter().map(|&x| w(x)).collect::<Vec<_>>(), &format!("]{close}"), indent)
}
/// A 256-bit number (8 words, least significant first) as a hexadecimal `Nat`.
fn u256(ws: &[u32; 8]) -> String {
    let h = ws.iter().rev().map(|x| format!("{x:08x}")).collect::<String>();
    format!("0x{}", if h.trim_start_matches('0').is_empty() { "0" } else { h.trim_start_matches('0') })
}

/// Pseudo-random words (the old executable test's `rnd`): `(seed + 1) · 2654435761 · (i + 7)³ + 40503 i mod 2^32`.
fn rnd(seed: u128, n: usize) -> Vec<u32> {
    (0..n as u128).map(|i| ((seed + 1) * 2654435761 * (i + 7).pow(3) + i * 40503) as u32).collect()
}

// ---- the guest's computation, by the crates ----

/// Blake2s with 7 rounds of the five input words (one last block of 20 bytes).
fn blake5(input: &[u32; 5]) -> [u32; 8] {
    let mut block = [0u32; 16];
    block[..5].copy_from_slice(input);
    let mut st = Blake2sState::new();
    let mut d = [0u32; 8];
    st.absorb_final_block::<true>(&block, 5, &mut d);
    d
}
/// The two-to-one hash: Blake2s with 7 rounds of `l ‖ r`.
fn hash2(l: &[u32; 8], r: &[u32; 8]) -> [u32; 8] {
    let mut block = [0u32; 16];
    block[..8].copy_from_slice(l);
    block[8..].copy_from_slice(r);
    let mut d = [0u32; 8];
    Blake2sState::compress_two_to_one::<true>(&block, &mut d);
    d
}
type Step = (u32, [u32; 8]);
/// A Merkle path of `d` levels (the old executable test's `path`): sides alternating, pseudo-random siblings.
fn path(x: u32, d: usize) -> Vec<Step> {
    (0..d as u128)
        .map(|k| {
            let side = (k % 2 * (x as u128 + 7)) as u32;
            (side, core::array::from_fn(|i| ((x as u128 + 1) * 2654435761 * (k + 3) + i as u128 * 40503) as u32))
        })
        .collect()
}
fn merkle_root(leaf: [u32; 8], path: &[Step]) -> [u32; 8] {
    path.iter().fold(leaf, |n, (side, sib)| if *side != 0 { hash2(sib, &n) } else { hash2(&n, sib) })
}
fn e4(v: [u32; 4]) -> E4 {
    <E4 as FieldExtension<B>>::from_coeffs(v.map(B::from_u32_with_reduction))
}
/// `∑_{i < 32} c_i y^i`, `c_i = (i + 1, 2 i + 3, i², 7)` (the guest's `COEFFS4`), canonical limbs.
fn poly4(y: [u32; 4]) -> [u32; 4] {
    let y = e4(y);
    let mut acc = E4::ZERO;
    for i in (0..32u32).rev() {
        acc.mul_assign(&y);
        acc.add_assign(&e4([i + 1, 2 * i + 3, i * i, 7]));
    }
    <E4 as FieldExtension<B>>::into_coeffs(acc).map(|c| c.to_u32())
}
/// `∑_{i < 100} (31 i² + 7) x^i mod P`, Mersenne31 (the guest's `COEFFS`), canonical.
fn poly(x: u32) -> u32 {
    let x = (x % P_M31) as u64;
    (0..100u64).rev().fold(0u64, |acc, i| (acc * x + 31 * i * i + 7) % P_M31 as u64) as u32
}
fn path_input(root: &[u32; 8], path: &[Step]) -> Vec<u32> {
    let mut v = root.to_vec();
    v.push(path.len() as u32);
    for (side, sib) in path {
        v.push(*side);
        v.extend_from_slice(sib);
    }
    v
}

/// One image: its words, its code length (up to `_sirodata`, from the `.sym` file), the address of
/// `zksync_os_finish_error`'s `csrrw x0, cycle, x0` (its fifth instruction).
fn image(name: &str) -> (Vec<u32>, usize, u32) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../demo/build");
    let bytes = std::fs::read(format!("{dir}/{name}.bin")).unwrap();
    let words: Vec<u32> = bytes.chunks(4).map(|c| {
        let mut b = [0u8; 4];
        b[..c.len()].copy_from_slice(c);
        u32::from_le_bytes(b)
    }).collect();
    let sym = std::fs::read_to_string(format!("{dir}/{name}.sym")).unwrap();
    let addr = |suffix: &str| {
        let l = sym.lines().find(|l| l.ends_with(suffix)).unwrap();
        u32::from_str_radix(l.split(' ').next().unwrap(), 16).unwrap()
    };
    let err = addr("22zksync_os_finish_error") + 16;
    assert_eq!(words[err as usize / 4], 0xc0001073, "csrrw x0, cycle, x0");
    (words, addr(" _sirodata") as usize / 4, err)
}

fn runs() {
    let images = [image("app"), image("app_mop")];
    println!("/-- An input of the guest program (`demo/src/main.rs`) and what it outputs. -/");
    println!("structure Run where");
    println!("  x : BitVec 32");
    println!("  y : Vector (BitVec 32) 4");
    println!("  /-- the right Fiat–Shamir claim: `poly4` at the challenge from the digest of `x, y` -/");
    println!("  v : Vector (BitVec 32) 4");
    println!("  /-- a Merkle path of 3 levels from that digest, and its root -/");
    println!("  path : List (BitVec 32 × Vector (BitVec 32) 8)");
    println!("  root : Vector (BitVec 32) 8");
    println!("  /-- a path of 33 levels (the guest accepts at most 32), and its root -/");
    println!("  deepPath : List (BitVec 32 × Vector (BitVec 32) 8)");
    println!("  deepRoot : Vector (BitVec 32) 8");
    println!("  /-- `x10 … x17` when the guest has finished (`zksync_os_finish_success`), both images alike -/");
    println!("  out : Vector (BitVec 32) 8");
    println!();
    println!("def runs : List Run := [");
    let inputs: [(u32, [u32; 4]); 4] =
        [(0, [0; 4]), (5, [1, 2, 3, 4]), (123456789, [P_BB - 1, 7, 0, 1234567]), (P_M31, [5, P_BB - 2, 11, 0])];
    for (k, (x, y)) in inputs.iter().enumerate() {
        let d = blake5(&[*x, y[0], y[1], y[2], y[3]]);
        let v = poly4([d[0], d[1], d[2], d[3]].map(|w| w % P_BB));
        let (p3, p33) = (path(*x, 3), path(*x, 33));
        let (r3, r33) = (merkle_root(d, &p3), merkle_root(d, &p33));
        let input = |v: [u32; 4], root: &[u32; 8], p: &[Step]| {
            let mut i = vec![*x, y[0], y[1], y[2], y[3]];
            i.extend_from_slice(&v);
            i.extend(path_input(root, p));
            i
        };
        // by hand: what `main` computes (`u32_combine`, `m31_poly_eval`, `ext4_poly`, the digest)
        let e = poly4(*y);
        let want = [x.wrapping_mul(3).wrapping_add(1), poly(*x), e[0], e[1], e[2], e[3], d[0], d[1]];
        let mut bad_v = v;
        bad_v[0] += 1;
        let mut bad_root = r3;
        bad_root[0] = bad_root[0].wrapping_add(1);
        for (rom, text, err_pc) in &images {
            let (pc, regs, _) = vm_run(rom, *text, &[], &[], input(v, &r3, &p3)).unwrap();
            assert_eq!(regs[10..18], want, "image outputs, input {k}");
            assert_eq!(rom[pc as usize / 4], 0x6f, "not at the final self-jump");
            for (what, inp) in [("claim", input(bad_v, &r3, &p3)), ("root", input(v, &bad_root, &p3)),
                ("33 levels", input(v, &r33, &p33))] {
                let err = vm_run(rom, *text, &[], &[], inp).err().unwrap_or_else(|| panic!("{what}: accepted"));
                assert_eq!(err, format!("Illegal instruction encounteted at PC = 0x{err_pc:08x}"), "{what}");
            }
        }
        let steps = |p: &[Step]| format!("[\n{}]", p.iter().map(|(s, sib)| vec(sib, &format!("    ({}, ", w(*s)), ")", 6))
            .collect::<Vec<_>>().join(",\n"));
        println!("  {{ x := {}, y := {},", w(*x), vec(y, "", "", 4));
        println!("{}", vec(&v, "    v := ", ",", 6));
        println!("    path := {},", steps(&p3));
        println!("{}", vec(&r3, "    root := ", ",", 6));
        println!("    deepPath := {},", steps(&p33));
        println!("{}", vec(&r33, "    deepRoot := ", ",", 6));
        println!("{}", vec(&want, "    out := ", &format!(" }}{}", if k + 1 < inputs.len() { "," } else { "]" }), 6));
    }
    println!();
}

fn delegations() {
    // the round function, 7 calls from x12 = 0x90000 on `blake2s_u32`'s layout: the state (IV), the extended state
    // (counter 20 and the last-block flag in words 12 and 14), the block of five words at +128
    println!("/-- Blake2s round function (CSR `0x7c7`), 7 calls on the layout of `blake2s_u32` (`blakeLayout`): five");
    println!("words, and the 7-round Blake2s digest of them (the first 8 words at `x10` after the calls). -/");
    println!("def blakeRound : List (Vector (BitVec 32) 5 × Vector (BitVec 32) 8) := [");
    let ins: [[u32; 5]; 2] = [[5, 1, 2, 3, 4], [123456789, P_BB - 1, 7, 0, 1234567]];
    for (k, inp) in ins.iter().enumerate() {
        let mut ws = blake2s_u32::CONFIGURED_IV.to_vec();
        let mut ext = [0u32; 16];
        ext[12] = 20 ^ blake2s_u32::IV[4];
        ext[14] = 0xffffffff ^ blake2s_u32::IV[6];
        ws.extend_from_slice(&ext);
        ws.extend_from_slice(&[0; 8]);
        ws.extend_from_slice(inp);
        ws.extend_from_slice(&[0; 11]);
        let (_, out) = calls(7, |_| 0x7c7, BASE, BASE + 128, 0x90000, &ws, 8).unwrap();
        assert_eq!(out, blake5(inp));
        println!("{}", vec(inp, "  (", ",", 4));
        println!("{}", vec(&out, "    ", if k == 0 { ")," } else { ")]" }, 4));
    }
    println!();
    println!("/-- The round function in compression mode (`x12 = 0xd0000`), 7 calls: the 48 words at `x10` (`rnd`), then");
    println!("the 8 there after: the two-to-one hash of words 0 … 7 and 32 … 39. -/");
    println!("def blakeHash : List (List (BitVec 32) × Vector (BitVec 32) 8) := [");
    for seed in 0..2 {
        let ws = rnd(seed, 48);
        let (_, out) = calls(7, |_| 0x7c7, BASE, BASE + 128, 0xd0000, &ws, 8).unwrap();
        assert_eq!(out, hash2(&ws[..8].try_into().unwrap(), &ws[32..40].try_into().unwrap()));
        println!("{}", list(&ws, "  (", ",", 4));
        println!("{}", vec(&out, "    ", if seed == 0 { ")," } else { ")]" }, 4));
    }
    println!();
    println!("/-- The `G` function (CSR `0x7c8`), 56 calls from `x12 = 0x80`: the 32 words at `x10` (`rnd`: the work");
    println!("vector, then the block at `+64`), then the 16 there after: 7 Blake2s rounds. -/");
    println!("def blakeG : List (List (BitVec 32) × Vector (BitVec 32) 16) := [");
    for seed in 0..2 {
        let ws = rnd(seed, 32);
        let (regs, out) = calls(56, |_| 0x7c8, BASE, BASE + 64, 0x80, &ws, 16).unwrap();
        assert_eq!(regs[12], 0x80);
        let mut v: [u32; 16] = ws[..16].try_into().unwrap();
        let m: [u32; 16] = ws[16..].try_into().unwrap();
        for r in 0..7 {
            mixing_function(&mut v, &m, &SIGMAS[r]);
        }
        assert_eq!(out, v);
        println!("{}", list(&ws, "  (", ",", 4));
        println!("{}", vec(&out, "    ", if seed == 0 { ")," } else { ")]" }, 4));
    }
    println!();
    bigint();
    println!("/-- Keccak-f[1600]: the 62 words at `x11` (`rnd`: 25 lanes, low word first, and 6 scratch lanes), and the 25");
    println!("lanes there after 649 special5 calls (CSR `0x7cb`) and after the 361 calls of the Keccak-f1600 circuits");
    println!("(CSRs `0x7cc` … `0x7ce`), both from `x10 = 0`; `x10` ends at `keccakX10` after either. -/");
    println!("def keccak : List (List (BitVec 32) × Vector (BitVec 64) 25) := [");
    let mut x10s = vec![];
    for seed in 0..2 {
        let ws = rnd(seed, 62);
        let (r5, o5) = calls(649, |_| 0x7cb, 0, BASE, 0, &ws, 50).unwrap();
        let (rf, of) = calls(NUM_KECCAK_F1600_CALLS, |i| keccak_f1600_call_csr(i), 0, BASE, 0, &ws, 50).unwrap();
        assert_eq!(o5, of);
        x10s.extend([r5[10], rf[10]]);
        let lanes: Vec<String> = (0..25).map(|i| format!("0x{:08x}{:08x}", o5[2 * i + 1], o5[2 * i])).collect();
        println!("{}", list(&ws, "  (", ",", 4));
        println!("{}", wrap("    #v[", &lanes, if seed == 0 { "])," } else { "])]" }, 4));
    }
    assert!(x10s.iter().all(|&x| x == x10s[0]));
    println!();
    println!("/-- `x10` after a run of Keccak calls. -/");
    println!("def keccakX10 : BitVec 32 := {}", x10s[0]);
}

/// bigint (CSR `0x7ca`): one call on `a` at `x10 = BASE`, `b` at `x11 = BASE + 32`.
fn bigint() {
    let to_words = |hex: &str| -> [u32; 8] {
        let n = format!("{hex:0>64}");
        core::array::from_fn(|i| u32::from_str_radix(&n[56 - 8 * i..64 - 8 * i], 16).unwrap())
    };
    let run = |x12: u32, a: &[u32; 8], b: &[u32; 8]| {
        let ws: Vec<u32> = a.iter().chain(b.iter()).copied().collect();
        calls(1, |_| 0x7ca, BASE, BASE + 32, x12, &ws, 8).map(|(r, out)| (out, r[12]))
    };
    // a = 2^256 - 12345, b = 2^200 + 777, m = 2^256 - 1
    let a = to_words("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfc7");
    let b = to_words("100000000000000000000000000000000000000000000000000309");
    let m = [u32::MAX; 8];
    let case = |x12: u32, a: &[u32; 8], b: &[u32; 8], out: &str| {
        wrap(&format!("  ({}, ", w(x12)), &[u256(a), u256(b), out.to_string()], ")", 4)
    };
    let n = |k: u32| -> [u32; 8] { core::array::from_fn(|i| if i == 0 { k } else { 0 }) };
    println!("/-- bigint (CSR `0x7ca`), one call: `x12`, `a` (at `x10`), `b` (at `x11`), then the 256-bit number at `x10`");
    println!("and `x12` after, or `none` (no next state). -/");
    println!("def bigint : List (BitVec 32 × Nat × Nat × Option (Nat × Nat)) := [");
    let cases: [(u32, [u32; 8], [u32; 8]); 11] = [(0x01, a, b), (0x41, n(3), n(4)), (0x02, b, a), (0x42, n(5), n(4)),
        (0x04, a, b), (0x08, a, b), (0x10, a, b), (0x20, a, a), (0x20, a, b), (0x80, a, b), (0xc0, m, m)];
    let mut lines = vec![];
    for (x12, a, b) in cases {
        let (r, f) = run(x12, &a, &b).unwrap();
        lines.push(case(x12, &a, &b, &format!("some ({}, {f})", u256(&r.try_into().unwrap()))));
    }
    // the VM rejects these; the circuit too (two operations; a nonzero byte 1 of x12): `none`
    for x12 in [0x03, 0x100] {
        assert!(run(x12, &a, &b).is_err());
        lines.push(case(x12, &a, &b, "none"));
    }
    // by hand (`lean/spec/Machine/Delegations.lean`, `bigint`): the VM rejects these, the circuit accepts them: no
    // operation writes zero with flag 0; bits 16 … 31 of x12 are ignored, so 0x10001 is 0x01 (its answer from the VM)
    for x12 in [0x00, 0x40] {
        assert!(run(x12, &a, &b).is_err());
        lines.push(case(x12, &a, &b, "some (0, 0)"));
    }
    assert!(run(0x10001, &n(3), &n(4)).is_err());
    let (r, f) = run(0x01, &n(3), &n(4)).unwrap();
    lines.push(case(0x10001, &n(3), &n(4), &format!("some ({}, {f})", u256(&r.try_into().unwrap()))));
    println!("{}]", lines.join(",\n"));
    println!();
}

pub fn print_lean() {
    println!("module");
    println!();
    println!("@[expose] public section");
    println!("/-! GENERATED by `cargo run --offline -- expected` in `verifier_formal_verification/tools/kat`");
    println!("(`tools/kat/src/expected.rs`) — do not edit. The expected values of `lean/spec/Machine/Checks.lean`, from");
    println!("Airbender's own Rust, not from the Lean spec:");
    println!("- `runs`: `out` is what `demo/build/app.bin` and `app_mop.bin` leave in `x10 … x17` when run on the");
    println!("  `riscv_transpiler` VM (both alike, and equal to `main`'s computation by the `field` and `blake2s_u32`");
    println!("  crates); the claims `v` and the roots by those crates; the VM rejects the wrong claim, the wrong root and");
    println!("  the 33 levels (an illegal instruction: `zksync_os_finish_error`);");
    println!("- the delegations: the `riscv_transpiler` VM's implementations, run as delegation instructions (the Blake2s");
    println!("  answers also equal the `blake2s_u32` crate's, the Keccak-f1600 circuits' equal special5's); bigint's");
    println!("  `none`s are runs the VM rejects, and three answers are by hand, where the circuit accepts what the VM");
    println!("  rejects (see `bigint` in `tools/kat/src/expected.rs`). -/");
    println!("namespace Expected");
    println!();
    runs();
    delegations();
    println!();
    println!("end Expected");
}
