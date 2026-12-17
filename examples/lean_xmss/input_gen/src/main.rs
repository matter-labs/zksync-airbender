//! Writes `cli run` / `cli prove` input files for the leanXMSS guest and prints the outputs the
//! guest must produce, computed with leanVM's own `lean_xmss::verify`.
//!
//! ```text
//! lean_xmss_input_gen kat <leanVM>/crates/lean_xmss/tests/lean_xmss <out_dir>
//! lean_xmss_input_gen batch <count> <tampered> <seed> <out_file>
//! ```
//!
//! `kat` writes `kat.txt` (the specification's known answer) and `kat_rejects.txt` (the known
//! answer, then its 11 reject cases). `batch` signs `count` random messages, each with its own
//! pruned key at a random leaf index, and corrupts `tampered` of them, cycling through the parts
//! of the public key, message and signature.

use std::fmt::Write as _;
use std::path::Path;

use lean_xmss::{
    LeanXmssExpandedSecretKey, LeanXmssPublicKey, LeanXmssSignature, MESSAGE_LEN, Message,
    PUB_KEY_SIZE, SIG_SIZE, sign, verify,
};

struct Case {
    pk: [u8; PUB_KEY_SIZE],
    message: Message,
    sig: [u8; SIG_SIZE],
}

impl Case {
    fn verifies(&self) -> bool {
        let sig = LeanXmssSignature::from_bytes(&self.sig);
        verify(
            &LeanXmssPublicKey::from_bytes(&self.pk),
            &self.message,
            &sig,
        )
    }
}

fn unhex(hex: &str) -> Vec<u8> {
    let hex: String = hex.chars().filter(|c| !c.is_whitespace()).collect();
    assert!(hex.len() % 2 == 0, "odd hex length");
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("hex"))
        .collect()
}

fn case_from_bytes(bytes: &[u8]) -> Case {
    assert_eq!(bytes.len(), PUB_KEY_SIZE + MESSAGE_LEN + SIG_SIZE);
    Case {
        pk: bytes[..PUB_KEY_SIZE].try_into().unwrap(),
        message: bytes[PUB_KEY_SIZE..PUB_KEY_SIZE + MESSAGE_LEN]
            .try_into()
            .unwrap(),
        sig: bytes[PUB_KEY_SIZE + MESSAGE_LEN..].try_into().unwrap(),
    }
}

/// The input words as `cli --input-type hex` reads them: eight hex digits a word, the count
/// first, then each case's bytes as little-endian words.
fn input_hex(cases: &[Case]) -> String {
    let mut bytes = Vec::new();
    for case in cases {
        bytes.extend_from_slice(&case.pk);
        bytes.extend_from_slice(&case.message);
        bytes.extend_from_slice(&case.sig);
    }
    let mut out = format!("{:08x}", cases.len() as u32);
    for word in bytes.chunks_exact(4) {
        write!(out, "{:08x}", u32::from_le_bytes(word.try_into().unwrap())).unwrap();
    }
    out
}

/// The guest's output registers x10..x17.
fn expected_outputs(cases: &[Case]) -> [u32; 8] {
    let mut committed = Vec::new();
    let mut valid = 0u32;
    for case in cases {
        let ok = case.verifies();
        valid += ok as u32;
        committed.extend_from_slice(&case.pk);
        committed.extend_from_slice(&case.message);
        committed.extend_from_slice(&(ok as u32).to_le_bytes());
    }
    let c = keccak256::hash(&committed);
    let word = |k: usize| u32::from_le_bytes(c[4 * k..4 * k + 4].try_into().unwrap());
    [
        valid,
        cases.len() as u32,
        word(0),
        word(1),
        word(2),
        word(3),
        word(4),
        word(5),
    ]
}

fn write_input(path: &Path, cases: &[Case]) {
    std::fs::write(path, input_hex(cases)).unwrap();
    let expected = expected_outputs(cases);
    let list: Vec<String> = expected.iter().map(u32::to_string).collect();
    println!(
        "{}: {} signatures, {} valid\n  --expected-results {}",
        path.display(),
        expected[1],
        expected[0],
        list.join(",")
    );
}

fn kat(vectors: &Path, out_dir: &Path) {
    let known = std::fs::read_to_string(vectors.join("known_answer.hex")).unwrap();
    let mut lines = known.lines();
    let pk = unhex(lines.next().unwrap());
    let sig = unhex(lines.next().unwrap());
    // The known answer's message, `m[i] = 7 i + 3` (leanVM's `known_seed_and_message`).
    let message: Message = std::array::from_fn(|i| (7 * i + 3) as u8);
    let known = case_from_bytes(&[&pk[..], &message, &sig].concat());
    assert!(known.verifies(), "the known answer does not verify");

    let rejects = std::fs::read_to_string(vectors.join("known_answer_rejects.hex")).unwrap();
    let mut with_rejects = vec![case_from_bytes(&[&pk[..], &message, &sig].concat())];
    for line in rejects.lines() {
        let (name, hex) = line.split_once(' ').unwrap();
        let case = case_from_bytes(&unhex(hex));
        assert!(!case.verifies(), "reject case {name} verifies");
        with_rejects.push(case);
    }

    std::fs::create_dir_all(out_dir).unwrap();
    write_input(&out_dir.join("kat.txt"), &[known]);
    write_input(&out_dir.join("kat_rejects.txt"), &with_rejects);
}

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn fill(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(8) {
            let word = self.next().to_le_bytes();
            chunk.copy_from_slice(&word[..chunk.len()]);
        }
    }
}

/// Corrupts one byte of the case: kind `k` picks the leaf index, the randomizer, the first or
/// last chain value, the first or last path node, the message, the root or the public parameter.
fn tamper(case: &mut Case, k: usize) {
    const CHAINS: usize = 4 + 20;
    const PATH: usize = SIG_SIZE - 32 * 20;
    match k % 9 {
        0 => case.sig[0] ^= 1,
        1 => case.sig[4] ^= 1,
        2 => case.sig[CHAINS] ^= 1,
        3 => case.sig[PATH - 1] ^= 1,
        4 => case.sig[PATH] ^= 1,
        5 => case.sig[SIG_SIZE - 1] ^= 1,
        6 => case.message[0] ^= 1,
        7 => case.pk[0] ^= 1,
        _ => case.pk[PUB_KEY_SIZE - 1] ^= 1,
    }
}

fn batch(count: usize, tampered: usize, seed: u64, out: &Path) {
    assert!(tampered <= count);
    let mut rng = Rng(seed);
    let mut cases = Vec::with_capacity(count);
    for i in 0..count {
        let mut key_seed = [0u8; 32];
        rng.fill(&mut key_seed);
        let mut message = [0u8; MESSAGE_LEN];
        rng.fill(&mut message);
        let leaf = rng.next() as u32;
        let sk = LeanXmssExpandedSecretKey::pruned(&key_seed, leaf..=leaf).unwrap();
        let sig = sign(&sk, &message, leaf);
        let mut case = Case {
            pk: sk.public_key().to_bytes(),
            message,
            sig: sig.to_bytes(),
        };
        assert!(case.verifies());
        // Spread the corrupted cases over the batch.
        if tampered > 0 && i * tampered / count != (i + 1) * tampered / count {
            tamper(&mut case, i * tampered / count);
            assert!(!case.verifies());
        }
        cases.push(case);
    }
    if let Some(dir) = out.parent() {
        std::fs::create_dir_all(dir).unwrap();
    }
    write_input(out, &cases);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: lean_xmss_input_gen kat <vectors_dir> <out_dir>\n       \
                 lean_xmss_input_gen batch <count> <tampered> <seed> <out_file>";
    match args.get(1).map(String::as_str) {
        Some("kat") if args.len() == 4 => kat(Path::new(&args[2]), Path::new(&args[3])),
        Some("batch") if args.len() == 6 => batch(
            args[2].parse().expect("count"),
            args[3].parse().expect("tampered"),
            args[4].parse().expect("seed"),
            Path::new(&args[5]),
        ),
        _ => {
            eprintln!("{usage}");
            std::process::exit(2);
        }
    }
}
