//! leanXMSS verification, ported from leanVM's `lean_xmss::verify`: one XMSS tree of height 32
//! over WOTS+C keys (`w = 4`, `v = 80`, target sum 160), with the tweakable hash
//! `Th(P, A, x) = Truncate_20(Keccak-256(P | A | x))`.
//!
//! Everything is held as little-endian 32-bit words of the byte strings. A public key is
//! `root (5 words) | P (5)`. A signature is the leaf index `e` (1 word), then the randomizer `R`
//! (5), the 80 chain values (5 each) and the 32 path siblings (5 each), leaf upwards.
//!
//! `P | A` is 42 bytes, so `x` starts two bytes into a word: every `Th` input is built with the
//! values shifted by 16 bits. All but the one-time public key's `Th` fit one block.

use crate::keccak::{HalfWordSponge, State, PAD_FIRST, PAD_LAST, RATE_WORDS};
use riscv_common::{byte_swap, csr_read_word};

pub type Digest = [u32; 5];

pub const PK_WORDS: usize = 10;
pub const MESSAGE_WORDS: usize = 10;

const V: usize = 80;
const CHAIN_LEN: u32 = 4;
const TARGET_SUM: u32 = 160;
const LOG_LIFETIME: usize = 32;

const ADRS_CHAIN: u32 = 0;
const ADRS_WOTS_PK: u32 = 1;
const ADRS_TREE: u32 = 2;

const REMAINING_WORDS: usize = (V + LOG_LIFETIME) * 5;
const _: () = assert!((1 + 5 + REMAINING_WORDS) * 4 == 2264);

/// FIPS 205's pure framing of the signed context, `0 | 18 | "leanXMSS:h32w4T160"`, as words.
const FRAME_WORDS: [u32; 5] = {
    const CONTEXT: &[u8; 18] = b"leanXMSS:h32w4T160";
    let mut frame = [0u8; 20];
    frame[1] = CONTEXT.len() as u8;
    let mut k = 0;
    while k < CONTEXT.len() {
        frame[2 + k] = CONTEXT[k];
        k += 1;
    }
    let mut words = [0u32; 5];
    let mut w = 0;
    while w < 5 {
        words[w] = u32::from_le_bytes([
            frame[4 * w],
            frame[4 * w + 1],
            frame[4 * w + 2],
            frame[4 * w + 3],
        ]);
        w += 1;
    }
    words
};

/// Writes `P | A` into words 0..10 of `w` and returns the two bytes of `A` left over (its
/// `word3`'s low half in memory order). `A` is FIPS 205's compressed address at layer 0 and
/// tree 0: `layer (1) | tree (8) | type (1) | keypair (4) | word2 (4) | word3 (4)`, big-endian.
#[inline(always)]
fn write_prefix(
    w: &mut [u32; 64],
    pp: &Digest,
    typ: u32,
    keypair: u32,
    word2: u32,
    word3: u32,
) -> u32 {
    w[..5].copy_from_slice(pp);
    let (kp, w2, w3) = (byte_swap(keypair), byte_swap(word2), byte_swap(word3));
    w[5] = 0;
    w[6] = 0;
    w[7] = (typ << 8) | (kp << 16);
    w[8] = (kp >> 16) | (w2 << 16);
    w[9] = (w2 >> 16) | (w3 << 16);
    w3 >> 16
}

/// Finish a single block after the first padding bit, clearing the capacity as well.
#[inline(always)]
fn pad_block(w: &mut [u32; 64], start: usize) {
    for (i, word) in w[..50].iter_mut().enumerate().skip(start) {
        let pad = if i == RATE_WORDS - 1 { PAD_LAST } else { 0 };
        // SAFETY: word is aligned and writable. Volatile keeps LLVM from emitting a memset loop.
        unsafe { core::ptr::write_volatile(word, pad) };
    }
}

/// `Th(P, A, x)` of a one-block input: `x` of `K` words.
#[inline(always)]
fn th_block<const K: usize>(
    st: &mut State,
    pp: &Digest,
    typ: u32,
    keypair: u32,
    word2: u32,
    word3: u32,
    x: &[u32; K],
) -> Digest {
    const { assert!(10 + K < RATE_WORDS - 1) };
    let w = st.words();
    let mut carry = write_prefix(w, pp, typ, keypair, word2, word3);
    for k in 0..K {
        w[10 + k] = carry | (x[k] << 16);
        carry = x[k] >> 16;
    }
    w[10 + K] = carry | (PAD_FIRST << 16);
    pad_block(w, 11 + K);
    st.permute();
    st.digest20()
}

/// The first 20 bytes of `Keccak-256(R | P | root | FRAME | M | BE32(e))`, 124 bytes.
fn message_digest(
    st: &mut State,
    randomizer: &[u32],
    pp: &Digest,
    root: &Digest,
    message: &[u32],
    e: u32,
) -> Digest {
    let w = st.words();
    w[..5].copy_from_slice(randomizer);
    w[5..10].copy_from_slice(pp);
    w[10..15].copy_from_slice(root);
    w[15..20].copy_from_slice(&FRAME_WORDS);
    w[20..30].copy_from_slice(message);
    w[30] = byte_swap(e);
    w[31] = PAD_FIRST;
    pad_block(w, 32);
    st.permute();
    st.digest20()
}

/// The sum of the 16 base-4 digits of a word.
#[inline(always)]
fn digit_sum(x: u32) -> u32 {
    let t = (x & 0x3333_3333) + ((x >> 2) & 0x3333_3333);
    let t = (t & 0x0f0f_0f0f) + ((t >> 4) & 0x0f0f_0f0f);
    let t = t + (t >> 8);
    (t + (t >> 16)) & 0xff
}

fn digest(words: &[u32]) -> Digest {
    [words[0], words[1], words[2], words[3], words[4]]
}

fn read_digest() -> Digest {
    core::array::from_fn(|_| csr_read_word())
}

/// Reads one signature and checks it against the supplied key and message.
pub fn verify(pk: &[u32; PK_WORDS], message: &[u32; MESSAGE_WORDS]) -> bool {
    let root = digest(&pk[..5]);
    let pp = digest(&pk[5..]);
    let e = csr_read_word();
    let randomizer = read_digest();
    let mut st = State::new();

    // The message digest's first 20 bytes, read as 80 base-4 digits, most significant first
    // within a byte, must sum to the target.
    let d = message_digest(&mut st, &randomizer, &pp, &root, message, e);
    if d.iter().map(|&x| digit_sum(x)).sum::<u32>() != TARGET_SUM {
        // Consume the chains and path even on early rejection to keep the next record aligned.
        for _ in 0..REMAINING_WORDS {
            csr_read_word();
        }
        return false;
    }

    // Walk each chain from its digit to the end; the one-time public key (the Merkle leaf) is
    // `Th` over the 80 chain ends, absorbed as they are computed.
    let mut leaf_state = State::new();
    let carry = write_prefix(leaf_state.words(), &pp, ADRS_WOTS_PK, e, 0, 0);
    let mut leaf = HalfWordSponge::from_prefix(&mut leaf_state, 10, carry);
    let digits = d.map(byte_swap);
    for i in 0..V as u32 {
        let word = digits[i as usize / 16];
        let start = (word >> (30 - 2 * (i % 16))) & 3;
        let mut value = read_digest();
        for j in start..CHAIN_LEN - 1 {
            value = th_block(&mut st, &pp, ADRS_CHAIN, e, i, j, &value);
        }
        leaf.absorb(&value);
    }
    let mut node = leaf.finalize20();

    // Merkle path: bit `z` of `e` says whether the current node is the right child; the parent
    // is node `e >> (z + 1)` at height `z + 1`.
    for z in 0..LOG_LIFETIME {
        let sibling = read_digest();
        let (left, right) = if (e >> z) & 1 == 0 {
            (node, sibling)
        } else {
            (sibling, node)
        };
        let children = [
            left[0], left[1], left[2], left[3], left[4], right[0], right[1], right[2], right[3],
            right[4],
        ];
        // Two shifts: `z + 1` can be 32.
        node = th_block(
            &mut st,
            &pp,
            ADRS_TREE,
            0,
            z as u32 + 1,
            (e >> z) >> 1,
            &children,
        );
    }

    // Array equality lowers to byte-wise memcmp, which needs a subword circuit.
    node.iter().zip(root).all(|(&x, y)| x == y)
}
