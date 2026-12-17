//! Verifies a batch of leanXMSS signatures.
//!
//! Input words (CSR 0x7C0): the signature count `n`, then `n` records of
//! `pk (40) | message (40) | signature (2264)` bytes, four bytes a word, little-endian.
//!
//! Output registers: x10 the number of valid signatures, x11 `n`, x12..x17 the first 24 bytes
//! (six little-endian words) of `Keccak-256(pk_0 | message_0 | ok_0 | ... )`, `ok_i` a
//! little-endian 32-bit word, 1 if signature `i` verified and 0 otherwise.

#![no_std]
#![no_main]

mod keccak;
mod xmss;

use keccak::WordSponge;
use riscv_common::{csr_read_word, guest_exit_success};
use xmss::{MESSAGE_WORDS, PK_WORDS};

const HEADER_WORDS: usize = PK_WORDS + MESSAGE_WORDS;

#[no_mangle]
extern "C" fn eh_personality() {}

#[link_section = ".init.rust"]
#[export_name = "_start_rust"]
unsafe extern "C" fn start_rust() -> ! {
    main()
}

fn workload() -> ! {
    let n = csr_read_word();
    let mut commitment = WordSponge::new();
    let mut valid = 0u32;

    for _ in 0..n {
        let header: [u32; HEADER_WORDS] = core::array::from_fn(|_| csr_read_word());
        let (pk, rest) = header.split_first_chunk::<PK_WORDS>().unwrap();
        let message = rest.try_into().unwrap();

        let ok = xmss::verify(pk, message) as u32;
        valid += ok;

        commitment.absorb(&header);
        commitment.absorb(&[ok]);
    }

    let c = commitment.finalize();
    guest_exit_success(&[valid, n, c[0], c[1], c[2], c[3], c[4], c[5]]);
}

#[inline(never)]
fn main() -> ! {
    riscv_common::boot_sequence::init();
    workload()
}
