//! Keccak-256 (Ethereum's: Keccak's original `10*1` padding, rate 136 bytes) over the
//! Keccak-f1600 delegation, on 32-bit words: word `k` of the state is bytes `4k..4k + 4` of the
//! sponge, little-endian, which on this little-endian target is how the lanes lie in memory.

use common_constants::delegation_types::keccak_special5::{keccak_f1600, KeccakF1600State};

pub const RATE_WORDS: usize = 34;
pub const PAD_FIRST: u32 = 0x01;
pub const PAD_LAST: u32 = 0x8000_0000;

pub struct State(KeccakF1600State);

impl State {
    #[inline(always)]
    pub fn new() -> Self {
        Self(KeccakF1600State::zeroed())
    }

    #[inline(always)]
    pub fn words(&mut self) -> &mut [u32; 64] {
        // SAFETY: the state is 256 bytes aligned to 256, a valid `[u32; 64]`.
        unsafe { &mut *self.0 .0.as_mut_ptr().cast::<[u32; 64]>() }
    }

    #[inline(always)]
    pub fn permute(&mut self) {
        keccak_f1600(&mut self.0);
    }

    /// The first 20 bytes of the digest, as words.
    #[inline(always)]
    pub fn digest20(&mut self) -> [u32; 5] {
        let w = self.words();
        [w[0], w[1], w[2], w[3], w[4]]
    }
}

/// A sponge absorbing whole words.
pub struct WordSponge {
    state: State,
    pos: usize,
}

impl WordSponge {
    pub fn new() -> Self {
        Self {
            state: State::new(),
            pos: 0,
        }
    }

    pub fn absorb(&mut self, words: &[u32]) {
        for &x in words {
            self.state.words()[self.pos] ^= x;
            self.pos += 1;
            if self.pos == RATE_WORDS {
                self.state.permute();
                self.pos = 0;
            }
        }
    }

    pub fn finalize(mut self) -> [u32; 8] {
        let pos = self.pos;
        let w = self.state.words();
        w[pos] ^= PAD_FIRST;
        w[RATE_WORDS - 1] ^= PAD_LAST;
        self.state.permute();
        let w = self.state.words();
        [w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]]
    }
}

/// A sponge whose input so far ends two bytes into a word: each absorbed word is split across two
/// state words. `carry` holds the two pending bytes in its low half.
pub struct HalfWordSponge<'a> {
    state: &'a mut State,
    pos: usize,
    carry: u32,
}

impl<'a> HalfWordSponge<'a> {
    /// Starts from a state whose first `pos` words hold the input so far, then `carry`.
    pub fn from_prefix(state: &'a mut State, pos: usize, carry: u32) -> Self {
        Self { state, pos, carry }
    }

    #[inline(always)]
    pub fn absorb(&mut self, words: &[u32; 5]) {
        let shifted = words.map(|x| {
            let word = self.carry | (x << 16);
            self.carry = x >> 16;
            word
        });
        let end = self.pos + shifted.len();
        if end < RATE_WORDS {
            for (dst, x) in self.state.words()[self.pos..end].iter_mut().zip(shifted) {
                *dst ^= x;
            }
            self.pos = end;
        } else {
            for x in shifted {
                self.state.words()[self.pos] ^= x;
                self.pos += 1;
                if self.pos == RATE_WORDS {
                    self.state.permute();
                    self.pos = 0;
                }
            }
        }
    }

    pub fn finalize20(self) -> [u32; 5] {
        let (pos, carry) = (self.pos, self.carry);
        let w = self.state.words();
        w[pos] ^= carry | (PAD_FIRST << 16);
        w[RATE_WORDS - 1] ^= PAD_LAST;
        self.state.permute();
        self.state.digest20()
    }
}
