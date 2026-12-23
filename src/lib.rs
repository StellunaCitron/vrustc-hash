//! A speedy, non-cryptographic hashing algorithm used by `rustc`.
//!
//! # Example
//!
//! ```rust
//! # #[cfg(feature = "std")]
//! # fn main() {
//! use rustc_hash::FxHashMap;
//!
//! let mut map: FxHashMap<u32, u32> = FxHashMap::default();
//! map.insert(22, 44);
//! # }
//! # #[cfg(not(feature = "std"))]
//! # fn main() { }
//! ```

#![no_std]
#![cfg_attr(
    not(verus_keep_ghost),
    allow(
        unused_features,
        reason = "Verus constructor contracts erase without statement attributes"
    )
)]
#![feature(proc_macro_hygiene)]
#![cfg_attr(not(verus_keep_ghost), feature(stmt_expr_attributes))]
#![cfg_attr(feature = "nightly", feature(const_default))]
#![cfg_attr(feature = "nightly", feature(const_trait_impl))]
#![cfg_attr(feature = "nightly", feature(derive_const))]
#![cfg_attr(feature = "nightly", feature(hasher_prefixfree_extras))]
#![allow(rustc::default_hash_types)]

#[cfg(feature = "std")]
extern crate std;

#[cfg(feature = "rand")]
extern crate rand;

#[cfg(feature = "rand")]
mod random_state;

mod seeded_state;

use vstd::prelude::*;

use core::default::Default;
use core::hash::{BuildHasher, Hasher};
#[cfg(feature = "std")]
use std::collections::{HashMap, HashSet};

/// Type alias for a hash map that uses the Fx hashing algorithm.
#[cfg(feature = "std")]
pub type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;

/// Type alias for a hash set that uses the Fx hashing algorithm.
#[cfg(feature = "std")]
pub type FxHashSet<V> = HashSet<V, FxBuildHasher>;

#[cfg(feature = "rand")]
pub use random_state::{FxHashMapRand, FxHashSetRand, FxRandomState};

pub use seeded_state::FxSeededState;
#[cfg(feature = "std")]
pub use seeded_state::{FxHashMapSeed, FxHashSetSeed};

/// A speedy hash algorithm for use within rustc. The hashmap in liballoc
/// by default uses SipHash which isn't quite as speedy as we want. In the
/// compiler we're not really worried about DOS attempts, so we use a fast
/// non-cryptographic hash.
///
/// The current implementation is a fast polynomial hash with a single
/// bit rotation as a finishing step designed by Orson Peters.
#[verus_verify]
#[derive(Clone)]
#[cfg_attr(not(feature = "nightly"), derive(Default))]
#[cfg_attr(feature = "nightly", derive_const(Default))]
pub struct FxHasher {
    hash: usize,
}

// One might view a polynomial hash
//    m[0] * k    + m[1] * k^2  + m[2] * k^3  + ...
// as a multilinear hash with keystream k[..]
//    m[0] * k[0] + m[1] * k[1] + m[2] * k[2] + ...
// where keystream k just happens to be generated using a multiplicative
// congruential pseudorandom number generator (MCG). For that reason we chose a
// constant that was found to be good for a MCG in:
//     "Computationally Easy, Spectrally Good Multipliers for Congruential
//     Pseudorandom Number Generators" by Guy Steele and Sebastiano Vigna.
verus! {

global size_of usize == 8;

#[cfg(target_pointer_width = "64")]
const K: usize = 0xf1357aea2e62a9c5;
#[cfg(target_pointer_width = "32")]
const K: usize = 0x93d765dd;

}

verus! {

impl FxHasher {
    pub closed spec fn state(&self) -> usize {
        self.hash
    }
}

} // verus!

#[verus_verify]
impl FxHasher {
    /// Creates a `fx` hasher with a given seed.
    #[verus_spec(result => ensures result.state() == seed)]
    pub const fn with_seed(seed: usize) -> FxHasher {
        FxHasher { hash: seed }
    }

    /// Creates a default `fx` hasher.
    #[verus_spec(result => ensures result.state() == 0)]
    pub const fn default() -> FxHasher {
        FxHasher { hash: 0 }
    }
}

#[verus_verify]
impl FxHasher {
    #[inline]
    #[verus_spec(ensures final(self).state() == (((old(self).state() + i) % (usize::MAX + 1)) * K) % (usize::MAX + 1))]
    fn add_to_hash(&mut self, i: usize) {
        self.hash = self.hash.wrapping_add(i).wrapping_mul(K);
    }
}

verus! {

/// Spec model of the output of `finish`: rotate-left on 64-bit, or rotate-left xor x on 32-bit.
pub open spec fn output_rot(x: usize) -> u64 {
    if usize::MAX == 0xffffffffusize {
        ((((x as u32) << 15) | ((x as u32) >> 17)) ^ (x as u32)) as u64
    } else {
        (((x as u64) << 26) | ((x as u64) >> 38)) as u64
    }
}

}

verus! {

/// Spec model of add_to_hash: (state + i) * K modulo usize::MAX + 1.
pub open spec fn fx_add_to_hash(state: usize, i: usize) -> usize {
    if usize::MAX == 0xffffffffusize {
        ((((state + i) % (usize::MAX + 1)) * 0x93d765ddusize) % (usize::MAX + 1)) as usize
    } else {
        (((((state as u64) + (i as u64)) % ((usize::MAX as u64) + 1)) * 0xf1357aea2e62a9c5u64) % ((usize::MAX as u64) + 1)) as u64 as usize
    }
}

}

#[verus_verify]
impl Hasher for FxHasher {
    #[inline]
    #[verus_spec(ensures final(self).state() == fx_add_u64(old(self).state(), hash_bytes_spec(bytes@)))]
    fn write(&mut self, bytes: &[u8]) {
        // Compress the byte string to a single u64 and add to our hash.
        self.write_u64(hash_bytes(bytes));
    }

    #[inline]
    #[verus_spec(ensures final(self).state() == fx_add_to_hash(old(self).state(), i as usize))]
    fn write_u8(&mut self, i: u8) {
        self.add_to_hash(i as usize);
    }

    #[inline]
    #[verus_spec(ensures final(self).state() == fx_add_to_hash(old(self).state(), i as usize))]
    fn write_u16(&mut self, i: u16) {
        self.add_to_hash(i as usize);
    }

    #[inline]
    #[verus_spec(ensures final(self).state() == fx_add_to_hash(old(self).state(), i as usize))]
    fn write_u32(&mut self, i: u32) {
        self.add_to_hash(i as usize);
    }

    #[inline]
    #[verus_spec(ensures final(self).state() == fx_add_u64(old(self).state(), i))]
    fn write_u64(&mut self, i: u64) {
        self.add_to_hash(i as usize);
        #[cfg(target_pointer_width = "32")]
        self.add_to_hash((i >> 32) as usize);
    }

    #[inline]
    #[verus_spec(ensures final(self).state() == fx_add_u128(old(self).state(), i))]
    fn write_u128(&mut self, i: u128) {
        self.add_to_hash(i as usize);
        #[cfg(target_pointer_width = "32")]
        self.add_to_hash((i >> 32) as usize);
        self.add_to_hash((i >> 64) as usize);
        #[cfg(target_pointer_width = "32")]
        self.add_to_hash((i >> 96) as usize);
    }

    #[inline]
    #[verus_spec(ensures final(self).state() == fx_add_to_hash(old(self).state(), i))]
    fn write_usize(&mut self, i: usize) {
        self.add_to_hash(i);
    }

    #[cfg(feature = "nightly")]
    #[inline]
    fn write_length_prefix(&mut self, _len: usize) {
        // Most cases will specialize hash_slice to call write(), which encodes
        // the length already in a more efficient manner than we could here. For
        // HashDoS-resistance you would still need to include this for the
        // non-slice collection hashes, but for the purposes of rustc we do not
        // care and do not wish to pay the performance penalty of mixing in len
        // for those collections.
    }

    #[cfg(feature = "nightly")]
    #[inline]
    fn write_str(&mut self, s: &str) {
        // Similarly here, write already encodes the length, so nothing special
        // is needed.
        self.write(s.as_bytes())
    }

    #[inline]
    #[verus_spec(result => ensures result == output_rot(self.state()))]
    fn finish(&self) -> u64 {
        // Since we used a multiplicative hash our top bits have the most
        // entropy (with the top bit having the most, decreasing as you go).
        // As most hash table implementations (including hashbrown) compute
        // the bucket index from the bottom bits we want to move bits from the
        // top to the bottom. Ideally we'd rotate left by exactly the hash table
        // size, but as we don't know this we'll choose 26 bits, giving decent
        // entropy up until 2^26 table sizes. On 32-bit hosts no single rotation
        // covers both small tables and large ones, so we xor the hash with
        // itself rotated by 15 bits, putting both top and bottom bits low.

        #[cfg(target_pointer_width = "64")]
        let hash = self.hash.rotate_left(26);
        #[cfg(target_pointer_width = "32")]
        let hash = self.hash.rotate_left(15) ^ self.hash;

        hash as u64

        // A bit reversal would be even better, except hashbrown also expects
        // good entropy in the top 7 bits and a bit reverse would fill those
        // bits with low entropy. More importantly, bit reversals are very slow
        // on x86-64. A byte reversal is relatively fast, but still has a 2
        // cycle latency on x86-64 compared to the 1 cycle latency of a rotate.
        // It also suffers from the hashbrown-top-7-bit-issue.
    }
}

verus! {

// Nothing special, digits of pi.
const SEED1: u64 = 0x243f6a8885a308d3;
const SEED2: u64 = 0x13198a2e03707344;
const PREVENT_TRIVIAL_ZERO_COLLAPSE: u64 = 0xa4093822299f31d0;

// The wide code path in multiply_mix is only fast if 64-bit to 128-bit widening
// multiplication is supported by the architecture. Most 64-bit
// architectures except SPARC64 and Wasm64 support it. However, the target
// pointer width doesn't always indicate that we are dealing with a 64-bit
// architecture, as there are ABIs that reduce the pointer width, especially
// on AArch64 and x86-64. WebAssembly (regardless of pointer width) supports
// 64-bit to 128-bit widening multiplication with the `wide-arithmetic`
// proposal.
const FAST_WIDE_MUL: bool = cfg!(any(
    all(
        target_pointer_width = "64",
        not(any(target_arch = "sparc64", target_arch = "wasm64")),
    ),
    target_arch = "aarch64",
    target_arch = "x86_64",
    all(target_family = "wasm", target_feature = "wide-arithmetic"),
));

}

verus! {

/// Spec model of add_u64: one add on 64-bit, two adds on 32-bit.
pub open spec fn fx_add_u64(state: usize, i: u64) -> usize {
    if usize::MAX == 0xffffffffusize {
        fx_add_to_hash(fx_add_to_hash(state, i as usize), (i >> 32) as usize)
    } else {
        fx_add_to_hash(state, i as usize)
    }
}

}

verus! {

/// Spec model of add_u128: two adds on 64-bit, four adds on 32-bit.
pub open spec fn fx_add_u128(state: usize, i: u128) -> usize {
    if usize::MAX == 0xffffffffusize {
        fx_add_to_hash(
            fx_add_to_hash(
                fx_add_to_hash(
                    fx_add_to_hash(state, i as usize),
                    (i >> 32) as usize,
                ),
                (i >> 64) as usize,
            ),
            (i >> 96) as usize,
        )
    } else {
        fx_add_to_hash(
            fx_add_to_hash(state, i as usize),
            (i >> 64) as usize,
        )
    }
}

}

verus! {

/// Spec model of `multiply_mix`: the wide (u64 x u64 -> u128) path XORs the low
/// and high 64-bit halves of the full product; the narrow path splits both
/// operands into 32-bit halves, multiplies low-by-high in both directions and
/// XORs the second product rotated right by 32 bits into the first.
pub open spec fn multiply_mix_spec(x: u64, y: u64) -> u64 {
    if cfg!(any(
        all(
            target_pointer_width = "64",
            not(any(target_arch = "sparc64", target_arch = "wasm64")),
        ),
        target_arch = "aarch64",
        target_arch = "x86_64",
        all(target_family = "wasm", target_feature = "wide-arithmetic"),
    )) {
        let full: u128 = (x as u128).wrapping_mul(y as u128);
        let lo: u64 = full as u64;
        let hi: u64 = (full >> 64) as u64;
        lo ^ hi
    } else {
        let lx: u32 = x as u32;
        let ly: u32 = y as u32;
        let hx: u32 = (x >> 32) as u32;
        let hy: u32 = (y >> 32) as u32;
        let afull: u64 = (lx as u64).wrapping_mul(hy as u64);
        let bfull: u64 = (hx as u64).wrapping_mul(ly as u64);
        afull ^ ((bfull >> 32) | (bfull << 32))
    }
}

}

#[verus_verify]
#[verus_spec(result => ensures result == multiply_mix_spec(x, y))]
#[inline]
fn multiply_mix(x: u64, y: u64) -> u64 {
    if FAST_WIDE_MUL {
        // We compute the full u64 x u64 -> u128 product, this is a single mul
        // instruction on x86-64, one mul plus one mulhi on ARM64.
        let full = (x as u128).wrapping_mul(y as u128);
        let lo = full as u64;
        let hi = (full >> 64) as u64;

        // The middle bits of the full product fluctuate the most with small
        // changes in the input. This is the top bits of lo and the bottom bits
        // of hi. We can thus make the entire output fluctuate with small
        // changes to the input by XOR'ing these two halves.
        lo ^ hi

        // Unfortunately both 2^64 + 1 and 2^64 - 1 have small prime factors,
        // otherwise combining with + or - could result in a really strong hash, as:
        //     x * y = 2^64 * hi + lo = (-1) * hi + lo = lo - hi,   (mod 2^64 + 1)
        //     x * y = 2^64 * hi + lo =    1 * hi + lo = lo + hi,   (mod 2^64 - 1)
        // Multiplicative hashing is universal in a field (like mod p).
    } else {
        // u64 x u64 -> u128 product is prohibitively expensive on 32-bit.
        // Decompose into 32-bit parts.
        let lx = x as u32;
        let ly = y as u32;
        let hx = (x >> 32) as u32;
        let hy = (y >> 32) as u32;

        // u32 x u32 -> u64 the low bits of one with the high bits of the other.
        let afull = (lx as u64).wrapping_mul(hy as u64);
        let bfull = (hx as u64).wrapping_mul(ly as u64);

        // Combine, swapping low/high of one of them so the upper bits of the
        // product of one combine with the lower bits of the other.
        afull ^ bfull.rotate_right(32)
    }
}

verus! {

/// Little-endian u64 read from `bytes[off .. off + 8]`.
pub open spec fn le_u64(bytes: Seq<u8>, off: int) -> u64 {
    vstd::bytes::spec_u64_from_le_bytes(bytes.subrange(off, off + 8))
}

/// Little-endian u32 read from `bytes[off .. off + 4]`.
pub open spec fn le_u32(bytes: Seq<u8>, off: int) -> u32 {
    vstd::bytes::spec_u32_from_le_bytes(bytes.subrange(off, off + 4))
}

/// Spec model of the bulk loop of `hash_bytes`: each iteration consumes a
/// 16-byte block starting at `off`, while `len - 1 - off >= 16`.
pub open spec fn hash_bytes_loop(bytes: Seq<u8>, off: int, s0: u64, s1: u64) -> (u64, u64)
    decreases bytes.len() - off
{
    if bytes.len() - 1 - off >= 16 {
        let t = multiply_mix_spec(
            s0 ^ le_u64(bytes, off),
            0xa4093822299f31d0u64 ^ le_u64(bytes, off + 8),
        );
        hash_bytes_loop(bytes, off + 16, s1, t)
    } else {
        (s0, s1)
    }
}

/// Folded middle/last byte contribution used by the `len < 4` branch.
pub open spec fn hash_bytes_tiny(bytes: Seq<u8>) -> u64 {
    let len: int = bytes.len() as int;
    let hi: u8 = bytes[len - 1];
    let mid: u8 = bytes[len / 2];
    let hi64: u64 = hi as u64;
    let mid64: u64 = mid as u64;
    (hi64 << 8) | mid64
}

/// One iteration of the bulk loop of `hash_bytes`:
/// unfolding the loop model at `off` yields the model at `off + 16`.
pub proof fn lemma_hash_bytes_loop_step(
    bytes: Seq<u8>,
    off: int,
    s0: u64,
    s1: u64,
    x: u64,
    y: u64,
)
    requires
        bytes.len() - 1 - off >= 16,
        x == le_u64(bytes, off),
        y == le_u64(bytes, off + 8),
    ensures
        hash_bytes_loop(bytes, off, s0, s1) == hash_bytes_loop(
            bytes,
            off + 16,
            s1,
            multiply_mix_spec(s0 ^ x, 0xa4093822299f31d0u64 ^ y),
        ),
{
    assert(hash_bytes_loop(bytes, off, s0, s1) == hash_bytes_loop(
        bytes,
        off + 16,
        s1,
        multiply_mix_spec(s0 ^ x, 0xa4093822299f31d0u64 ^ y),
    ));
}

/// Spec model of `hash_bytes`, mirroring every branch of the implementation.
pub open spec fn hash_bytes_spec(bytes: Seq<u8>) -> u64 {
    let len = bytes.len() as int;
    if len <= 16 {
        if len >= 8 {
            let x0 = le_u64(bytes, 0);
            let x1 = le_u64(bytes, len - 8);
            multiply_mix_spec(0x243f6a8885a308d3u64 ^ x0, 0x13198a2e03707344u64 ^ x1) ^ (len as u64)
        } else if len >= 4 {
            let x0 = le_u32(bytes, 0) as u64;
            let x1 = le_u32(bytes, len - 4) as u64;
            multiply_mix_spec(0x243f6a8885a308d3u64 ^ x0, 0x13198a2e03707344u64 ^ x1) ^ (len as u64)
        } else if len > 0 {
            multiply_mix_spec(0x243f6a8885a308d3u64 ^ (bytes[0] as u64), 0x13198a2e03707344u64 ^ hash_bytes_tiny(bytes))
                ^ (len as u64)
        } else {
            multiply_mix_spec(0x243f6a8885a308d3u64, 0x13198a2e03707344u64) ^ (len as u64)
        }
    } else {
        let r = hash_bytes_loop(bytes, 0, 0x243f6a8885a308d3u64, 0x13198a2e03707344u64);
        let x0 = le_u64(bytes, len - 16);
        let x1 = le_u64(bytes, len - 8);
        multiply_mix_spec(r.0 ^ x0, r.1 ^ x1) ^ (len as u64)
    }
}

}

/// A wyhash-inspired non-collision-resistant hash for strings/slices designed
/// by Orson Peters, with a focus on small strings and small codesize.
///
/// The 64-bit version of this hash passes the SMHasher3 test suite on the full
/// 64-bit output, that is, f(hash_bytes(b) ^ f(seed)) for some good avalanching
/// permutation f() passed all tests with zero failures. When using the 32-bit
/// version of multiply_mix this hash has a few non-catastrophic failures where
/// there are a handful more collisions than an optimal hash would give.
///
/// We don't bother avalanching here as we'll feed this hash into a
/// multiplication after which we take the high bits, which avalanches for us.
#[verus_verify]
#[verus_spec(result => ensures result == hash_bytes_spec(bytes@))]
#[inline]
fn hash_bytes(bytes: &[u8]) -> u64 {
    let len = bytes.len();
    let mut s0 = SEED1;
    let mut s1 = SEED2;

    if len <= 16 {
        // XOR the input into s0, s1.
        if len >= 8 {
            // Origin Rust: upstream `u64::from_le_bytes(bytes[0..8].try_into().unwrap())`
            let x0 = u64::from_le_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            // Origin Rust: upstream `u64::from_le_bytes(bytes[len - 8..].try_into().unwrap())`
            let x1 = u64::from_le_bytes([
                bytes[len - 8],
                bytes[len - 7],
                bytes[len - 6],
                bytes[len - 5],
                bytes[len - 4],
                bytes[len - 3],
                bytes[len - 2],
                bytes[len - 1],
            ]);
            s0 ^= x0;
            s1 ^= x1;

            proof! {
                assert(bytes@.subrange(0, 8) =~= seq![
                    bytes@[0], bytes@[1], bytes@[2], bytes@[3],
                    bytes@[4], bytes@[5], bytes@[6], bytes@[7],
                ]);
                assert(bytes@.subrange(len as int - 8, len as int) =~= seq![
                    bytes@[len as int - 8], bytes@[len as int - 7],
                    bytes@[len as int - 6], bytes@[len as int - 5],
                    bytes@[len as int - 4], bytes@[len as int - 3],
                    bytes@[len as int - 2], bytes@[len as int - 1],
                ]);
                assert(x0 == le_u64(bytes@, 0));
                assert(x1 == le_u64(bytes@, len as int - 8));
                assert(multiply_mix_spec(s0, s1) ^ (len as u64) == hash_bytes_spec(bytes@));
            }
        } else if len >= 4 {
            // Origin Rust: upstream `u32::from_le_bytes(bytes[0..4].try_into().unwrap())`
            let x0 = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64;
            // Origin Rust: upstream `u32::from_le_bytes(bytes[len - 4..].try_into().unwrap())`
            let x1 = u32::from_le_bytes([
                bytes[len - 4],
                bytes[len - 3],
                bytes[len - 2],
                bytes[len - 1],
            ]) as u64;
            s0 ^= x0;
            s1 ^= x1;

            proof! {
                assert(bytes@.subrange(0, 4) =~= seq![
                    bytes@[0], bytes@[1], bytes@[2], bytes@[3],
                ]);
                assert(bytes@.subrange(len as int - 4, len as int) =~= seq![
                    bytes@[len as int - 4], bytes@[len as int - 3],
                    bytes@[len as int - 2], bytes@[len as int - 1],
                ]);
                assert(x0 == le_u32(bytes@, 0) as u64);
                assert(x1 == le_u32(bytes@, len as int - 4) as u64);
                assert(multiply_mix_spec(s0, s1) ^ (len as u64) == hash_bytes_spec(bytes@));
            }
        } else if len > 0 {
            let lo = bytes[0];
            let mid = bytes[len / 2];
            let hi = bytes[len - 1];
            s0 ^= lo as u64;
            s1 ^= ((hi as u64) << 8) | mid as u64;

            proof! {
                assert(lo == bytes@[0]);
                assert(mid == bytes@[len as int / 2]);
                assert(hi == bytes@[len as int - 1]);
                assert(hash_bytes_tiny(bytes@) == ((hi as u64) << 8) | (mid as u64));
                assert(multiply_mix_spec(s0, s1) ^ (len as u64) == hash_bytes_spec(bytes@));
            }
        }
        proof! {
            assert(multiply_mix_spec(s0, s1) ^ (len as u64) == hash_bytes_spec(bytes@));
        }
    } else {
        // Handle bulk (can partially overlap with suffix).
        // Origin Rust: upstream `for chunk in bytes[..len - 1].chunks_exact(16)`
        let bulk_end = len - 1;
        let mut off: usize = 0;
        #[verus_spec(invariant
            bulk_end == len - 1,
            bulk_end < bytes.len(),
            off <= bulk_end,
            off % 16 == 0,
            hash_bytes_loop(bytes@, 0, SEED1, SEED2) == hash_bytes_loop(bytes@, off as int, s0, s1),
            decreases bulk_end - off,
        )]
        while bulk_end - off >= 16 {
            // Origin Rust: upstream `u64::from_le_bytes((&chunk[..8]).try_into().unwrap())`
            let x = u64::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
                bytes[off + 4],
                bytes[off + 5],
                bytes[off + 6],
                bytes[off + 7],
            ]);
            // Origin Rust: upstream `u64::from_le_bytes((&chunk[8..]).try_into().unwrap())`
            let y = u64::from_le_bytes([
                bytes[off + 8],
                bytes[off + 9],
                bytes[off + 10],
                bytes[off + 11],
                bytes[off + 12],
                bytes[off + 13],
                bytes[off + 14],
                bytes[off + 15],
            ]);

            proof! {
                assert(bytes@.subrange(off as int, off as int + 8) =~= seq![
                    bytes@[off as int], bytes@[off as int + 1], bytes@[off as int + 2],
                    bytes@[off as int + 3], bytes@[off as int + 4], bytes@[off as int + 5],
                    bytes@[off as int + 6], bytes@[off as int + 7],
                ]);
                assert(bytes@.subrange(off as int + 8, off as int + 16) =~= seq![
                    bytes@[off as int + 8], bytes@[off as int + 9], bytes@[off as int + 10],
                    bytes@[off as int + 11], bytes@[off as int + 12], bytes@[off as int + 13],
                    bytes@[off as int + 14], bytes@[off as int + 15],
                ]);
                assert(x == le_u64(bytes@, off as int));
                assert(y == le_u64(bytes@, off as int + 8));
                lemma_hash_bytes_loop_step(bytes@, off as int, s0, s1, x, y);
            }

            // Replace s1 with a mix of s0, x, and y, and s0 with s1.
            // This ensures the compiler can unroll this loop into two
            // independent streams, one operating on s0, the other on s1.
            //
            // Since zeroes are a common input we prevent an immediate trivial
            // collapse of the hash function by XOR'ing a constant with y.
            let t = multiply_mix(s0 ^ x, PREVENT_TRIVIAL_ZERO_COLLAPSE ^ y);
            s0 = s1;
            s1 = t;
            off = off + 16;
        }

        proof! {
            assert(bytes@.len() == len as int);
            assert(bulk_end == len - 1);
            assert(bulk_end - off < 16);
            assert(bytes@.len() - 1 - (off as int) < 16);
            assert(SEED1 == 0x243f6a8885a308d3u64);
            assert(SEED2 == 0x13198a2e03707344u64);
            assert(hash_bytes_loop(bytes@, off as int, s0, s1) == (s0, s1));
            assert(hash_bytes_loop(bytes@, 0, 0x243f6a8885a308d3u64, 0x13198a2e03707344u64) == (s0, s1));
        }

        // Origin Rust: upstream `let suffix = &bytes[len - 16..];` with
        // `suffix[0..8].try_into().unwrap()` and `suffix[8..16].try_into().unwrap()`
        let x0 = u64::from_le_bytes([
            bytes[len - 16],
            bytes[len - 15],
            bytes[len - 14],
            bytes[len - 13],
            bytes[len - 12],
            bytes[len - 11],
            bytes[len - 10],
            bytes[len - 9],
        ]);
        let x1 = u64::from_le_bytes([
            bytes[len - 8],
            bytes[len - 7],
            bytes[len - 6],
            bytes[len - 5],
            bytes[len - 4],
            bytes[len - 3],
            bytes[len - 2],
            bytes[len - 1],
        ]);
        s0 ^= x0;
        s1 ^= x1;

        proof! {
            assert(bytes@.subrange(len as int - 16, len as int - 8) =~= seq![
                bytes@[len as int - 16], bytes@[len as int - 15],
                bytes@[len as int - 14], bytes@[len as int - 13],
                bytes@[len as int - 12], bytes@[len as int - 11],
                bytes@[len as int - 10], bytes@[len as int - 9],
            ]);
            assert(bytes@.subrange(len as int - 8, len as int) =~= seq![
                bytes@[len as int - 8], bytes@[len as int - 7],
                bytes@[len as int - 6], bytes@[len as int - 5],
                bytes@[len as int - 4], bytes@[len as int - 3],
                bytes@[len as int - 2], bytes@[len as int - 1],
            ]);
            assert(x0 == le_u64(bytes@, len as int - 16));
            assert(x1 == le_u64(bytes@, len as int - 8));
            assert(multiply_mix_spec(s0, s1) ^ (len as u64) == hash_bytes_spec(bytes@));
        }
    }

    multiply_mix(s0, s1) ^ (len as u64)
}

/// An implementation of [`BuildHasher`] that produces [`FxHasher`]s.
///
/// ```
/// use std::hash::BuildHasher;
/// use rustc_hash::FxBuildHasher;
/// assert_ne!(FxBuildHasher.hash_one(1), FxBuildHasher.hash_one(2));
/// ```
#[verus_verify]
#[derive(Copy, Clone)]
#[cfg_attr(not(feature = "nightly"), derive(Default))]
#[cfg_attr(feature = "nightly", derive_const(Default))]
pub struct FxBuildHasher;

#[verus_verify]
impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[verus_spec(result => ensures result.state() == 0)]
    fn build_hasher(&self) -> FxHasher {
        FxHasher::default()
    }
}

#[cfg(test)]
mod tests {

    #[cfg(not(any(target_pointer_width = "64", target_pointer_width = "32")))]
    compile_error!("The test suite only supports 64 bit and 32 bit usize");

    use crate::{FxBuildHasher, FxHasher};
    use core::hash::{BuildHasher, Hash, Hasher};

    macro_rules! test_hash {
        (
            $(
                hash($value:expr) == $result:expr,
            )*
        ) => {
            $(
                assert_eq!(FxBuildHasher.hash_one($value), $result);
            )*
        };
    }

    const B32: bool = cfg!(target_pointer_width = "32");

    #[test]
    fn unsigned() {
        test_hash! {
            hash(0_u8) == 0,
            hash(1_u8) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_u8) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(u8::MAX) == if B32 { 2015352548 } else { 1211781028898739645 },

            hash(0_u16) == 0,
            hash(1_u16) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_u16) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(u16::MAX) == if B32 { 521433889 } else { 16279819243059860173 },

            hash(0_u32) == 0,
            hash(1_u32) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_u32) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(u32::MAX) == if B32 { 557394999 } else { 7729994835221066939 },

            hash(0_u64) == 0,
            hash(1_u64) == if B32 { 534423318 } else { 12157901119326311915 },
            hash(100_u64) == if B32 { 1090968998 } else { 16751747135202103309 },
            hash(u64::MAX) == if B32 { 1623676783 } else { 6288842954450348564 },

            hash(0_u128) == 0,
            hash(1_u128) == if B32 { 1382433686 } else { 13032756267696824044 },
            hash(100_u128) == if B32 { 4112315971 } else { 12003541609544029302 },
            hash(u128::MAX) == if B32 { 293161465 } else { 11702830760530184999 },

            hash(0_usize) == 0,
            hash(1_usize) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_usize) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(usize::MAX) == if B32 { 557394999 } else { 6288842954450348564 },
        }
    }

    #[test]
    fn signed() {
        test_hash! {
            hash(i8::MIN) == if B32 { 2633145177 } else { 6684841074112525780 },
            hash(0_i8) == 0,
            hash(1_i8) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_i8) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(i8::MAX) == if B32 { 2475303758 } else { 12973684028562874344 },

            hash(i16::MIN) == if B32 { 4075739511 } else { 14218860181193086044 },
            hash(0_i16) == 0,
            hash(1_i16) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_i16) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(i16::MAX) == if B32 { 2449905064 } else { 2060959061933882993 },

            hash(i32::MIN) == if B32 { 2147500032 } else { 9943947977240134995 },
            hash(0_i32) == 0,
            hash(1_i32) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_i32) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(i32::MAX) == if B32 { 2704895031 } else { 16232790931690483559 },

            hash(i64::MIN) == if B32 { 2147500032 } else { 33554432 },
            hash(0_i64) == 0,
            hash(1_i64) == if B32 { 534423318 } else { 12157901119326311915 },
            hash(100_i64) == if B32 { 1090968998 } else { 16751747135202103309 },
            hash(i64::MAX) == if B32 { 3771144047 } else { 6288842954483902996 },

            hash(i128::MIN) == if B32 { 2147500032 } else { 33554432 },
            hash(0_i128) == 0,
            hash(1_i128) == if B32 { 1382433686 } else { 13032756267696824044 },
            hash(100_i128) == if B32 { 4112315971 } else { 12003541609544029302 },
            hash(i128::MAX) == if B32 { 2440628729 } else { 11702830760496630567 },

            hash(isize::MIN) == if B32 { 2147500032 } else { 33554432 },
            hash(0_isize) == 0,
            hash(1_isize) == if B32 { 557427766 } else { 12157901119326311915 },
            hash(100_isize) == if B32 { 621390405 } else { 16751747135202103309 },
            hash(isize::MAX) == if B32 { 2704895031 } else { 6288842954483902996 },
        }
    }

    // Avoid relying on any `Hash` implementations in the standard library.
    struct HashBytes(&'static [u8]);
    impl Hash for HashBytes {
        fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
            state.write(self.0);
        }
    }

    #[test]
    fn bytes() {
        // hash_bytes switches on FAST_WIDE_MUL, not on the pointer width (sparc64,
        // wasm64, x32 differ), so its output is checked on its own.
        let cases: [(&'static [u8], u64, u64); 7] = [
            (&[], 13552182361643986041, 6398219332485446074),
            (&[0], 13552182361643986040, 6398219332485446075),
            (
                &[0, 0, 0, 0, 0, 0],
                13552182361643986047,
                6398219332485446076,
            ),
            (&[1], 10580924555875936714, 4607226525311460241),
            (&[2], 6965475327902951178, 1379587498573403527),
            (b"uwu", 17880280339105047313, 16238018358461043465),
            (
                b"These are some bytes for testing rustc_hash.",
                3973471250924914435,
                2391387098213800332,
            ),
        ];

        for (bytes, wide, narrow) in cases {
            let expected = if crate::FAST_WIDE_MUL { wide } else { narrow };
            assert_eq!(crate::hash_bytes(bytes), expected);
            assert_eq!(
                FxBuildHasher.hash_one(HashBytes(bytes)),
                FxBuildHasher.hash_one(expected)
            );
        }
    }

    #[test]
    fn with_seed_actually_different() {
        let seeds = [
            [1, 2],
            [42, 17],
            [124436707, 99237],
            [usize::MIN, usize::MAX],
        ];

        for [a_seed, b_seed] in seeds {
            let a = || FxHasher::with_seed(a_seed);
            let b = || FxHasher::with_seed(b_seed);

            for x in u8::MIN..=u8::MAX {
                let mut a = a();
                let mut b = b();

                x.hash(&mut a);
                x.hash(&mut b);

                assert_ne!(a.finish(), b.finish())
            }
        }
    }
}
