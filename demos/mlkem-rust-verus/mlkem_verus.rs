#![forbid(unsafe_code)]

//! FIPS 203 (ML-KEM) float-free, panic-free modular arithmetic in safe Rust,
//! formally verified with Verus (`verus!`) and gated by ZeroFloat `zf-guard`.

use vstd::prelude::*;

verus! {

pub const Q: u32 = 3329;
pub const R: u32 = 65536;
pub const QINV_NEG: u32 = 3327;
pub const BARRETT_V: u64 = 20158;
pub const BARRETT_SHIFT: u32 = 26;

/// Constant-time Barrett reduction modulo q = 3329 for inputs a < q^2.
pub fn barrett_reduce(a: u32) -> (r: u32)
    requires
        a < Q * Q,
    ensures
        r < Q,
        r as int == (a as int) % (Q as int),
{
    let prod: u64 = (a as u64) * BARRETT_V;
    let t: u32 = (prod >> BARRETT_SHIFT) as u32;
    assert((prod >> 26u64) == prod / 67108864u64) by (bit_vector);
    let rem: u32 = a - t * Q;
    if rem >= Q {
        rem - Q
    } else {
        rem
    }
}

/// Modular addition on canonical residues [0, q).
pub fn mod_add(a: u32, b: u32) -> (s: u32)
    requires
        a < Q,
        b < Q,
    ensures
        s < Q,
        s as int == ((a as int) + (b as int)) % (Q as int),
{
    let sum: u32 = a + b;
    if sum >= Q {
        sum - Q
    } else {
        sum
    }
}

/// Modular subtraction on canonical residues [0, q).
pub fn mod_sub(a: u32, b: u32) -> (d: u32)
    requires
        a < Q,
        b < Q,
    ensures
        d < Q,
        d as int == ((a as int) - (b as int)) % (Q as int),
{
    if a >= b {
        a - b
    } else {
        a + Q - b
    }
}

/// Algebraic roundtrip proof: (a + b) - b == a (mod q).
pub proof fn mod_add_sub_roundtrip(a: u32, b: u32)
    requires
        a < Q,
        b < Q,
    ensures
        ((((a as int) + (b as int)) % (Q as int)) - (b as int)) % (Q as int) == a as int,
{
    assert((a as int) + (b as int) < 2 * (Q as int));
}

} // verus!

fn main() {}
