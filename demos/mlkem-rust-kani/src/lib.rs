#![forbid(unsafe_code)]

//! FIPS 203 (ML-KEM) float-free, panic-free modular arithmetic in safe Rust,
//! verified with `#[kani::proof]` harnesses and gated by ZeroFloat `zf-guard`.

pub const Q: u32 = 3329;
pub const R: u32 = 65536;
pub const QINV_NEG: u32 = 3327;
pub const BARRETT_V: u64 = 20158;
pub const BARRETT_SHIFT: u32 = 26;

/// Constant-time Barrett reduction modulo q = 3329 for inputs a < q^2.
#[inline]
pub fn barrett_reduce(a: u32) -> u32 {
    let t = (((a as u64) * BARRETT_V) >> BARRETT_SHIFT) as u32;
    let r = a - t * Q;
    if r >= Q {
        r - Q
    } else {
        r
    }
}

/// Unsigned Montgomery reduction modulo q = 3329 with radix R = 2^16.
#[inline]
pub fn montgomery_reduce(a: u32) -> u32 {
    let u = a.wrapping_mul(QINV_NEG) & (R - 1);
    let num = (a as u64) + (u as u64) * (Q as u64);
    (num >> 16) as u32
}

/// Modular addition on canonical residues [0, q).
#[inline]
pub fn mod_add(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= Q {
        s - Q
    } else {
        s
    }
}

/// Modular subtraction on canonical residues [0, q).
#[inline]
pub fn mod_sub(a: u32, b: u32) -> u32 {
    if a >= b {
        a - b
    } else {
        a + Q - b
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn mlkem_barrett_reduce_sound() {
        let a: u32 = kani::any();
        if a < Q * Q {
            let r = barrett_reduce(a);
            let t = (((a as u64) * BARRETT_V) >> BARRETT_SHIFT) as u32;
            let q_hat = if a - t * Q >= Q { t + 1 } else { t };
            kani::cover!(a > Q && r > 0, "barrett_nontrivial_reduction_reachable");
            assert!(r < Q);
            // Division-free exact Euclidean division identity: a = q_hat * Q + r, 0 <= r < Q
            assert!(a == q_hat * Q + r);
        }
    }

    #[kani::proof]
    fn mlkem_montgomery_reduce_sound() {
        let a: u32 = kani::any();
        if a < Q * R {
            let m = montgomery_reduce(a);
            let u = a.wrapping_mul(QINV_NEG) & (R - 1);
            kani::cover!(a > R && m > 0, "montgomery_nontrivial_reduction_reachable");
            // Exact Montgomery identity: m * R == a + u * Q  ==>  m * R ≡ a (mod Q),
            // plus strict output bound m < 2 * Q.
            assert!((m as u64) * (R as u64) == (a as u64) + (u as u64) * (Q as u64));
            assert!(m < 2 * Q);
        }
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn mlkem_mod_add_sub_roundtrip() {
        let mut acc: u32 = 0;
        let step: u32 = kani::any();
        if step < Q {
            for _ in 0..4 {
                acc = mod_add(acc, step);
            }
            for _ in 0..4 {
                acc = mod_sub(acc, step);
            }
            kani::cover!(step > 0, "bounded_ntt_loop_reachable");
            assert!(acc == 0);
        }
        let a: u32 = kani::any();
        let b: u32 = kani::any();
        if a < Q && b < Q {
            let s = mod_add(a, b);
            let d = mod_sub(a, b);
            kani::cover!(a + b >= Q, "mod_add_wraparound_reachable");
            assert!(s < Q && d < Q);
            // Exact division-free modular addition, subtraction, and inverse laws:
            assert!(s == a + b || s + Q == a + b);
            assert!(mod_add(d, b) == a);
            assert!(mod_sub(s, b) == a);
            assert!(mod_add(s, d) == mod_add(a, a));
        }
    }
}
