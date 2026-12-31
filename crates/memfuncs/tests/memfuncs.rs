//! The four functions against bytes computed one at a time from a formula: every size from 0 to 300 at every pair of
//! offsets modulo 32, larger sizes at fewer pairs, `memmove` with its areas overlapping both ways, and every byte
//! outside the written area unchanged. The expected bytes never go through `memcpy` or `bcmp`, which this test binary
//! links from the crate under test.

#![cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]

use core::ffi::c_void;
use memfuncs::{bcmp, memcpy, memmove, memset};

/// Bytes on each side of the areas, which no function may touch.
const GUARD: usize = 40;

/// A byte of a pattern that repeats only every 251 bytes, so no shift of one area matches another.
fn pattern(seed: u8, i: usize) -> u8 {
    ((i % 251) as u8).wrapping_mul(97).wrapping_add(seed)
}

fn buffer(seed: u8, len: usize) -> Vec<u8> {
    (0..len).map(|i| pattern(seed, i)).collect()
}

/// The sizes and, for each, the offset pairs: all of them up to 300 bytes, above it those with an offset 0 or both
/// equal.
fn cases() -> impl Iterator<Item = (usize, usize, usize)> {
    let large = [301, 1000, 4096, 4099, 65_536 + 13, (1 << 20) + 5];
    (0..=300).chain(large).flat_map(|n| {
        (0..32)
            .flat_map(move |a| (0..32).map(move |b| (n, a, b)))
            .filter(|&(n, a, b)| n <= 300 || a == 0 || b == 0 || a == b)
    })
}

/// Checks each byte of `actual` against `expected` of its index.
fn check(actual: &[u8], expected: impl Fn(usize) -> u8, what: &str) {
    for (i, &byte) in actual.iter().enumerate() {
        assert_eq!(byte, expected(i), "{what}: byte {i}");
    }
}

#[test]
fn memcpy_copies_the_area_only() {
    for (n, a, b) in cases() {
        let src = buffer(1, GUARD + 32 + n + GUARD);
        let mut dest = buffer(2, GUARD + 32 + n + GUARD);
        let (d, s) = (GUARD + a, GUARD + b);
        let what = format!("memcpy n = {n}, dest at {a}, src at {b}");
        // SAFETY: both areas lie inside their buffers, which are apart.
        let r = unsafe { memcpy(dest.as_mut_ptr().add(d).cast(), src.as_ptr().add(s).cast(), n) };
        assert_eq!(r, dest.as_mut_ptr().wrapping_add(d).cast::<c_void>(), "{what}: return");
        check(
            &dest,
            |i| {
                if (d..d + n).contains(&i) {
                    pattern(1, i - d + s)
                } else {
                    pattern(2, i)
                }
            },
            &what,
        );
    }
}

#[test]
fn memmove_copies_overlapping_areas_both_ways() {
    // `dest` from 0 to 31 bytes and `src` from 0 to 63 bytes past the guard: `src` below, at and above `dest`.
    for (n, a, b) in cases().flat_map(|(n, a, b)| [(n, a, b), (n, a, b + 32)]) {
        let mut buf = buffer(3, GUARD + 64 + n + GUARD);
        let (d, s) = (GUARD + a, GUARD + b);
        let what = format!("memmove n = {n}, dest at {a}, src at {b}");
        let p = buf.as_mut_ptr();
        // SAFETY: both areas lie inside `buf`.
        let r = unsafe { memmove(p.add(d).cast(), p.add(s).cast(), n) };
        assert_eq!(r, p.wrapping_add(d).cast::<c_void>(), "{what}: return");
        check(
            &buf,
            |i| {
                if (d..d + n).contains(&i) {
                    pattern(3, i - d + s)
                } else {
                    pattern(3, i)
                }
            },
            &what,
        );
    }
}

#[test]
fn memset_fills_the_area_only() {
    // `c` is an `int`, of which `memset` writes the low byte.
    for c in [0, 0xa5, -1, 0x1_23] {
        for (n, a, _) in cases().filter(|&(_, _, b)| b == 0) {
            let mut dest = buffer(4, GUARD + 32 + n + GUARD);
            let d = GUARD + a;
            let what = format!("memset c = {c}, n = {n}, dest at {a}");
            // SAFETY: the area lies inside `dest`.
            let r = unsafe { memset(dest.as_mut_ptr().add(d).cast(), c, n) };
            assert_eq!(r, dest.as_mut_ptr().wrapping_add(d).cast::<c_void>(), "{what}: return");
            check(
                &dest,
                |i| {
                    if (d..d + n).contains(&i) {
                        c as u8
                    } else {
                        pattern(4, i)
                    }
                },
                &what,
            );
        }
    }
}

#[test]
fn bcmp_compares_the_area_only() {
    for (n, a, b) in cases() {
        let x = buffer(5, GUARD + 32 + n + GUARD);
        // `y` holds `x`'s area at offset `b`, and differs from `x` on the bytes just outside it.
        let (xs, ys) = (GUARD + a, GUARD + b);
        let mut y: Vec<u8> = (0..x.len())
            .map(|i| (i + xs).wrapping_sub(ys))
            .map(|j| {
                if (xs..xs + n).contains(&j) {
                    pattern(5, j)
                } else {
                    !pattern(5, j)
                }
            })
            .collect();
        let what = format!("bcmp n = {n}, at {a} and {b}");
        // SAFETY: both areas lie inside their buffers.
        let equal = unsafe { bcmp(x.as_ptr().add(xs).cast(), y.as_ptr().add(ys).cast(), n) };
        assert_eq!(equal, 0, "{what}: equal areas");
        // A flipped high or low bit at each of the last 33 positions, which the word and byte loops read, and at every
        // position (at offsets 0 and 0 up to 300 bytes) or a few.
        let every = if n > 300 {
            4099
        } else if a == 0 && b == 0 {
            1
        } else {
            61
        };
        for k in (0..n).filter(|&k| k % every == 0 || n - k <= 33) {
            for bit in [0x80, 0x01] {
                y[ys + k] ^= bit;
                // SAFETY: both areas lie inside their buffers.
                let differ = unsafe { bcmp(x.as_ptr().add(xs).cast(), y.as_ptr().add(ys).cast(), n) };
                assert_ne!(differ, 0, "{what}: byte {k} differs");
                y[ys + k] ^= bit;
            }
        }
    }
}
