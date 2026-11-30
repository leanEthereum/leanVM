//! The C memory functions the binary calls, defined here in place of the C library's, so the x86 proofs cover them.
//! As the C library's: a copy or fill of up to 64 bytes is two overlapping fixed-size moves, one of up to
//! `REP_FROM` bytes a loop of 32-byte moves, a longer one `rep movsb` or `rep stosb` (which starts slowly); the
//! comparison is a byte loop. Inline assembly and fixed-size moves keep the compiler from turning a body back into a
//! call to itself.

use core::arch::asm;
use core::ffi::c_void;

/// Above this many bytes, a copy or fill is `rep movsb` or `rep stosb`.
const REP_FROM: usize = 4096;

/// C's `memcpy`.
///
/// # Safety
/// `src` is readable and `dst` writable for `n` bytes, and the two do not overlap.
#[unsafe(no_mangle)]
#[cfg_attr(leanvm_fv, inline(never))]
pub unsafe extern "C" fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let (d, s) = (dst.cast::<u8>(), src.cast::<u8>());
    // SAFETY: the caller's contract; each pair covers `[0, n)` with in-bounds moves, as `K <= n` for its `K`.
    unsafe {
        match n {
            0 => {}
            1 => *d = *s,
            2..4 => pair::<2>(d, s, n),
            4..8 => pair::<4>(d, s, n),
            8..16 => pair::<8>(d, s, n),
            16..32 => pair::<16>(d, s, n),
            32..=64 => pair::<32>(d, s, n),
            65..=REP_FROM => {
                // 32 bytes at a time, then the last 32.
                let mut i = 0;
                while n - i > 32 {
                    asm!("vmovdqu {t}, [{s}]", "vmovdqu [{d}], {t}", s = in(reg) s.add(i), d = in(reg) d.add(i),
                        t = out(ymm_reg) _, options(nostack, preserves_flags));
                    i += 32;
                }
                pair::<32>(d, s, n);
            }
            // The direction flag is clear at every call, as the ABI requires.
            _ => asm!("rep movsb", inout("rcx") n => _, inout("rdi") d => _, inout("rsi") s => _,
                options(nostack, preserves_flags)),
        }
    }
    dst
}

/// The first and the last `K` bytes of `src` to `dst`, both read before either is written: all `n` bytes for
/// `K <= n <= 2K`.
///
/// # Safety
/// As [`memcpy`], with `K <= n`.
#[inline(always)]
unsafe fn pair<const K: usize>(dst: *mut u8, src: *const u8, n: usize) {
    // SAFETY: the caller's contract.
    unsafe {
        let (head, tail) = (
            src.cast::<[u8; K]>().read_unaligned(),
            src.add(n - K).cast::<[u8; K]>().read_unaligned(),
        );
        dst.cast::<[u8; K]>().write_unaligned(head);
        dst.add(n - K).cast::<[u8; K]>().write_unaligned(tail);
    }
}

/// C's `memmove`: [`memcpy`] when the two do not overlap, else `rep movsb` forwards when `dst` starts first,
/// backwards from the last byte when it starts inside the source.
///
/// # Safety
/// `src` is readable and `dst` writable for `n` bytes.
#[unsafe(no_mangle)]
#[cfg_attr(leanvm_fv, inline(never))]
pub unsafe extern "C" fn memmove(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let (d, s) = (dst.addr(), src.addr());
    if d + n <= s || s + n <= d {
        // SAFETY: the caller's contract, the two apart.
        return unsafe { memcpy(dst, src, n) };
    }
    if d <= s {
        // SAFETY: the caller's contract; going up, each byte is read before the copy writes over it. The direction
        // flag is clear at every call.
        unsafe {
            asm!("rep movsb", inout("rcx") n => _, inout("rdi") dst => _, inout("rsi") src => _,
                options(nostack, preserves_flags));
        }
        return dst;
    }
    // SAFETY: the caller's contract; `0 < n` here, as the two overlap, so the last bytes exist, and going down each
    // byte is read before the copy writes over it. The direction flag is set for the copy and cleared after it.
    unsafe {
        asm!("std", "rep movsb", "cld", inout("rcx") n => _, inout("rdi") dst.cast::<u8>().add(n - 1) => _,
            inout("rsi") src.cast::<u8>().add(n - 1) => _, options(nostack));
    }
    dst
}

/// C's `memset`.
///
/// # Safety
/// `dst` is writable for `n` bytes.
#[unsafe(no_mangle)]
#[cfg_attr(leanvm_fv, inline(never))]
pub unsafe extern "C" fn memset(dst: *mut c_void, c: i32, n: usize) -> *mut c_void {
    let (d, byte) = (dst.cast::<u8>(), c as u8);
    // SAFETY: the caller's contract; each pair covers `[0, n)` with in-bounds stores, as `K <= n` for its `K`.
    unsafe {
        match n {
            0 => {}
            1 => *d = byte,
            2..4 => fill_pair::<2>(d, byte, n),
            4..8 => fill_pair::<4>(d, byte, n),
            8..16 => fill_pair::<8>(d, byte, n),
            16..32 => fill_pair::<16>(d, byte, n),
            32..=64 => fill_pair::<32>(d, byte, n),
            65..=REP_FROM => {
                // 32 bytes at a time, then the last 32.
                let fill = [byte; 32];
                let mut i = 0;
                while n - i > 32 {
                    asm!("vmovdqu {t}, [{f}]", "vmovdqu [{d}], {t}", f = in(reg) fill.as_ptr(), d = in(reg) d.add(i),
                        t = out(ymm_reg) _, options(nostack, preserves_flags));
                    i += 32;
                }
                fill_pair::<32>(d, byte, n);
            }
            // The direction flag is clear at every call.
            _ => asm!("rep stosb", inout("rcx") n => _, inout("rdi") d => _, in("al") byte,
                options(nostack, preserves_flags)),
        }
    }
    dst
}

/// `byte` to the first and the last `K` bytes of `dst`: all `n` bytes for `K <= n <= 2K`.
///
/// # Safety
/// As [`memset`], with `K <= n`.
#[inline(always)]
unsafe fn fill_pair<const K: usize>(dst: *mut u8, byte: u8, n: usize) {
    // SAFETY: the caller's contract.
    unsafe {
        dst.cast::<[u8; K]>().write_unaligned([byte; K]);
        dst.add(n - K).cast::<[u8; K]>().write_unaligned([byte; K]);
    }
}

/// C's `memcmp`: the difference of the first unequal bytes, as unsigned, or `0`.
///
/// # Safety
/// `a` and `b` are readable for `n` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    let (a, b) = (a.cast::<u8>(), b.cast::<u8>());
    for i in 0..n {
        // SAFETY: the caller's contract, `i < n`.
        let (x, y) = unsafe { (*a.add(i), *b.add(i)) };
        if x != y {
            return i32::from(x) - i32::from(y);
        }
    }
    0
}

/// C's `bcmp`: `0` exactly when the bytes are equal.
///
/// # Safety
/// `a` and `b` are readable for `n` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    // SAFETY: the caller's contract.
    unsafe { memcmp(a, b, n) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A buffer of distinct-looking bytes.
    fn pattern(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i * 7 + 3) as u8).collect()
    }

    /// Every path's sizes, overlapping both ways and apart, against byte-by-byte expectations.
    #[test]
    fn copies_moves_and_fills_match_bytes() {
        for n in [
            0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 96, 127, 4095, 4096, 4097, 5000,
        ] {
            for off in [1, 7, 32, 65, n + 3] {
                let len = n + off + 8;
                let old = pattern(len);
                for (from, to) in [(0, off), (off, 0)] {
                    let mut b = pattern(len);
                    // SAFETY: both ranges lie in `b`.
                    unsafe { memmove(b.as_mut_ptr().add(to).cast(), b.as_ptr().add(from).cast(), n) };
                    let want = |i: usize| {
                        if (to..to + n).contains(&i) {
                            old[from + i - to]
                        } else {
                            old[i]
                        }
                    };
                    assert!(
                        (0..len).all(|i| b[i] == want(i)),
                        "memmove {n} bytes from {from} to {to}"
                    );
                }
                let (src, mut dst) = (pattern(n), vec![0xee; n + 2]);
                // SAFETY: `src` has `n` bytes, `dst` more, apart.
                unsafe { memcpy(dst.as_mut_ptr().add(1).cast(), src.as_ptr().cast(), n) };
                assert!(
                    dst[1..=n] == src[..] && dst[0] == 0xee && dst[n + 1] == 0xee,
                    "memcpy {n} bytes"
                );
                // SAFETY: `dst` has `n + 2` bytes.
                unsafe { memset(dst.as_mut_ptr().add(1).cast(), 0x5a, n) };
                assert!(
                    dst[1..=n].iter().all(|&x| x == 0x5a) && dst[n + 1] == 0xee,
                    "memset {n} bytes"
                );
            }
        }
    }
}
