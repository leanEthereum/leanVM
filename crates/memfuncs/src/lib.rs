//! `memcpy`, `memmove`, `memset` and `bcmp`, which replace the C library's in a program that links this crate.
//!
//! Only a final executable or shared library links it (`leanvm-bench` with its `memfuncs` feature, the Python and
//! Node.js modules), never a shared crate or a static library. The symbols are hidden: only the code linked into the
//! same file calls them, and the C library, the other shared libraries and a host program keep their own. A static
//! library would still give them to every object its host links. The crate defines them on Linux on x86-64 and
//! AArch64, and is empty elsewhere.
//!
//! Each function is a loop of vector moves, then one of 8-byte words, then one of bytes, with no alignment test. The
//! vectors are 32 bytes on x86-64 when the build enables AVX2, else 16 bytes (SSE2, NEON): a process has one
//! `memcpy`, so it must run on every CPU the build runs on. The crate is `no_builtins`, so LLVM does not turn these
//! loops back into calls of themselves.

#![no_std]
#![no_builtins]
#![cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]

use core::ffi::c_void;
use vector::{W, differ, load, splat, store};

core::arch::global_asm!(".hidden memcpy", ".hidden memmove", ".hidden memset", ".hidden bcmp");

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod vector {
    use core::arch::x86_64::*;

    pub const W: usize = 32;

    #[inline(always)]
    pub unsafe fn load(p: *const u8) -> __m256i {
        // SAFETY: the caller's contract, `W` readable bytes at `p`.
        unsafe { _mm256_loadu_si256(p.cast()) }
    }

    #[inline(always)]
    pub unsafe fn store(p: *mut u8, v: __m256i) {
        // SAFETY: the caller's contract, `W` writable bytes at `p`.
        unsafe { _mm256_storeu_si256(p.cast(), v) }
    }

    #[inline(always)]
    pub fn splat(b: u8) -> __m256i {
        // SAFETY: the build enables AVX2 (this module's `cfg`).
        unsafe { _mm256_set1_epi8(b as i8) }
    }

    #[inline(always)]
    pub fn differ(a: __m256i, b: __m256i) -> bool {
        // SAFETY: the build enables AVX2 (this module's `cfg`).
        unsafe { _mm256_movemask_epi8(_mm256_cmpeq_epi8(a, b)) != -1 }
    }
}

#[cfg(all(target_arch = "x86_64", not(target_feature = "avx2")))]
mod vector {
    use core::arch::x86_64::*;

    pub const W: usize = 16;

    #[inline(always)]
    pub unsafe fn load(p: *const u8) -> __m128i {
        // SAFETY: the caller's contract, `W` readable bytes at `p`.
        unsafe { _mm_loadu_si128(p.cast()) }
    }

    #[inline(always)]
    pub unsafe fn store(p: *mut u8, v: __m128i) {
        // SAFETY: the caller's contract, `W` writable bytes at `p`.
        unsafe { _mm_storeu_si128(p.cast(), v) }
    }

    #[inline(always)]
    pub fn splat(b: u8) -> __m128i {
        // SAFETY: SSE2 is in the x86-64 baseline.
        unsafe { _mm_set1_epi8(b as i8) }
    }

    #[inline(always)]
    pub fn differ(a: __m128i, b: __m128i) -> bool {
        // SAFETY: SSE2 is in the x86-64 baseline.
        unsafe { _mm_movemask_epi8(_mm_cmpeq_epi8(a, b)) != 0xffff }
    }
}

#[cfg(target_arch = "aarch64")]
mod vector {
    use core::arch::aarch64::*;

    pub const W: usize = 16;

    #[inline(always)]
    pub unsafe fn load(p: *const u8) -> uint8x16_t {
        // SAFETY: the caller's contract, `W` readable bytes at `p`.
        unsafe { vld1q_u8(p) }
    }

    #[inline(always)]
    pub unsafe fn store(p: *mut u8, v: uint8x16_t) {
        // SAFETY: the caller's contract, `W` writable bytes at `p`.
        unsafe { vst1q_u8(p, v) }
    }

    #[inline(always)]
    pub fn splat(b: u8) -> uint8x16_t {
        // SAFETY: NEON is in the AArch64 baseline.
        unsafe { vdupq_n_u8(b) }
    }

    #[inline(always)]
    pub fn differ(a: uint8x16_t, b: uint8x16_t) -> bool {
        // SAFETY: NEON is in the AArch64 baseline.
        unsafe { vmaxvq_u8(veorq_u8(a, b)) != 0 }
    }
}

#[inline(always)]
unsafe fn word(p: *const u8) -> u64 {
    // SAFETY: the caller's contract, 8 readable bytes at `p`.
    unsafe { p.cast::<u64>().read_unaligned() }
}

#[inline(always)]
unsafe fn set_word(p: *mut u8, w: u64) {
    // SAFETY: the caller's contract, 8 writable bytes at `p`.
    unsafe { p.cast::<u64>().write_unaligned(w) }
}

/// Copies `n` bytes from `s` to `d`, lowest address first.
///
/// # Safety
/// `d` and `s` hold `n` bytes each, apart or with `d` below `s`.
#[inline(always)]
unsafe fn up(d: *mut u8, s: *const u8, n: usize) {
    let mut i = 0;
    // SAFETY: each access lies in `[0, n)` of its area. A step reads its bytes before it writes them, and a later step
    // reads above what this one writes, since `d` is not above `s`.
    unsafe {
        while n - i >= W {
            store(d.add(i), load(s.add(i)));
            i += W;
        }
        while n - i >= 8 {
            set_word(d.add(i), word(s.add(i)));
            i += 8;
        }
        while i < n {
            *d.add(i) = *s.add(i);
            i += 1;
        }
    }
}

/// Copies `n` bytes from `src` to `dest` and returns `dest`.
///
/// # Safety
/// `dest` and `src` hold `n` bytes each, apart.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcpy(dest: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    // SAFETY: the caller's contract.
    unsafe { up(dest.cast(), src.cast(), n) };
    dest
}

/// Copies `n` bytes from `src` to `dest`, which may overlap, and returns `dest`.
///
/// # Safety
/// `dest` and `src` hold `n` bytes each.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memmove(dest: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let (d, s) = (dest.cast::<u8>(), src.cast::<u8>());
    if d as usize <= s as usize {
        // SAFETY: the caller's contract, with `d` not above `s`.
        unsafe { up(d, s, n) };
        return dest;
    }
    let mut i = n;
    // SAFETY: each access lies in `[0, n)` of its area. A step reads its bytes before it writes them, and a later step
    // reads below what this one writes, since `d` is above `s`.
    unsafe {
        while i >= W {
            i -= W;
            store(d.add(i), load(s.add(i)));
        }
        while i >= 8 {
            i -= 8;
            set_word(d.add(i), word(s.add(i)));
        }
        while i != 0 {
            i -= 1;
            *d.add(i) = *s.add(i);
        }
    }
    dest
}

/// Writes the byte `c as u8` to the `n` bytes at `dest` and returns `dest`.
///
/// # Safety
/// `dest` holds `n` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memset(dest: *mut c_void, c: i32, n: usize) -> *mut c_void {
    let (d, b) = (dest.cast::<u8>(), c as u8);
    let (v, w) = (splat(b), u64::from(b) * 0x0101_0101_0101_0101);
    let mut i = 0;
    // SAFETY: the caller's contract, each write in `[0, n)`.
    unsafe {
        while n - i >= W {
            store(d.add(i), v);
            i += W;
        }
        while n - i >= 8 {
            set_word(d.add(i), w);
            i += 8;
        }
        while i < n {
            *d.add(i) = b;
            i += 1;
        }
    }
    dest
}

/// Returns 0 if the `n` bytes at `a` and at `b` are equal, else 1.
///
/// # Safety
/// `a` and `b` hold `n` bytes each.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    let (a, b) = (a.cast::<u8>(), b.cast::<u8>());
    let mut i = 0;
    // SAFETY: the caller's contract, each read in `[0, n)`.
    unsafe {
        while n - i >= W {
            if differ(load(a.add(i)), load(b.add(i))) {
                return 1;
            }
            i += W;
        }
        while n - i >= 8 {
            if word(a.add(i)) != word(b.add(i)) {
                return 1;
            }
            i += 8;
        }
        while i < n {
            if *a.add(i) != *b.add(i) {
                return 1;
            }
            i += 1;
        }
    }
    0
}
