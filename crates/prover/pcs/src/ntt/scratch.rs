//! The thread-local scratch every pass transforms in.

use primitives::field::F64;
use std::cell::RefCell;

/// One cache line of words.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub(super) struct Line([F64; 8]);

// SAFETY: one field, an array of plain words.
unsafe impl primitives::Plain for Line {}

/// Lend this thread's scratch buffer, grown to the requested length.
///
/// - It is cache-line aligned, so a full-width load never splits a line.
/// - It lives as long as the thread, so no pass allocates in its hot loop.
pub(super) fn with_scratch<R>(len: usize, f: impl FnOnce(&mut [F64]) -> R) -> R {
    thread_local! {
        static SCRATCH: RefCell<Vec<Line>> = const { RefCell::new(Vec::new()) };
    }
    SCRATCH.with_borrow_mut(|lines| {
        // Grow only; a later, smaller request reuses the same lines.
        if lines.len() * 8 < len {
            lines.resize(len.div_ceil(8), Line([F64::ZERO; 8]));
        }
        f(&mut primitives::cast_slice_mut::<Line, F64>(lines)[..len])
    })
}

/// Rows a strided gather prefetches ahead on aarch64, where the hardware prefetchers of some cores do not follow
/// strides of whole pages and more.
pub(super) const PREFETCH_ROWS: usize = 8;

/// Prefetch the cache lines of the `words` words from `at` into L1, on aarch64; nothing elsewhere.
#[inline(always)]
pub(super) fn prefetch(at: *const F64, words: usize) {
    #[cfg(target_arch = "aarch64")]
    for line in (0..words).step_by(8) {
        // SAFETY: a prefetch reads nothing and cannot fault.
        unsafe {
            core::arch::asm!(
                "prfm pldl1keep, [{a}]",
                a = in(reg) at.wrapping_add(line),
                options(nostack, preserves_flags, readonly),
            );
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    let _ = (at, words);
}
