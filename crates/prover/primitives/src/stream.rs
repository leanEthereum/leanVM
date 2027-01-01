//! Streaming stores for x86 buffers written once and read in a later pass. Other targets use ordinary copies.

use std::marker::PhantomData;
use std::mem::MaybeUninit;

use crate::Plain;

/// A region of streaming stores.
///
/// Streaming stores are weakly ordered, so nothing else may observe them until
/// an `sfence`. Dropping the region emits it, once for the whole region rather
/// than once per copy, which is what makes the small copies of a fold kernel
/// worth streaming at all. The type is neither `Send` nor `Sync`: a region
/// belongs to the thread that opened it, so a parallel kernel opens one per
/// task and its fence lands before the task returns.
///
/// Until the fence, a streaming store races every other access to the memory it writes, the writing thread's
/// included (`core::arch::x86_64::_mm_sfence`). The fence is in `Drop`, which safe code may skip by leaking the
/// region, so opening one is `unsafe`.
pub struct Stream(PhantomData<*const ()>);

impl Stream {
    /// Open a region.
    ///
    /// # Safety
    ///
    /// The region is dropped, not leaked or forgotten, before anything else accesses the memory it copies to.
    ///
    /// ```compile_fail,E0133
    /// // Safe code cannot open a region, so it cannot forget one.
    /// let region = primitives::stream::Stream::new();
    /// ```
    pub unsafe fn new() -> Self {
        Self(PhantomData)
    }

    /// Copy `src` over `dst`, which need not be written yet, without fetching `dst` first. Whole cache lines
    /// stream; a ragged head or tail is stored normally.
    #[inline]
    pub fn copy<T: Plain>(&self, dst: &mut [MaybeUninit<T>], src: &[T]) {
        assert_eq!(dst.len(), src.len(), "a streaming copy is elementwise");
        // SAFETY: distinct slices are valid for `size_of_val(src)` bytes each
        // and cannot overlap.
        unsafe { copy_raw(dst.as_mut_ptr().cast(), src.as_ptr().cast(), size_of_val(src)) }
    }

    /// [`copy`](Self::copy) through a raw pointer.
    ///
    /// # Safety
    /// `dst` must be valid for `src.len()` elements and disjoint from `src`.
    #[inline]
    pub unsafe fn copy_uninit<T: Plain>(&self, dst: *mut T, src: &[T]) {
        // SAFETY: forwarded to the caller's obligation.
        unsafe { copy_raw(dst.cast(), src.as_ptr().cast(), size_of_val(src)) }
    }

    /// Copy one value to `dst`, which must not be fetched first: streamed when it is whole, aligned cache
    /// lines, a compile-time fact that leaves no head or tail to store normally, and stored normally otherwise.
    ///
    /// # Safety
    /// `dst` must be valid, aligned for `T` and disjoint from `src`.
    #[inline(always)]
    pub unsafe fn copy_lines<T: Plain>(&self, dst: *mut T, src: &T) {
        // The non-temporal stores need whole, line-aligned lines; a value shaped otherwise,
        // and every target without them, takes the ordinary store.
        #[cfg(target_arch = "x86_64")]
        if const { align_of::<T>() >= 64 && size_of::<T>().is_multiple_of(64) } {
            // SAFETY: both pointers cover `size_of::<T>()` bytes, `dst` is line-aligned, and they do not overlap.
            unsafe { stream_lines(dst.cast(), core::ptr::from_ref(src).cast(), size_of::<T>()) };
            return;
        }
        // SAFETY: `dst` is valid and aligned for `T`, and disjoint from `src`.
        unsafe { dst.write(*src) };
    }
}

/// # Safety
/// `dst` and `src` must be valid for `bytes` and must not overlap.
#[inline]
unsafe fn copy_raw(dst: *mut u8, src: *const u8, bytes: usize) {
    #[cfg(target_arch = "x86_64")]
    {
        const LINE: usize = 64;
        let head = dst.align_offset(LINE).min(bytes);
        let body = (bytes - head) & !(LINE - 1);
        // SAFETY: the three runs partition `bytes`, which both pointers cover,
        // and `dst + head` is line-aligned by construction.
        unsafe {
            std::ptr::copy_nonoverlapping(src, dst, head);
            stream_lines(dst.add(head), src.add(head), body);
            std::ptr::copy_nonoverlapping(src.add(head + body), dst.add(head + body), bytes - head - body);
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    // SAFETY: forwarded to the caller's obligation.
    unsafe {
        std::ptr::copy_nonoverlapping(src, dst, bytes)
    };
}

impl Drop for Stream {
    #[inline]
    fn drop(&mut self) {
        #[cfg(target_arch = "x86_64")]
        // SAFETY: `sfence` is unconditionally available on x86-64.
        unsafe {
            core::arch::x86_64::_mm_sfence()
        };
    }
}

/// Stream `bytes` (a multiple of 64) from `src` to the line-aligned `dst`.
///
/// # Safety
/// Both pointers must be valid for `bytes`, `dst` 64-byte aligned, and the
/// ranges must not overlap.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
unsafe fn stream_lines(dst: *mut u8, src: *const u8, bytes: usize) {
    // Sanitizers do not see the non-temporal stores, which `core::arch` emits as inline assembly: a sanitized
    // build (`fuzz/sanitize.sh`) copies plainly.
    #[cfg(leanvm_sanitize)]
    // SAFETY: forwarded to the caller's obligation.
    unsafe {
        std::ptr::copy_nonoverlapping(src, dst, bytes)
    };
    #[cfg(not(leanvm_sanitize))]
    unsafe {
        use core::arch::x86_64::*;
        let mut off = 0;
        while off < bytes {
            #[cfg(target_feature = "avx512f")]
            _mm512_stream_si512(dst.add(off).cast(), _mm512_loadu_si512(src.add(off).cast()));
            #[cfg(all(not(target_feature = "avx512f"), target_feature = "avx"))]
            {
                _mm256_stream_si256(dst.add(off).cast(), _mm256_loadu_si256(src.add(off).cast()));
                _mm256_stream_si256(dst.add(off + 32).cast(), _mm256_loadu_si256(src.add(off + 32).cast()));
            }
            #[cfg(not(any(target_feature = "avx512f", target_feature = "avx")))]
            for q in 0..4 {
                let o = off + 16 * q;
                _mm_stream_si128(dst.add(o).cast(), _mm_loadu_si128(src.add(o).cast()));
            }
            off += 64;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streamed_copy_matches_a_plain_one() {
        let src: Vec<u32> = (0..600u32).collect();
        for head in 0..20 {
            for len in [0, 1, 15, 16, 17, 64, 129, 500] {
                let mut got = vec![0u32; head + len];
                let mut want = got.clone();
                {
                    // SAFETY: the region drops at the end of this block, before `got` is read.
                    let stream = unsafe { Stream::new() };
                    // SAFETY: the copy writes only elements of `src`.
                    stream.copy(unsafe { crate::as_uninit_mut(&mut got[head..]) }, &src[..len]);
                }
                want[head..].copy_from_slice(&src[..len]);
                assert_eq!(got, want, "head {head}, len {len}");
            }
        }
    }
}
