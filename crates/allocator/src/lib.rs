//! The global allocator of the benchmark CLI, the proving benchmarks and the bindings.
//!
//! A proof allocates gigabytes of short-lived buffers and frees them before it returns.
//!
//! An allocator that returns freed pages to the kernel makes the next proof fault each page in again.
//!
//! With dirty pages that never decay, jemalloc keeps them instead:
//!
//! ```text
//!     proof 1: pages faulted in, then freed  ->  kept mapped in jemalloc's cache
//!     proof 2: pages served from the cache   ->  no fault
//! ```
//!
//! The cost is resident memory: the process holds its peak until it exits or calls [`release`].
//!
//! Linux gives transparent huge pages only to ranges that ask for them (`madvise` mode), so jemalloc
//! asks for its extents: a pass over a large table then walks 2 MiB pages, with fewer TLB misses and
//! one first-touch fault per huge page.

use std::ptr::null_mut;

pub use tikv_jemallocator::Jemalloc;

/// jemalloc's configuration, which it reads before its first allocation.
///
/// - Dirty pages never decay, so freed memory returns to the kernel only when [`release`] purges it.
/// - On Linux, its extents are advised as huge pages, and so is its own metadata once that grows large;
///   elsewhere jemalloc rejects `thp`.
/// - jemalloc reads a C string pointer here.
/// - A reference to a byte array is that pointer, with no length beside it.
/// - With the `library` feature, no huge pages: each arena a host thread touches would hold one, and a host calls in
///   from many threads.
#[cfg(all(target_os = "linux", not(feature = "library")))]
#[unsafe(export_name = "_rjem_malloc_conf")]
static MALLOC_CONF: &[u8; 47] = b"dirty_decay_ms:-1,thp:always,metadata_thp:auto\0";

#[cfg(any(not(target_os = "linux"), feature = "library"))]
#[unsafe(export_name = "_rjem_malloc_conf")]
static MALLOC_CONF: &[u8; 18] = b"dirty_decay_ms:-1\0";

/// Returns the freed memory that jemalloc keeps to the kernel.
pub fn release() {
    // 4096 is `MALLCTL_ARENAS_ALL`: every arena.
    let purge = c"arena.4096.purge";
    // SAFETY: `purge` is a C string, and this control takes no value.
    let status = unsafe { tikv_jemalloc_sys::mallctl(purge.as_ptr(), null_mut(), null_mut(), null_mut(), 0) };
    debug_assert_eq!(status, 0, "jemalloc has the control `arena.4096.purge`");
}
