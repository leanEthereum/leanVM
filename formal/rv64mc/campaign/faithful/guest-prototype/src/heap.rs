// The guest's allocator, one per feature. Each halts with ABORT where the heap is exhausted.

#[cfg(feature = "bump")]
mod imp {
    use super::super::{ABORT, HEAP_END, HEAP_START, halt};
    use core::alloc::{GlobalAlloc, Layout};
    pub struct Bump;
    static mut NEXT: usize = HEAP_START;
    unsafe impl GlobalAlloc for Bump {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            unsafe {
                let start = NEXT.next_multiple_of(layout.align().max(8));
                match start.checked_add(layout.size()) {
                    Some(end) if end <= HEAP_END => {
                        NEXT = end;
                        start as *mut u8
                    }
                    _ => halt(ABORT),
                }
            }
        }
        unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
    }
    #[global_allocator]
    static ALLOCATOR: Bump = Bump;
    pub fn init() {}
}

/// linked_list_allocator's `Heap`: first fit over an address-ordered list of holes, merged on free.
#[cfg(feature = "llff")]
mod imp {
    use super::super::{ABORT, HEAP_END, HEAP_START, halt};
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::NonNull;
    pub struct Heap(UnsafeCell<linked_list_allocator::Heap>);
    // One hart, no interrupts.
    unsafe impl Sync for Heap {}
    #[global_allocator]
    static ALLOCATOR: Heap = Heap(UnsafeCell::new(linked_list_allocator::Heap::empty()));
    pub fn init() {
        unsafe { (*ALLOCATOR.0.get()).init(HEAP_START as *mut u8, HEAP_END - HEAP_START) }
    }
    unsafe impl GlobalAlloc for Heap {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            match unsafe { (*self.0.get()).allocate_first_fit(layout) } {
                Ok(p) => p.as_ptr(),
                Err(()) => halt(ABORT),
            }
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { (*self.0.get()).deallocate(NonNull::new_unchecked(ptr), layout) }
        }
    }
}

/// Talc's `TalcCell` over the heap, claimed on the first allocation.
#[cfg(feature = "talc")]
mod imp {
    use super::super::{ABORT, HEAP_END, HEAP_START, halt};
    use core::alloc::{GlobalAlloc, Layout};
    use talc::{TalcCell, source::Claim};
    pub struct Heap(TalcCell<Claim>);
    unsafe impl Sync for Heap {}
    #[global_allocator]
    static ALLOCATOR: Heap = Heap(TalcCell::new(unsafe { Claim::new(HEAP_START as *mut u8, HEAP_END - HEAP_START) }));
    pub fn init() {}
    unsafe impl GlobalAlloc for Heap {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let p = unsafe { self.0.alloc(layout) };
            if p.is_null() { halt(ABORT) }
            p
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { self.0.dealloc(ptr, layout) }
        }
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new: usize) -> *mut u8 {
            let p = unsafe { self.0.realloc(ptr, layout, new) };
            if p.is_null() { halt(ABORT) }
            p
        }
    }
}

/// embedded-alloc's `TlsfHeap` (rlsf's TLSF), its critical sections empty: one hart, no interrupts.
#[cfg(feature = "tlsf")]
mod imp {
    use super::super::{ABORT, HEAP_END, HEAP_START, halt};
    use core::alloc::{GlobalAlloc, Layout};
    pub struct Heap(embedded_alloc::TlsfHeap);
    struct NoInterrupts;
    critical_section::set_impl!(NoInterrupts);
    unsafe impl critical_section::Impl for NoInterrupts {
        unsafe fn acquire() -> critical_section::RawRestoreState {}
        unsafe fn release(_: critical_section::RawRestoreState) {}
    }
    #[global_allocator]
    static ALLOCATOR: Heap = Heap(embedded_alloc::TlsfHeap::empty());
    pub fn init() {
        unsafe { ALLOCATOR.0.init(HEAP_START, HEAP_END - HEAP_START) }
    }
    unsafe impl GlobalAlloc for Heap {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let p = unsafe { self.0.alloc(layout) };
            if p.is_null() { halt(ABORT) }
            p
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { self.0.dealloc(ptr, layout) }
        }
    }
}

/// Hand-written: first fit over an address-ordered list of free blocks, merged on free; blocks are multiples of 16
/// bytes at multiples of 16, so a free remainder always holds its header (next, size) and nothing is absorbed: the
/// free list is exactly the heap minus the live blocks.
#[cfg(feature = "ff")]
mod imp {
    use super::super::{ABORT, HEAP_END, HEAP_START, halt};
    use core::alloc::{GlobalAlloc, Layout};
    pub struct FreeList;
    #[repr(C)]
    struct Node { next: usize, size: usize }
    static mut HEAD: usize = 0;
    #[global_allocator]
    static ALLOCATOR: FreeList = FreeList;
    pub fn init() {
        unsafe {
            let n = HEAP_START as *mut Node;
            (*n).next = 0;
            (*n).size = HEAP_END - HEAP_START;
            HEAD = HEAP_START;
        }
    }
    fn round(layout: Layout) -> usize {
        layout.size().max(1).next_multiple_of(16)
    }
    unsafe impl GlobalAlloc for FreeList {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            if layout.align() > 16 { halt(ABORT) }
            let size = round(layout);
            unsafe {
                let mut link = &raw mut HEAD;
                while *link != 0 {
                    let n = *link as *mut Node;
                    if (*n).size >= size {
                        if (*n).size == size {
                            *link = (*n).next;
                        } else {
                            let rest = (*link + size) as *mut Node;
                            (*rest).next = (*n).next;
                            (*rest).size = (*n).size - size;
                            *link = rest as usize;
                        }
                        return n as *mut u8;
                    }
                    link = &raw mut (*n).next;
                }
            }
            halt(ABORT)
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            let (p, mut size) = (ptr as usize, round(layout));
            unsafe {
                let mut prev: *mut Node = core::ptr::null_mut();
                let mut link = &raw mut HEAD;
                while *link != 0 && *link < p {
                    prev = *link as *mut Node;
                    link = &raw mut (*prev).next;
                }
                let mut next = *link;
                if next == p + size {
                    size += (*(next as *mut Node)).size;
                    next = (*(next as *mut Node)).next;
                }
                if !prev.is_null() && prev as usize + (*prev).size == p {
                    (*prev).size += size;
                    (*prev).next = next;
                } else {
                    let n = p as *mut Node;
                    (*n).next = next;
                    (*n).size = size;
                    *link = p;
                }
            }
        }
    }
}

pub use imp::init;
