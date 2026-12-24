module

public import Kraken.X64.Parser
public meta import Kraken.X64.Parser

/-!
# The witness's C library

Small x86-64 routines in Kraken's instruction set, at the labels of the runtime's contracts
(`Bridge/ProverAsm/Statement/Runtime*`), cut into the blocks the symbolic executor runs:

- `memmove`: a byte loop, forward when the destination is below the source, backward when above;
- `bcmp`: a byte loop, `0` in EAX when the two strings are equal, `1` at the first difference;
- `syscall`, `log10` and `__cxa_thread_atexit_impl`: `ret` (the last records no destructor: the
  witness never ends a thread);
- `__tls_get_addr`: RAX is `tlsBase` plus the `tls_index`'s offset; its procedure linkage table
  entry `__tls_get_addr@PLT`, at its own address, jumps through its GOT slot;
- `Once::call`: the word `0` returns; else the word set to `0` and a tail call of the closure;
- `TOPOLOGY`'s setup: one performance worker, no efficiency worker, initialized;
- the allocator, a bump allocator over runtime-owned memory: the bump word at `bumpAddr` holds the
  next free address `h`; a block of `n` bytes is `h + 16`, its size in the 8 bytes before it, and
  the bump word moves to `h + 16 + n` rounded up to 16. `malloc`, `calloc`, `realloc` and
  `posix_memalign` share this core (`core`), entered with a mode in R8 that picks the tail run
  after it: `calloc` zeroes the block by a tail call of `memset`, `realloc` copies the old block's
  first `min n0 n` bytes by a tail call of `memcpy`, `posix_memalign` stores the block at `out`.
  `free` is `ret`: the block goes back to the runtime's ghost state, the code keeps no free list.

`memcpy` and `memset` are rustc's (`NativeRustcX64.Common.Memcpy`, `Common.Memset`), which the
signature verifier's proofs cover.
-/

namespace ProverAsm.Runtime.LibcWitness

open Kraken.X64.Parser

@[expose] public section

/-- The bump word's address. -/
abbrev bumpAddr : Nat := 0x10000000

/-- The heap's start: the first block's header. -/
abbrev heapStart : Nat := 0x10000010

/-- The heap's end. -/
abbrev heapEnd : Nat := 0x20000000

/-- The thread's block of thread-local storage. -/
abbrev tlsBase : Nat := 0x30000000

/-! ## `memmove` -/

def mm0 : List Directive := ⸨prog|
memmove:
  movq %rdi, %rax
  cmpq %rsi, %rdi
  je libcw_mm_done ⸩

def mm1 : List Directive := ⸨prog|
  cmpq %rsi, %rdi
  jb libcw_mm_fwd ⸩

def mm2 : List Directive := ⸨prog|
  movq %rdx, %rcx ⸩

def mm3 : List Directive := ⸨prog|
libcw_mm_bl:
  testq %rcx, %rcx
  je libcw_mm_done ⸩

def mm4 : List Directive := ⸨prog|
  movzbl -1(%rsi, %rcx), %r8d
  movb %r8b, -1(%rax, %rcx)
  subq $1, %rcx
  jmp libcw_mm_bl ⸩

def mm5 : List Directive := ⸨prog|
libcw_mm_fwd:
  xorl %ecx, %ecx ⸩

def mm6 : List Directive := ⸨prog|
libcw_mm_fl:
  cmpq %rdx, %rcx
  je libcw_mm_done ⸩

def mm7 : List Directive := ⸨prog|
  movzbl (%rsi, %rcx), %r8d
  movb %r8b, (%rax, %rcx)
  addq $1, %rcx
  jmp libcw_mm_fl ⸩

def mm8 : List Directive := ⸨prog|
libcw_mm_done:
  retq ⸩

/-! ## `bcmp` -/

def bc0 : List Directive := ⸨prog|
bcmp:
  xorl %eax, %eax
  cmpq %rsi, %rdi
  je libcw_bc_ret ⸩

def bc1 : List Directive := ⸨prog|
  xorl %ecx, %ecx ⸩

def bc2 : List Directive := ⸨prog|
libcw_bc_l:
  cmpq %rdx, %rcx
  je libcw_bc_eq ⸩

def bc3 : List Directive := ⸨prog|
  movzbl (%rdi, %rcx), %eax
  movzbl (%rsi, %rcx), %r8d
  addq $1, %rcx
  cmpl %r8d, %eax
  je libcw_bc_l ⸩

def bc4 : List Directive := ⸨prog|
  movl $1, %eax
  jmp libcw_bc_ret ⸩

def bc5 : List Directive := ⸨prog|
libcw_bc_eq:
  xorl %eax, %eax ⸩

def bc6 : List Directive := ⸨prog|
libcw_bc_ret:
  retq ⸩

/-! ## Stubs -/

def sysc : List Directive := ⸨prog|
syscall:
  retq ⸩

def lg : List Directive := ⸨prog|
log10:
  retq ⸩

def tls : List Directive := ⸨prog|
__tls_get_addr:
  movq 8(%rdi), %rax
  addq $0x30000000, %rax ⸩

def tlsr : List Directive := ⸨prog|
  retq ⸩

def topo : List Directive := ⸨prog|
_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockNtNtCsbEINLP2WzYj_8parallel8topology8TopologyE10initializeNCINvB2_11get_or_initNvBV_16default_topologyE0zEBX_:
  movq $_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY, %rax
  movq $1, (%rax)
  movq $0, 8(%rax)
  movl $0, 16(%rax) ⸩

def topor : List Directive := ⸨prog|
  retq ⸩

/-! ## The allocator

The core takes the size in RDI and the mode in R8 (`0` `malloc`, `1` `calloc`, `2` `realloc`,
`3` `posix_memalign`), keeps R9 and R10, and leaves the block or `0` in RAX. -/

def ma0 : List Directive := ⸨prog|
malloc:
  xorl %r8d, %r8d ⸩

/-- The bump word into RAX; fails unless `h + 32 ≤ heapEnd`. -/
def co0 : List Directive := ⸨prog|
libcw_core:
  movq $0x10000000, %rcx
  movq (%rcx), %rax
  movq $0x1fffffe0, %rdx
  subq %rax, %rdx
  jb libcw_fail ⸩

/-- Fails unless the block and 16 bytes more fit: `n ≤ heapEnd - 32 - h`. -/
def co1 : List Directive := ⸨prog|
  cmpq %rdi, %rdx
  jb libcw_fail ⸩

/-- The header, the block `h + 16`, the bump word `h + 16 + n` rounded up to 16. -/
def co2 : List Directive := ⸨prog|
  movq %rdi, 8(%rax)
  leaq 16(%rax), %rdx
  leaq 15(%rdx, %rdi), %rsi
  shrq $4, %rsi
  shlq $4, %rsi
  movq %rsi, (%rcx)
  movq %rdx, %rax ⸩

def di0 : List Directive := ⸨prog|
libcw_disp:
  cmpq $1, %r8
  je libcw_ctail ⸩

def di1 : List Directive := ⸨prog|
  cmpq $2, %r8
  je libcw_rtail ⸩

def di2 : List Directive := ⸨prog|
  cmpq $3, %r8
  je libcw_ptail ⸩

def di3 : List Directive := ⸨prog|
  retq ⸩

def fa0 : List Directive := ⸨prog|
libcw_fail:
  xorl %eax, %eax
  jmp libcw_disp ⸩

/-- `calloc(k, n)`: fails when `k * n` overflows, else the core with mode `1` and the size in R9. -/
def ca0 : List Directive := ⸨prog|
calloc:
  movq %rdi, %rax
  mulq %rsi
  jb libcw_cfail ⸩

def ca1 : List Directive := ⸨prog|
  movq %rax, %rdi
  movq %rax, %r9
  movl $1, %r8d
  jmp libcw_core ⸩

def ca2 : List Directive := ⸨prog|
libcw_ctail:
  testq %rax, %rax
  je libcw_cret ⸩

def ca3 : List Directive := ⸨prog|
  movq %rax, %rdi
  xorl %esi, %esi
  movq %r9, %rdx
  jmp memset ⸩

def ca4 : List Directive := ⸨prog|
libcw_cfail:
  xorl %eax, %eax ⸩

def ca5 : List Directive := ⸨prog|
libcw_cret:
  retq ⸩

/-- `realloc(p, n)`: the old size from the header, `min n0 n` into R10, `p` into R9, the core
with mode `2`. -/
def re0 : List Directive := ⸨prog|
realloc:
  movq -8(%rdi), %rdx
  cmpq %rsi, %rdx
  cmovaq %rsi, %rdx
  movq %rdi, %r9
  movq %rdx, %r10
  movq %rsi, %rdi
  movl $2, %r8d
  jmp libcw_core ⸩

def re1 : List Directive := ⸨prog|
libcw_rtail:
  testq %rax, %rax
  je libcw_rret ⸩

def re2 : List Directive := ⸨prog|
  movq %rax, %rdi
  movq %r9, %rsi
  movq %r10, %rdx
  jmp memcpy ⸩

def re3 : List Directive := ⸨prog|
libcw_rret:
  retq ⸩

/-- `posix_memalign(out, a, n)`: `ENOMEM` for an alignment above 16, else the core with mode `3`
and `out` in R9. -/
def pm0 : List Directive := ⸨prog|
posix_memalign:
  movl $12, %eax
  cmpq $16, %rsi
  ja libcw_pret ⸩

def pm1 : List Directive := ⸨prog|
  movq %rdi, %r9
  movq %rdx, %rdi
  movl $3, %r8d
  jmp libcw_core ⸩

def pm2 : List Directive := ⸨prog|
libcw_ptail:
  testq %rax, %rax
  je libcw_pfail ⸩

def pm3 : List Directive := ⸨prog|
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp libcw_pret ⸩

def pm4 : List Directive := ⸨prog|
libcw_pfail:
  movl $12, %eax ⸩

def pm5 : List Directive := ⸨prog|
libcw_pret:
  retq ⸩

def fr : List Directive := ⸨prog|
free:
  retq ⸩

/-! ## The thread pool -/

/-- `POOL`'s setup: aborts unless `TOPOLOGY` holds one performance worker and no efficiency
worker and the heap has room for the pool (the bump word `h` at most `heapEnd - 704`); else it
allocates as `malloc` does, from the bump word: the `Pool` (`poolBytes`) at `h + 16`, its size in
the 8 bytes before it, and its one worker's array (`workerBytes`) at `h + 672`, its size at
`h + 664`, the bump word moved to `h + 704`. The pool's fields: both locks free, no panic pending,
the array and its length `1`, the worker's `Once` word not `0` (its thread never started); then
`POOL` holds the pool, initialized. -/
def pl : List Directive := ⸨prog|
_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockRNtCsbEINLP2WzYj_8parallel4PoolE10initializeNCINvB2_11get_or_initNCNvBW_4pool0E0zEBW_:
  movq $_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY, %rdx
  movq (%rdx), %rsi
  subq $1, %rsi
  movq 8(%rdx), %rdi
  orq %rdi, %rsi
  movq $0x10000000, %rdx
  movq (%rdx), %rax
  movq $0x1ffffd40, %rdi
  subq %rax, %rdi
  shrq $63, %rdi
  orq %rdi, %rsi
  movq $_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL, %rcx
  testq %rsi, %rsi
  jne abort ⸩

def pl1 : List Directive := ⸨prog|
  movq $640, 8(%rax)
  movq $24, 664(%rax)
  movq $0, 552(%rax)
  movq $0, 560(%rax)
  movq $0, 568(%rax)
  leaq 672(%rax), %rdi
  movq %rdi, 592(%rax)
  movq $1, 600(%rax)
  movl $1, 680(%rax)
  leaq 704(%rax), %rdi
  movq %rdi, (%rdx)
  leaq 16(%rax), %rdi
  movq %rdi, (%rcx)
  movl $0, 8(%rcx) ⸩

def plr : List Directive := ⸨prog|
  retq ⸩

/-- `drain(pool)`: with the counter `c` below the task count `n`, one claim of `[c, n)` by the
running worker, a tail call of the trampoline; else nothing. -/
def dr0 : List Directive := ⸨prog|
_RNvCsbEINLP2WzYj_8parallel5drain:
  movq 128(%rdi), %rsi
  movq 528(%rdi), %rdx
  cmpq %rdx, %rsi
  jae libcw_dr_ret ⸩

def dr1 : List Directive := ⸨prog|
  movq 520(%rdi), %rax
  movq 512(%rdi), %rdi ⸩

def dr2 : List Directive := ⸨prog|
  movq 40(%rax), %rax ⸩

def dr3 : List Directive := ⸨prog|
  jmpq *%rax ⸩

def dr4 : List Directive := ⸨prog|
libcw_dr_ret:
  retq ⸩

/-! ## The loader -/

def cxa : List Directive := ⸨prog|
__cxa_thread_atexit_impl:
  retq ⸩

/-! ## `Once::call` -/

/-- `Once::call(once, data, vtable)`: the word `0` returns at once; else the word set to `0` and a
tail call of the closure's `call_mut` (the vtable's word at `32`) with RDI the data. The closure
returns to `Once::call`'s caller. (`jmpq *%rax` is `dr3`.) -/
def oc0 : List Directive := ⸨prog|
_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call:
  cmpl $0, (%rdi)
  je libcw_oc_ret ⸩

def oc1 : List Directive := ⸨prog|
  movq 32(%rdx), %rax ⸩

def oc2 : List Directive := ⸨prog|
  movl $0, (%rdi)
  movq %rsi, %rdi ⸩

def oc4 : List Directive := ⸨prog|
libcw_oc_ret:
  retq ⸩

/-- `__tls_get_addr`'s procedure linkage table entry, at a label of its own: a jump through the
function's GOT slot. -/
def tlsp : List Directive :=
  .label "__tls_get_addr@PLT" :: ⸨prog|
  jmpq *__tls_get_addr@GOTPCREL(%rip) ⸩

/-- `abort`: a stop entry (`stopEntries`), never stepped. -/
def ab : List Directive := ⸨prog|
abort:
  retq ⸩

/-! ## The program -/

/-- The blocks, in program order. -/
def blocks : List (List Directive) :=
  [mm0, mm1, mm2, mm3, mm4, mm5, mm6, mm7, mm8, bc0, bc1, bc2, bc3, bc4, bc5, bc6, sysc, lg, tls, tlsr, topo, topor, ma0, co0, co1, co2, di0, di1, di2, di3, fa0, ca0, ca1, ca2, ca3, ca4, ca5, re0, re1, re2, re3, pm0, pm1, pm2, pm3, pm4, pm5, fr, pl, pl1, plr, dr0, dr1, dr2, dr3, dr4, cxa,
    oc0, oc1, oc2, dr3, oc4, tlsp, ab]

/-- The witness's C library: every routine but `memcpy` and `memset`. -/
def libc : List Directive := blocks.flatten

/-- The index in `libc` of block `i`. -/
def off (i : Nat) : Nat := ((blocks.take i).map List.length).sum

end

end ProverAsm.Runtime.LibcWitness
