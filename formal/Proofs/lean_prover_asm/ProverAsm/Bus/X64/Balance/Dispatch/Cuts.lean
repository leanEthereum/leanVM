module

public import ProverAsm.Bus.X64.Balance.Groups.Cuts

/-!
# `prove_balance`'s tasks and dispatch: the cuts

The tasks (directives 2281 to 2457): `FlatMap::next` collects the tasks into a `Vec` of 24-byte entries (`malloc` at
2339, then `next` and `do_reserve_and_handle` in a loop, 2372 to 2425). The dispatch (2457 to 2587), the pool's
inlined `for_each`: `IN_TASK` checked clear and set, `TOPOLOGY`'s `Once` word and the threads; with fewer than two
tasks or threads the closure inline (2585); else `POOL`, the dispatch lock (`lock_contended` 4179), the job
published, the workers woken (3501 to 3530, a futex wake through `syscall`), `drain` (2513), the join (2514 to 2578,
`lock_contended` 4215, `futex` wakes 4242, 4252), `IN_TASK` cleared (2587). The cuts' conventions are `Shapes.Cuts`'.

The dispatch's regions, from 7: the thread's `IN_TASK` byte (the block `__tls_get_addr` returns, ghost 45, plus
`IN_TASK`'s `@DTPOFF`, an alias), from 2478 the pool (640 bytes at R15), then `TOPOLOGY`'s 20 bytes, `POOL`'s 12 and
`GLOBAL_PANIC_COUNT`'s 8, read-only, each at its label (an alias, so that the entry needs no label region for them).
`IN_TASK` and the pool are born: the memory a dispatch may write (`DispatchMem`), which the function's outer memory
must hold for their writes to be dropped where the regions end. In the wake loop a worker's two entries (48 bytes,
3511) and its thread's parker (3520) are regions too.

Infeasible stops, cuts whose walks are not run: 2344 (the tasks' `Vec` of no bytes: at least four tasks) and the
paths where `GLOBAL_PANIC_COUNT` is not `0` (4184, 4220, 4322, 4328: `is_zero_slow_path`).

At the serial pass's start (2586) the four constants it reads are regions too, from 11 (`Serial.Cuts`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's live slots from 2339 on. -/
def slotsD0 : List Nat :=
  [56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 816, 824,
  832, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032,
  1040, 1096, 1104, 1248, 1256, 1264, 1288, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472,
  1480, 1496, 1504, 1512, 1520, 1528]

/-- The frame's live slots from 2372 on. -/
def slotsD1 : List Nat :=
  [56, 208, 240, 248, 256, 272, 304, 312, 352, 368, 400, 416, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744,
  752, 760, 768, 776, 784, 792, 800, 816, 824, 832, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960,
  976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1288, 1392, 1400, 1408]

/-- The frame's live slots from 2384 on. -/
def slotsD2 : List Nat :=
  [56, 208, 240, 248, 256, 264, 272, 304, 312, 352, 368, 400, 416, 592, 600, 640, 648, 656, 664, 672, 728, 736,
  744, 752, 760, 768, 776, 784, 792, 800, 816, 824, 832, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952,
  960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1288, 1392, 1400, 1408]

/-- The frame's live slots from 2458 on. -/
def slotsD3 : List Nat :=
  [56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 816, 824,
  832, 848, 856, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016,
  1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1288, 1392, 1400, 1408]

/-- The frame's live slots from 3529 on. -/
def slotsD4 : List Nat :=
  [16, 56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 816,
  824, 832, 848, 856, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008,
  1016, 1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1288, 1392, 1400, 1408]

def c2281 : Cut2 where
  i := 2281
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG21 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2339 : Cut2 where
  i := 2339
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 31), (.rdi, .var 32), (.r12, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsD0 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2340
  bounds := alignF

def c2340 : Cut2 where
  i := 2340
  rs := rsF ++ [(130, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.r12, .var 31), (.r14, .var 32), (.r15, .var 33)]
  words := baseW ++ frameW slotsD0 ++ keepW
  dirty := dirtyF ++ [(7, 0, 24)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF

def c2344 : Cut2 where
  i := 2344
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsD0 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2372 : Cut2 where
  i := 2372
  rs := rsF ++ [(131, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.rbp, .var 40), (.r12, .ptr 0 280), (.r13, .ptr 0 2096), (.r14, .var 31), (.r15, .ptr 0 2088)]
  words := baseW ++ frameW slotsD1 ++ keepW
  dirty := dirtyF ++ [(7, 0, 48)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c2384 : Cut2 where
  i := 2384
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.rbp, .var 34), (.r12, .ptr 0 280), (.r13, .ptr 0 2096), (.r14, .var 35), (.r15, .ptr 0 2088)]
  words := baseW ++ frameW slotsD2 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2385
  bounds := alignF

def c2385 : Cut2 where
  i := 2385
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .ptr 0 280), (.r13, .ptr 0 2096), (.r14, .var 33), (.r15, .ptr 0 2088)]
  words := baseW ++ frameW slotsD2 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2423 : Cut2 where
  i := 2423
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 31), (.rdx, .var 32), (.rdi, .var 33), (.rbp, .var 34), (.r8, .var 35), (.r12, .ptr 0 280), (.r13, .ptr 0 2096), (.r14, .var 36), (.r15, .ptr 0 2088)]
  words := baseW ++ frameW slotsD1 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2424
  bounds := alignF

def c2424 : Cut2 where
  i := 2424
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 31), (.r12, .ptr 0 280), (.r13, .ptr 0 2096), (.r14, .var 32), (.r15, .ptr 0 2088)]
  words := baseW ++ frameW slotsD1 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2458 : Cut2 where
  i := 2458
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 31), (.rdx, .var 32), (.rdi, .var 33), (.r12, .var 34)]
  words := baseW ++ frameW slotsD3 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2459
  bounds := alignF

def c2459 : Cut2 where
  i := 2459
  rs := rsF ++ [(132, 1), (134, 20)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 45), (.r12, .var 31)]
  words := baseW ++ frameW slotsD3 ++ keepW
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8]
  born := [7]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0)]

def c2466 : Cut2 where
  i := 2466
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10]
  born := [7]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0)]

def c2476 : Cut2 where
  i := 2476
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10]
  born := [7]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0)]

def c2478 : Cut2 where
  i := 2478
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2488 : Cut2 where
  i := 2488
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2493 : Cut2 where
  i := 2493
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2510 : Cut2 where
  i := 2510
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2513 : Cut2 where
  i := 2513
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  ret := 2514
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2514 : Cut2 where
  i := 2514
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2517 : Cut2 where
  i := 2517
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rdx, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2527 : Cut2 where
  i := 2527
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2542 : Cut2 where
  i := 2542
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 8 544), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2547 : Cut2 where
  i := 2547
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbp, .ptr 8 544), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2557 : Cut2 where
  i := 2557
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .ptr 8 544), (.r12, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2564 : Cut2 where
  i := 2564
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2569 : Cut2 where
  i := 2569
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c2585 : Cut2 where
  i := 2585
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10]
  born := [7]
  ret := 2586
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0)]

def c2586 : Cut2 where
  i := 2586
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8), (140, 16), (141, 16), (142, 4), (143, 24)]
  regs := [(.rsp, .ptr 0 8), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10, 11, 12, 13, 14]
  born := [7]
  bounds := alignF ++ [alignFact 11 16, alignFact 12 16]
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0), (.label ".LCPI332_5", 11, 0), (.label ".LCPI332_6", 12, 0), (.label ".LCPI332_7", 13, 0), (.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 14, 0)]

def c3507 : Cut2 where
  i := 3507
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c3511 : Cut2 where
  i := 3511
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8), (137, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 47), (.r12, .var 46), (.r13, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11, 12]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0), (mkAdd64 (.var 46) (mkBin .mul .W64 (.var 47) (.lit 1)), 12, 0)]

def c3520 : Cut2 where
  i := 3520
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8), (138, 44)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rsi, .ptr 12 0), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640), (12, 0, 44)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8, 12]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c3529 : Cut2 where
  i := 3529
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .var 36), (.r12, .var 37), (.r13, .var 38), (.r14, .var 39), (.r15, .var 40)]
  words := baseW ++ frameW slotsD4 ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3530
  bounds := alignF

def c3530 : Cut2 where
  i := 3530
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4107 : Cut2 where
  i := 4107
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10]
  born := [7]
  ret := 4108
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0)]

def c4108 : Cut2 where
  i := 4108
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10]
  born := [7]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0)]

def c4174 : Cut2 where
  i := 4174
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10]
  born := [7]
  ret := 4175
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0)]

def c4175 : Cut2 where
  i := 4175
  rs := rsF ++ [(132, 1), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")))]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩]
  dirty := dirtyF ++ [(7, 0, 1)]
  labels := labsF
  ro := roF ++ [8, 9, 10]
  born := [7]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 8, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 9, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 10, 0)]

def c4179 : Cut2 where
  i := 4179
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31), (.r12, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  ret := 4180
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4180 : Cut2 where
  i := 4180
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4184 : Cut2 where
  i := 4184
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW [] ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c4215 : Cut2 where
  i := 4215
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31), (.rbp, .ptr 8 544), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  ret := 4216
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4216 : Cut2 where
  i := 4216
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 8 544), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4220 : Cut2 where
  i := 4220
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW [] ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c4242 : Cut2 where
  i := 4242
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.r12, .var 36), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  ret := 4243
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4243 : Cut2 where
  i := 4243
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4252 : Cut2 where
  i := 4252
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.r12, .var 36), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  ret := 4253
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4253 : Cut2 where
  i := 4253
  rs := rsF ++ [(132, 1), (133, 640), (134, 20), (135, 12), (136, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r14, (mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"))), (.r15, .ptr 8 0)]
  words := baseW ++ frameW slotsD3 ++ keepW ++ [⟨7, 0, 1, .lit 1⟩, ⟨0, 24, 8, .ptr 8 536⟩]
  dirty := dirtyF ++ [(7, 0, 1), (8, 0, 640)]
  labels := labsF
  ro := roF ++ [9, 10, 11]
  born := [7, 8]
  bounds := alignF
  aliases := [((mkAdd64 (.var 45) (.label "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF")), 7, 0), (.label "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 9, 0), (.label "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL", 10, 0), (.label "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT", 11, 0)]

def c4322 : Cut2 where
  i := 4322
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW [] ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c4328 : Cut2 where
  i := 4328
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW [] ++ keepW
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

end

end ProverAsm.Bus.X64.Balance
