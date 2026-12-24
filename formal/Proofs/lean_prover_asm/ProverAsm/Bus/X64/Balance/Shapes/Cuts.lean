module

public import ProverAsm.Bus.X64.Balance.Kit

/-!
# `prove_balance`'s shapes: the cuts

Part B of `prove_balance` runs from the shapes' first loop (1584) to `prove_products_with`'s call (3466). This module
holds what its cuts share and the cuts of the shapes (directives 1584 to 1797): `build_leaves`' `(rows, width)` pair
of each `LeafBlock` (88 bytes) with at least four rows, collected into a `Vec<(usize, usize)>` at `272(%rsp)`, sorted
(`insertion_sort_shift_left` below 21 pairs, else `ipnsort`) and deduplicated in place.

Each cut names its live registers and the frame's live slots (`frameW`, by a liveness scan of the code): a register
the ghost `31` on, a slot `o(%rsp)` the ghost `1000 + o / 8`. Every cut also keeps the layouts' and the sides' words
(`keepW`), which part C reads from its sides loop (4805) on. A block the code reads or writes through a pointer is a
region from 7 on, born at the cut (the function allocated it): its base a register's (`.ptr 7 0`) or, for an indexed
address, an alias. The walks' cuts are `cutsB`: `Balance.cuts` and `extraB`, the calls' directives and the loops'
bodies.

The dedup's copy (1739) reads the kept pair before the slot it writes: region 8 is both, 32 bytes from the kept pair.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A frame word: the slot `o(%rsp)`, offset `o + 8` of region 0, its value the ghost `1000 + o / 8`. -/
def fw (o : Nat) : Write := ⟨0, o + 8, 8, .var (1000 + o / 8)⟩

/-- The frame words of the slots `os`. -/
def frameW (os : List Nat) : List Write := os.map fw

/-- The words part C's sides loop reads (`Decompose.Head`'s `layW` and `sideW`), which every cut of part B keeps:
layout `l`'s four at `1296 + 32 l`, side `l`'s eight at `1680 + 64 l`, its third the frame address of layout `l`'s
buffer word. -/
def keepW : List Write :=
  ((List.range 12).map fun j => fw (1296 + 8 * j)) ++
  (List.range 3).flatMap fun l => (List.range 8).map fun j =>
    if j = 2 then ⟨0, 1696 + 64 * l + 8, 8, .ptr 0 (1304 + 32 * l)⟩ else fw (1680 + 64 * l + 8 * j)

/-- The frame's slots that an aligned vector move reads or writes (`o(%rsp)` at `o + 8`): RSP after the prologue
is 16-aligned. -/
def alignF : List (Sym × Nat) := [24, 40, 168, 280, 856, 1400].map fun o => alignFactAt 0 o 16

/-- The cuts part B adds to `Balance.cuts`: each call's directive (its walk's leaf the call) and the loops' bodies,
where a block the code reads through a pointer is a region. -/
def extraB : List Nat := [1587, 1595, 1598, 1608, 1620, 1625, 1659, 1707, 1720, 1732, 1739, 1776, 1803, 1817, 1827, 1835, 1838, 1853,
  1867, 1871, 1886, 1891, 1896, 1904, 1923, 1924, 1930, 1931, 1936, 1969, 1974, 1993, 1995, 2007, 2016, 2023,
  2034, 2057, 2069, 2075, 2102, 2118, 2128, 2151, 2153, 2168, 2169, 2185, 2204, 2211, 2217, 2223, 2227, 2242,
  2249, 2254, 2280, 2339, 2340, 2344, 2372, 2384, 2385, 2423, 2424, 2458, 2459, 2466, 2476, 2478, 2488, 2493,
  2510, 2513, 2514, 2517, 2527, 2542, 2547, 2557, 2564, 2569, 2585, 2586, 2608, 2611, 2615, 2618, 2629, 2632,
  2636, 2662, 2663, 2679, 2701, 2727, 2728, 2735, 2782, 2833, 2890, 2911, 2923, 2924, 2932, 2979, 3031, 3122,
  3130, 3183, 3186, 3207, 3208, 3225, 3228, 3231, 3253, 3254, 3265, 3278, 3323, 3325, 3328, 3334, 3341, 3343,
  3347, 3357, 3358, 3368, 3370, 3374, 3392, 3402, 3406, 3408, 3414, 3420, 3425, 3438, 3442, 3448, 3453, 3461,
  3466, 3507, 3511, 3520, 3529, 3530, 3965, 4107, 4108, 4174, 4175, 4179, 4180, 4184, 4215, 4216, 4220, 4242,
  4243, 4252, 4253, 4322, 4328, 4474, 4481]

/-- The cuts the walks of part B stop at. -/
def cutsB : List Nat := cuts ++ extraB

/-- The frame's live slots from 1584 on. -/
def slotsS0 : List Nat :=
  [56, 208, 240, 592, 600, 648, 656, 664, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896,
  904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1248,
  1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528]

/-- The frame's live slots from 1605 on. -/
def slotsS1 : List Nat :=
  [56, 208, 240, 272, 280, 592, 600, 648, 656, 664, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880,
  888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096,
  1104, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528]

/-- The frame's live slots from 1654 on. -/
def slotsS2 : List Nat :=
  [56, 112, 184, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800,
  872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032,
  1040, 1096, 1104, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528]

/-- The frame's live slots from 1707 on. -/
def slotsS3 : List Nat :=
  [56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880,
  888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096,
  1104, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528]

/-- The frame's live slots from 1720 on. -/
def slotsS4 : List Nat :=
  [56, 112, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872,
  880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040,
  1096, 1104, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528]

def c1584 : Cut2 where
  i := 1584
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r12, .var 32), (.r13, .var 33)]
  words := baseW ++ frameW slotsS0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1587 : Cut2 where
  i := 1587
  rs := rsF ++ [(100, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r12, .ptr 7 0), (.r13, .var 32)]
  words := baseW ++ frameW slotsS0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c1595 : Cut2 where
  i := 1595
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35)]
  words := baseW ++ frameW slotsS0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1596
  bounds := alignF

def c1596 : Cut2 where
  i := 1596
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35)]
  words := baseW ++ frameW slotsS0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1598 : Cut2 where
  i := 1598
  rs := rsF ++ [(101, 64)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rbx, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW slotsS0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 64)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF

def c1605 : Cut2 where
  i := 1605
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35)]
  words := baseW ++ frameW slotsS1 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1608 : Cut2 where
  i := 1608
  rs := rsF ++ [(100, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .ptr 7 0), (.r13, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW slotsS1 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c1620 : Cut2 where
  i := 1620
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .var 36), (.r8, .var 37), (.r12, .var 38), (.r13, .var 39), (.r14, .var 40), (.r15, .var 41)]
  words := baseW ++ frameW slotsS1 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1621
  bounds := alignF

def c1621 : Cut2 where
  i := 1621
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsS1 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1625 : Cut2 where
  i := 1625
  rs := rsF ++ [(102, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .var 31), (.rcx, .var 41), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsS1 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 16)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c1654 : Cut2 where
  i := 1654
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.r15, .var 31)]
  words := baseW ++ frameW slotsS2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1659 : Cut2 where
  i := 1659
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsS2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1660
  bounds := alignF

def c1660 : Cut2 where
  i := 1660
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r15, .var 33)]
  words := baseW ++ frameW slotsS2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1707 : Cut2 where
  i := 1707
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW slotsS3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1708
  bounds := alignF

def c1708 : Cut2 where
  i := 1708
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r14, .var 32)]
  words := baseW ++ frameW slotsS3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1714 : Cut2 where
  i := 1714
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW slotsS3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1720 : Cut2 where
  i := 1720
  rs := rsF ++ [(103, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 32), (.rbx, .var 31), (.r14, .var 32)]
  words := baseW ++ frameW slotsS4 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c1732 : Cut2 where
  i := 1732
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rdx, .var 1084), (.r14, .var 32)]
  words := baseW ++ frameW slotsS4 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1739 : Cut2 where
  i := 1739
  rs := rsF ++ [(104, 16), (105, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rcx, .var 41), (.rdx, .var 1084), (.r14, .var 31)]
  words := baseW ++ frameW slotsS4 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(8, 0, 32)]
  labels := labsF
  ro := roF ++ [7]
  born := [7, 8]
  bounds := alignF
  aliases := [(mkAdd64 (.var 1084) (mkBin .mul .W64 (.var 41) (.lit 1)), 8, 16), (mkAdd64 (.var 41) (.var 1084), 8, 16), (mkAdd64 (.var 1084) (.var 41), 8, 16)]

def c1776 : Cut2 where
  i := 1776
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW slotsS3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1777
  bounds := alignF

def c1777 : Cut2 where
  i := 1777
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r14, .var 32)]
  words := baseW ++ frameW slotsS3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

end

end ProverAsm.Bus.X64.Balance
