module

public import ProverAsm.Bus.X64.Balance.Shapes.Cuts

/-!
# `prove_balance`'s groups: the cuts

`build_leaves`' groups (directives 1798 to 2280): the shapes copied into the groups' `Vec`, per group its blocks
(`LeafBlock`, 88 bytes) and their pieces (48 bytes) collected and sorted (`sort_by_key`), the pieces merged by
`delta` (a `swap_remove` at 2128 to 2155), and the tasks' first `FlatMap::next` (2280). Also the `malloc(88)` (3965)
that the groups call when the blocks' `Vec` is empty, and its `panic_bounds_check` (3968). The cuts' conventions are
`Shapes.Cuts`'.

The `swap_remove` reads the last piece (region 8 at 2151) before it overwrites the removed one (region 7 at 2153),
which may be the same piece: the cut between them (2153) holds the piece's two vector registers.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's live slots from 1798 on. -/
def slotsG0 : List Nat :=
  [48, 56, 112, 144, 184, 208, 240, 272, 280, 288, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760,
  768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000,
  1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496,
  1504, 1512, 1520, 1528]

/-- The frame's live slots from 1803 on. -/
def slotsG1 : List Nat :=
  [48, 56, 112, 184, 208, 240, 272, 280, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776,
  784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016,
  1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512,
  1520, 1528]

/-- The frame's live slots from 1817 on. -/
def slotsG2 : List Nat :=
  [48, 56, 112, 144, 184, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784,
  792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024,
  1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520,
  1528]

/-- The frame's live slots from 1846 on. -/
def slotsG3 : List Nat :=
  [48, 56, 112, 144, 184, 208, 240, 272, 280, 592, 600, 608, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760,
  768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000,
  1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496,
  1504, 1512, 1520, 1528]

/-- The frame's live slots from 1871 on. -/
def slotsG4 : List Nat :=
  [48, 56, 112, 144, 184, 208, 240, 272, 280, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768,
  776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008,
  1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504,
  1512, 1520, 1528]

/-- The frame's live slots from 1884 on. -/
def slotsG5 : List Nat :=
  [48, 56, 96, 112, 144, 160, 184, 208, 240, 592, 600, 608, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760,
  768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000,
  1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496,
  1504, 1512, 1520, 1528]

/-- The frame's live slots from 1896 on. -/
def slotsG6 : List Nat :=
  [48, 56, 112, 144, 160, 184, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776,
  784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016,
  1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512,
  1520, 1528]

/-- The frame's live slots from 1923 on. -/
def slotsG7 : List Nat :=
  [16, 48, 56, 64, 72, 80, 88, 96, 112, 144, 160, 184, 208, 240, 272, 280, 288, 592, 600, 608, 640, 648, 656,
  664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944,
  952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448,
  1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528]

/-- The frame's live slots from 1936 on. -/
def slotsG8 : List Nat :=
  [48, 56, 96, 112, 144, 160, 184, 208, 240, 272, 280, 288, 592, 600, 608, 640, 648, 656, 664, 672, 728, 736,
  744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984,
  992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472,
  1480, 1496, 1504, 1512, 1520, 1528]

/-- The frame's live slots from 1958 on. -/
def slotsG9 : List Nat :=
  [48, 56, 96, 112, 144, 160, 184, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768,
  776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008,
  1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480, 1496, 1504,
  1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 1971 on. -/
def slotsG10 : List Nat :=
  [16, 24, 48, 56, 64, 72, 80, 88, 96, 104, 112, 144, 160, 184, 208, 240, 592, 600, 608, 640, 648, 656, 664,
  672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952,
  960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456,
  1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088]

/-- The frame's live slots from 1985 on. -/
def slotsG11 : List Nat :=
  [48, 56, 96, 104, 112, 144, 160, 184, 208, 240, 592, 600, 608, 640, 648, 656, 664, 672, 728, 736, 744, 752,
  760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992,
  1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480,
  1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2007 on. -/
def slotsG12 : List Nat :=
  [48, 56, 96, 104, 112, 144, 160, 184, 208, 232, 240, 592, 600, 608, 640, 648, 656, 664, 672, 728, 736, 744,
  752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992,
  1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464, 1472, 1480,
  1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2016 on. -/
def slotsG13 : List Nat :=
  [48, 56, 96, 104, 112, 144, 160, 184, 208, 232, 240, 272, 280, 592, 600, 608, 640, 648, 656, 664, 672, 728,
  736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976,
  984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456, 1464,
  1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2034 on. -/
def slotsG14 : List Nat :=
  [8, 48, 56, 96, 104, 112, 144, 160, 184, 192, 208, 232, 240, 272, 280, 288, 592, 600, 608, 640, 648, 656, 664,
  672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952,
  960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456,
  1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2057 on. -/
def slotsG15 : List Nat :=
  [8, 16, 48, 56, 64, 96, 104, 112, 144, 160, 184, 192, 208, 232, 240, 272, 280, 288, 592, 600, 608, 640, 648,
  656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936,
  944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264,
  1448, 1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2064 on. -/
def slotsG16 : List Nat :=
  [8, 16, 48, 56, 64, 96, 104, 112, 144, 160, 184, 192, 208, 232, 240, 272, 280, 592, 600, 608, 640, 648, 656,
  664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944,
  952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448,
  1456, 1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2085 on. -/
def slotsG17 : List Nat :=
  [8, 48, 56, 96, 104, 112, 144, 160, 184, 192, 208, 232, 240, 272, 280, 592, 600, 608, 640, 648, 656, 664, 672,
  728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960,
  976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456,
  1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2204 on. -/
def slotsG18 : List Nat :=
  [8, 16, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 144, 160, 184, 208, 240, 592, 600, 608, 640, 648, 656, 664,
  672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952,
  960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456,
  1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2217 on. -/
def slotsG19 : List Nat :=
  [16, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 144, 160, 184, 208, 240, 592, 600, 608, 640, 648, 656, 664,
  672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952,
  960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456,
  1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088, 2096]

/-- The frame's live slots from 2223 on. -/
def slotsG20 : List Nat :=
  [16, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 144, 160, 184, 208, 240, 592, 600, 608, 640, 648, 656, 664,
  672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952,
  960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1136, 1144, 1248, 1256, 1264, 1448, 1456,
  1464, 1472, 1480, 1496, 1504, 1512, 1520, 1528, 2088]

/-- The frame's live slots from 2280 on. -/
def slotsG21 : List Nat :=
  [56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752, 760, 768, 776, 784, 792, 800, 816, 824,
  832, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032,
  1040, 1096, 1104, 1136, 1248, 1256, 1264, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448, 1456, 1464, 1472,
  1480, 1496, 1504, 1512, 1520, 1528]

def c1798 : Cut2 where
  i := 1798
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1803 : Cut2 where
  i := 1803
  rs := rsF ++ [(107, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 41), (.rcx, .var 31), (.rdx, .var 32), (.rsi, .var 40)]
  words := baseW ++ frameW slotsG1 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 24)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 8)), 7, 0)]

def c1817 : Cut2 where
  i := 1817
  rs := rsF ++ [(108, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 41), (.rdx, .var 1084)]
  words := baseW ++ frameW slotsG2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 1084) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c1823 : Cut2 where
  i := 1823
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35)]
  words := baseW ++ frameW slotsG2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1827 : Cut2 where
  i := 1827
  rs := rsF ++ [(100, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r14, .var 34), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c1835 : Cut2 where
  i := 1835
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1836
  bounds := alignF

def c1836 : Cut2 where
  i := 1836
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1838 : Cut2 where
  i := 1838
  rs := rsF ++ [(109, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rbx, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG2 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 32)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF

def c1846 : Cut2 where
  i := 1846
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35)]
  words := baseW ++ frameW slotsG3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1849 : Cut2 where
  i := 1849
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35)]
  words := baseW ++ frameW slotsG3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1853 : Cut2 where
  i := 1853
  rs := rsF ++ [(100, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r14, .var 34), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c1867 : Cut2 where
  i := 1867
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.r8, .var 36), (.r12, .var 37), (.r13, .var 38), (.r14, .var 39), (.r15, .var 40)]
  words := baseW ++ frameW slotsG3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1868
  bounds := alignF

def c1868 : Cut2 where
  i := 1868
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG3 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1871 : Cut2 where
  i := 1871
  rs := rsF ++ [(110, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .var 31), (.rcx, .var 41), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG4 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 8)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 8)), 7, 0)]

def c1884 : Cut2 where
  i := 1884
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1886 : Cut2 where
  i := 1886
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1887
  bounds := alignF

def c1887 : Cut2 where
  i := 1887
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1891 : Cut2 where
  i := 1891
  rs := rsF ++ [(111, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rbx, .var 31)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c1896 : Cut2 where
  i := 1896
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31), (.r15, .var 32)]
  words := baseW ++ frameW slotsG6 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1897
  bounds := alignF

def c1897 : Cut2 where
  i := 1897
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r15, .var 32)]
  words := baseW ++ frameW slotsG6 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1904 : Cut2 where
  i := 1904
  rs := rsF ++ [(100, 88), (112, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(8, 0, 88)]
  labels := labsF
  ro := roF ++ [7]
  born := [7, 8]
  bounds := alignF

def c1923 : Cut2 where
  i := 1923
  rs := rsF ++ [(100, 88), (112, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), (.rsi, .var 31), (.rdi, .var 32), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(8, 0, 88)]
  labels := labsF
  ro := roF ++ [7]
  born := [7, 8]
  ret := 1924
  bounds := alignF

def c1924 : Cut2 where
  i := 1924
  rs := rsF ++ [(100, 88), (112, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .ptr 8 0), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(8, 0, 88)]
  labels := labsF
  ro := roF ++ [7]
  born := [7, 8]
  bounds := alignF

def c1930 : Cut2 where
  i := 1930
  rs := rsF ++ [(100, 88), (112, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), (.rdx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(8, 0, 88)]
  labels := labsF
  ro := roF ++ [7]
  born := [7, 8]
  ret := 1931
  bounds := alignF

def c1931 : Cut2 where
  i := 1931
  rs := rsF ++ [(100, 88), (112, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), (.r13, .var 31), (.r14, .var 32), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(8, 0, 88)]
  labels := labsF
  ro := roF ++ [7]
  born := [7, 8]
  bounds := alignF

def c1936 : Cut2 where
  i := 1936
  rs := rsF ++ [(100, 88), (112, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), (.rdx, .var 31), (.r13, .var 32), (.r14, .var 33), (.r15, .ptr 7 0)]
  words := baseW ++ frameW slotsG8 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(8, 0, 88)]
  labels := labsF
  ro := roF ++ [7]
  born := [7, 8]
  bounds := alignF
  vregs := [(.mm1, [.var 60, .var 61, .var 62, .var 63])]

def c1958 : Cut2 where
  i := 1958
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1969 : Cut2 where
  i := 1969
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsG0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1970
  bounds := alignF

def c1970 : Cut2 where
  i := 1970
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1971 : Cut2 where
  i := 1971
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG10 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1974 : Cut2 where
  i := 1974
  rs := rsF ++ [(113, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .var 31), (.rcx, .var 41), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG10 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 88)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c1985 : Cut2 where
  i := 1985
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG11 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1993 : Cut2 where
  i := 1993
  rs := rsF ++ [(114, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0)]
  words := baseW ++ frameW slotsG11 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c1995 : Cut2 where
  i := 1995
  rs := rsF ++ [(115, 88), (116, 88)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .ptr 7 0), (.rdx, .ptr 8 0)]
  words := baseW ++ frameW slotsG11 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8]
  born := [7, 8]
  bounds := alignF

def c2007 : Cut2 where
  i := 2007
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 31), (.rdi, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2008
  bounds := alignF

def c2008 : Cut2 where
  i := 2008
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2016 : Cut2 where
  i := 2016
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdx, .var 32), (.rsi, .var 33), (.rdi, .var 34), (.r13, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG13 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2017
  bounds := alignF

def c2017 : Cut2 where
  i := 2017
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r13, .var 32), (.r15, .var 33)]
  words := baseW ++ frameW slotsG13 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2023 : Cut2 where
  i := 2023
  rs := rsF ++ [(116, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdx, .ptr 7 0), (.r13, .var 32)]
  words := baseW ++ frameW slotsG13 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c2034 : Cut2 where
  i := 2034
  rs := rsF ++ [(117, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r13, .var 32), (.r14, .ptr 7 0)]
  words := baseW ++ frameW slotsG14 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c2057 : Cut2 where
  i := 2057
  rs := rsF ++ [(118, 48)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 40), (.rcx, .var 32), (.rdx, .var 41), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r14, .var 36), (.r15, .var 37)]
  words := baseW ++ frameW slotsG15 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c2064 : Cut2 where
  i := 2064
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG16 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2069 : Cut2 where
  i := 2069
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG16 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2070
  bounds := alignF

def c2070 : Cut2 where
  i := 2070
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG16 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2075 : Cut2 where
  i := 2075
  rs := rsF ++ [(119, 48)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 41), (.rbx, .var 40), (.rbp, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG16 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 48)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c2085 : Cut2 where
  i := 2085
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r13, .var 32), (.r14, .var 33)]
  words := baseW ++ frameW slotsG17 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2087 : Cut2 where
  i := 2087
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r13, .var 32), (.r14, .var 33)]
  words := baseW ++ frameW slotsG14 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2097 : Cut2 where
  i := 2097
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .var 33), (.rdx, .var 34), (.rbp, .var 35), (.r12, .var 36), (.r13, .var 37), (.r14, .var 38), (.r15, .var 39)]
  words := baseW ++ frameW slotsG15 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2102 : Cut2 where
  i := 2102
  rs := rsF ++ [(118, 48)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 40), (.rcx, .var 32), (.rdx, .var 41), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r14, .var 36), (.r15, .var 37)]
  words := baseW ++ frameW slotsG15 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c2113 : Cut2 where
  i := 2113
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .var 33), (.rdx, .var 34), (.rbp, .var 35), (.r12, .var 36), (.r13, .var 37), (.r14, .var 38), (.r15, .var 39)]
  words := baseW ++ frameW slotsG15 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2118 : Cut2 where
  i := 2118
  rs := rsF ++ [(118, 48)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 40), (.rcx, .var 32), (.rdx, .var 41), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r14, .var 36), (.r15, .var 37)]
  words := baseW ++ frameW slotsG15 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c2128 : Cut2 where
  i := 2128
  rs := rsF ++ [(119, 48)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 41), (.rbx, .var 40), (.r13, .var 31), (.r14, .var 32)]
  words := baseW ++ frameW slotsG15 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 48)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c2151 : Cut2 where
  i := 2151
  rs := rsF ++ [(124, 48)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 43), (.rbx, .var 40), (.rcx, .var 42), (.r13, .var 31), (.r14, .var 32)]
  words := baseW ++ frameW slotsG17 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 42) (.lit 1)), 7, 0)]

def c2153 : Cut2 where
  i := 2153
  rs := rsF ++ [(125, 48)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rbx, .var 31), (.r13, .var 32), (.r14, .var 33)]
  words := baseW ++ frameW slotsG17 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 48)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  vregs := [(.mm0, [.var 50, .var 51, .var 52, .var 53]), (.mm1, [.var 54, .var 55, .var 56, .var 57])]

def c2168 : Cut2 where
  i := 2168
  rs := rsF ++ [(120, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rbx, .var 31), (.rdx, .var 32), (.r12, .var 33), (.r13, .var 34)]
  words := baseW ++ frameW slotsG12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c2169 : Cut2 where
  i := 2169
  rs := rsF ++ [(121, 88), (122, 88), (1029, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdx, .ptr 8 0), (.rbp, .ptr 7 0), (.r12, .var 32), (.r13, .var 33)]
  words := baseW ++ frameW slotsG12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9]
  born := [7, 8, 9]
  bounds := alignF
  aliases := [(.var 1029, 9, 0)]

def c2185 : Cut2 where
  i := 2185
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG10 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2186
  bounds := alignF

def c2186 : Cut2 where
  i := 2186
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsG10 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2204 : Cut2 where
  i := 2204
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.rbp, .var 34), (.r12, .var 35), (.r13, .var 36), (.r15, .var 37)]
  words := baseW ++ frameW slotsG18 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2205
  bounds := alignF

def c2205 : Cut2 where
  i := 2205
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG18 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2211 : Cut2 where
  i := 2211
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdx, .var 32), (.rsi, .var 33), (.rdi, .var 34), (.rbp, .var 35), (.r14, .var 36), (.r15, .var 37)]
  words := baseW ++ frameW slotsG18 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2212
  bounds := alignF

def c2212 : Cut2 where
  i := 2212
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r14, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsG18 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2217 : Cut2 where
  i := 2217
  rs := rsF ++ [(121, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .ptr 7 0), (.r13, .var 32), (.r14, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsG19 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  bounds := alignF

def c2223 : Cut2 where
  i := 2223
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 32), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r14, .var 36), (.r15, .var 37)]
  words := baseW ++ frameW slotsG20 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2224
  bounds := alignF

def c2224 : Cut2 where
  i := 2224
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG20 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2227 : Cut2 where
  i := 2227
  rs := rsF ++ [(113, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .var 31), (.rcx, .var 41), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsG20 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 88)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)]

def c2242 : Cut2 where
  i := 2242
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsG11 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2243
  bounds := alignF

def c2243 : Cut2 where
  i := 2243
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG11 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2249 : Cut2 where
  i := 2249
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 31), (.rdi, .var 32)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2250
  bounds := alignF

def c2250 : Cut2 where
  i := 2250
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2254 : Cut2 where
  i := 2254
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 31), (.rdi, .var 32)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2255
  bounds := alignF

def c2255 : Cut2 where
  i := 2255
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsG5 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c2280 : Cut2 where
  i := 2280
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 31), (.rdx, .var 32), (.rsi, .var 33), (.rdi, .var 34)]
  words := baseW ++ frameW slotsG21 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2281
  bounds := alignF

def c3965 : Cut2 where
  i := 3965
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW [] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3966
  bounds := alignF

def c3966 : Cut2 where
  i := 3966
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31)]
  words := baseW ++ frameW [] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

end

end ProverAsm.Bus.X64.Balance
