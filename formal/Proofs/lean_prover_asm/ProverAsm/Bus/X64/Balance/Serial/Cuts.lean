module

public import ProverAsm.Bus.X64.Balance.Dispatch.Cuts

/-!
# `prove_balance`'s serial pass: the cuts

The serial pass (directives 2586 to 3088), `padded_products` for each side `s` (`0`, `1`, `2`, in RBP): each
`LeafBlock` of the side `fill`s its rows into the side's buffer (`904 + 24 s(%rsp)`, 2662); then the buffer's
products by fours into the first level (`752 + 24 s`, `products_into` 2727), the level's into the second (`992 + 24 s`,
2923), each with its last one to three elements' product inline (2735 to 2890, 2932 to 3080; the empty product
`F192::ONE`, `.LCPI332_7`'s low word, at 2608 and 2884).

A cut inside the sides loop is a function of the side `s` (`c2615 s`): RBP is `s`, the frame slot `608` (or R15
before 2710) `24 s`, so that each side's walk reads fixed slots of the frame's arrays. The regions 7 to 10 are the
constants the products read (`constRs`, read-only, each at its label: an alias), from 11 a block the code reads or
writes through a pointer: the `LeafBlock` (88 bytes), the element a product writes (24), the next element read (an alias
of RAX less its offset at 2782 and 3031).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The serial pass's constants: `.LCPI332_5` (16 bytes), `.LCPI332_6` (the reduction's table, 16), `.LCPI332_7`
(4), `F192::ONE` (24), regions 7 to 10. -/
def constRs : List (Nat × Nat) := [(140, 16), (141, 16), (142, 4), (143, 24)]

/-- The constants at their labels. -/
def constAl : List (Sym × Nat × Int) :=
  [(.label ".LCPI332_5", 7, 0), (.label ".LCPI332_6", 8, 0), (.label ".LCPI332_7", 9, 0),
    (.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 10, 0)]

/-- The 16-byte constants are 16-aligned (`vmovdqa`). -/
def constB : List (Sym × Nat) := [alignFact 7 16, alignFact 8 16]

/-- The frame's live slots from 2608 on. -/
def slotsP0 : List Nat :=
  [56, 64, 96, 112, 144, 160, 168, 208, 224, 232, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744, 752,
  760, 768, 776, 784, 792, 800, 816, 824, 832, 848, 856, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952,
  960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 2727 on. -/
def slotsP1 : List Nat :=
  [8, 16, 56, 64, 96, 104, 112, 144, 160, 168, 192, 208, 224, 232, 240, 592, 600, 640, 648, 656, 664, 672, 728,
  736, 744, 752, 760, 768, 776, 784, 792, 800, 816, 824, 832, 848, 856, 872, 880, 888, 896, 904, 912, 920, 928,
  936, 944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1392,
  1400, 1408]

/-- The frame's live slots from 2911 on. -/
def slotsP2 : List Nat :=
  [16, 56, 64, 96, 104, 112, 144, 160, 168, 208, 224, 232, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736,
  744, 752, 760, 768, 776, 784, 792, 800, 816, 824, 832, 848, 856, 872, 880, 888, 896, 904, 912, 920, 928, 936,
  944, 952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1392, 1400,
  1408]

/-- The frame's live slots from 2923 on. -/
def slotsP3 : List Nat :=
  [16, 56, 64, 96, 112, 144, 160, 168, 208, 224, 232, 240, 592, 600, 640, 648, 656, 664, 672, 728, 736, 744,
  752, 760, 768, 776, 784, 792, 800, 816, 824, 832, 848, 856, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944,
  952, 960, 976, 984, 992, 1000, 1008, 1016, 1024, 1032, 1040, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

def c2608 (s : Nat) : Cut2 where
  i := 2608
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .lit s), (.r13, .var 32)]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2611 (s : Nat) : Cut2 where
  i := 2611
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rbp, .lit s), (.r13, .var 33)]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl
  vregs := [(.mm0, [.var 60, .var 61])]

def c2615 (s : Nat) : Cut2 where
  i := 2615
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 11 0), (.rcx, .var 31), (.rbp, .lit s)]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl
  vregs := [(.mm0, [.var 60, .var 61])]

def c2618 (s : Nat) : Cut2 where
  i := 2618
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 31), (.rbp, .lit s)]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2629 (s : Nat) : Cut2 where
  i := 2629
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 31), (.rbp, .lit s), (.r9, .var 32), (.r14, .var 33), (.r15, .lit (24 * s))]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2632 (s : Nat) : Cut2 where
  i := 2632
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 31), (.rbp, .lit s), (.r9, .var 32), (.r14, .var 33), (.r15, .lit (24 * s))]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2636 (s : Nat) : Cut2 where
  i := 2636
  rs := rsF ++ constRs ++ [(150, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 11 0), (.rcx, .var 31), (.rbp, .lit s), (.r9, .var 32), (.r15, .lit (24 * s))]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 88)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c2662 (s : Nat) : Cut2 where
  i := 2662
  rs := rsF ++ constRs ++ [(150, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 11 0), (.rdx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.rbp, .lit s), (.r8, .var 34), (.r9, .var 35), (.r12, .var 36), (.r14, .var 37), (.r15, .lit (24 * s))]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 88)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  ret := 2663
  bounds := alignF ++ constB
  aliases := constAl

def c2663 (s : Nat) : Cut2 where
  i := 2663
  rs := rsF ++ constRs ++ [(150, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 11 0), (.rbp, .lit s), (.r12, .var 31), (.r14, .var 32), (.r15, .lit (24 * s))]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 88)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c2679 (s : Nat) : Cut2 where
  i := 2679
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 11 0), (.rsi, .var 31), (.rbp, .lit s), (.r9, .var 32), (.r15, .lit (24 * s))]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c2701 (s : Nat) : Cut2 where
  i := 2701
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .var 33), (.rdx, .lit (3 * s)), (.rdi, .var 34), (.rbp, .lit s), (.r9, .var 35), (.r13, .var 36), (.r15, .lit (24 * s))]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2727 (s : Nat) : Cut2 where
  i := 2727
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r12, .var 36), (.r13, .var 37), (.r14, .var 38), (.r15, .var 39)]
  words := baseW ++ frameW slotsP1 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  ret := 2728
  bounds := alignF ++ constB
  aliases := constAl

def c2728 (s : Nat) : Cut2 where
  i := 2728
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .lit s), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsP1 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2735 (s : Nat) : Cut2 where
  i := 2735
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 11 0), (.rbx, .var 31), (.rbp, .lit s), (.r13, .var 32), (.r15, .var 33)]
  words := baseW ++ frameW slotsP1 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c2782 (s : Nat) : Cut2 where
  i := 2782
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 83), (.rbx, .var 31), (.rcx, .var 32), (.rbp, .lit s), (.r13, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsP1 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl ++ [(.var 83, 11, -24)]
  vregs := [(.mm0, [.var 60, .var 61])]

def c2833 (s : Nat) : Cut2 where
  i := 2833
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 83), (.rcx, .var 31), (.rbp, .lit s), (.r13, .var 32), (.r15, .var 33)]
  words := baseW ++ frameW slotsP1 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl ++ [(.var 83, 11, -48)]
  vregs := [(.mm0, [.var 60, .var 61])]

def c2890 (s : Nat) : Cut2 where
  i := 2890
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 11 0), (.rcx, .var 31), (.rbp, .lit s), (.r15, .var 32)]
  words := baseW ++ frameW slotsP1 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl
  vregs := [(.mm0, [.var 60, .var 61])]

def c2911 (s : Nat) : Cut2 where
  i := 2911
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 31), (.rdx, .lit (3 * s)), (.rdi, .var 32), (.rbp, .lit s), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsP2 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2923 (s : Nat) : Cut2 where
  i := 2923
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r12, .var 36), (.r13, .var 37), (.r14, .var 38), (.r15, .var 39)]
  words := baseW ++ frameW slotsP3 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  ret := 2924
  bounds := alignF ++ constB
  aliases := constAl

def c2924 (s : Nat) : Cut2 where
  i := 2924
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .lit s), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsP3 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c2932 (s : Nat) : Cut2 where
  i := 2932
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 11 0), (.rbx, .var 31), (.rbp, .lit s), (.r9, .var 32), (.r13, .var 33)]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c2979 (s : Nat) : Cut2 where
  i := 2979
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 83), (.rbx, .var 31), (.rcx, .var 32), (.rbp, .lit s), (.r9, .var 33), (.r13, .var 34)]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl ++ [(.var 83, 11, -24)]
  vregs := [(.mm0, [.var 60, .var 61])]

def c3031 (s : Nat) : Cut2 where
  i := 3031
  rs := rsF ++ constRs ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 83), (.rbx, .var 31), (.rcx, .var 32), (.rbp, .lit s), (.r13, .var 33)]
  words := baseW ++ frameW slotsP0 ++ keepW ++ [⟨0, 616, 8, .lit (24 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 24)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl ++ [(.var 83, 11, -48)]
  vregs := [(.mm0, [.var 60, .var 61])]

end

end ProverAsm.Bus.X64.Balance
