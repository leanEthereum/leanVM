module

public import ProverAsm.Bus.X64.Balance.Serial.Cuts

/-!
# `prove_balance`'s trees: the cuts

The trees (directives 3089 to 3466): the levels moved into the trees' array (`288(%rsp)`, three `[Vec<F192>; 3]`); for
each side `s` (RDX `s + 1`, R12 `3 s`) the side's `Leaves` (`2080(%rsp)`, 16-byte `Range`s: `malloc(64)` 3207,
`do_reserve_and_handle` 3253) of its blocks with at least four rows and no padding, sorted (insertion below 21, else
`ipnsort` 3357), its tree's twelve words at `1392 + 96 s`; the trees' array dropped (3370), the levels' buffers
and the blocks' columns freed (3375 to 3453), the trees copied and `prove_products_with` called (3466).

A cut inside the sides loop is a function of the side `s` (`c3130 s`): R12 is `3 s`, RBP (but at 3130) `s`, the
slot `104` `s + 1`, so that each side's tree goes to fixed slots. The regions are `Serial.Cuts`', from 11 a block
read or written through a pointer: the `LeafBlock`, the `malloc(64)` block, a `Range` of the `Leaves` (an alias of the
buffer plus the offset). After the loop the free loops' entries and blocks are regions from 7. On the path where a
level's `Vec` is missing (`expect_failed`, 4482) the levels' buffers are freed first (4474, 4481).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's live slots from 3122 on. -/
def slotsT0 : List Nat :=
  [8, 16, 56, 64, 160, 192, 208, 224, 232, 240, 592, 600, 608, 640, 648, 656, 664, 672, 728, 816, 824, 832, 848,
  856, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3130 on. -/
def slotsT1 : List Nat :=
  [16, 56, 64, 208, 224, 232, 240, 592, 600, 640, 648, 656, 664, 672, 728, 816, 824, 832, 848, 856, 872, 880,
  976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3207 on. -/
def slotsT2 : List Nat :=
  [8, 48, 56, 64, 96, 112, 136, 160, 184, 192, 208, 224, 232, 240, 592, 600, 608, 640, 648, 656, 664, 672, 728,
  816, 824, 832, 848, 856, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3225 on. -/
def slotsT3 : List Nat :=
  [8, 16, 48, 56, 64, 96, 112, 136, 144, 160, 184, 192, 208, 224, 232, 240, 592, 600, 608, 640, 648, 656, 664,
  672, 728, 816, 824, 832, 848, 856, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408,
  2088]

/-- The frame's live slots from 3253 on. -/
def slotsT4 : List Nat :=
  [8, 48, 56, 64, 96, 112, 136, 144, 160, 184, 192, 208, 224, 232, 240, 592, 600, 608, 640, 648, 656, 664, 672,
  728, 816, 824, 832, 848, 856, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408, 2088]

/-- The frame's live slots from 3265 on. -/
def slotsT5 : List Nat :=
  [8, 16, 48, 56, 64, 96, 112, 136, 160, 184, 192, 208, 224, 232, 240, 592, 600, 608, 640, 648, 656, 664, 672,
  728, 816, 824, 832, 848, 856, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408, 2088]

/-- The frame's live slots from 3278 on. -/
def slotsT6 : List Nat :=
  [8, 16, 48, 56, 64, 96, 112, 136, 144, 160, 184, 192, 208, 224, 232, 240, 592, 600, 608, 640, 648, 656, 664,
  672, 728, 816, 824, 832, 848, 856, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3368 on. -/
def slotsT7 : List Nat :=
  [56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 816, 824, 832, 848, 856, 872, 880, 976, 984, 992, 1096,
  1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3374 on. -/
def slotsT8 : List Nat :=
  [56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 816, 824, 832, 872, 880, 976, 984, 992, 1096, 1104,
  1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3385 on. -/
def slotsT9 : List Nat :=
  [16, 56, 64, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 816, 872, 880, 976, 984, 992, 1096, 1104, 1248,
  1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3420 on. -/
def slotsT10 : List Nat :=
  [56, 208, 240, 592, 600, 640, 648, 656, 664, 672, 728, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264,
  1392, 1400, 1408]

/-- The frame's live slots from 3425 on. -/
def slotsT11 : List Nat :=
  [56, 208, 240, 592, 600, 648, 656, 664, 728, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392,
  1400, 1408]

/-- The frame's live slots from 3434 on. -/
def slotsT12 : List Nat :=
  [56, 208, 240, 592, 600, 648, 728, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3448 on. -/
def slotsT13 : List Nat :=
  [56, 208, 240, 592, 600, 728, 872, 880, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

/-- The frame's live slots from 3453 on. -/
def slotsT14 : List Nat :=
  [56, 208, 240, 592, 600, 728, 976, 984, 992, 1096, 1104, 1248, 1256, 1264, 1392, 1400, 1408]

def c3122 (s : Nat) : Cut2 where
  i := 3122
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.rbp, .lit s), (.r8, .var 34), (.r9, .var 35), (.r10, .ptr 0 296), (.r11, .var 36), (.r12, .lit (3 * s))]
  words := baseW ++ frameW slotsT0 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3130 (s : Nat) : Cut2 where
  i := 3130
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .var 33), (.rdx, .lit (s + 1)), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .var 36), (.r8, .var 37), (.r9, .var 38), (.r10, .ptr 0 296), (.r11, .var 39), (.r12, .lit (3 * s)), (.r13, .var 40), (.r14, .var 41), (.r15, .var 42)]
  words := baseW ++ frameW slotsT1 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3183 (s : Nat) : Cut2 where
  i := 3183
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rsi, .var 33), (.rdi, .var 34), (.rbp, .lit s), (.r8, .var 35), (.r9, .var 36), (.r10, .ptr 0 296), (.r11, .var 37), (.r12, .lit (3 * s)), (.r14, .var 38)]
  words := baseW ++ frameW slotsT0 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3186 (s : Nat) : Cut2 where
  i := 3186
  rs := rsF ++ constRs ++ [(150, 88)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rsi, .var 33), (.rdi, .var 34), (.rbp, .lit s), (.r8, .var 35), (.r9, .var 36), (.r10, .ptr 0 296), (.r11, .var 37), (.r12, .lit (3 * s)), (.r14, .ptr 11 0)]
  words := baseW ++ frameW slotsT0 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 88)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c3207 (s : Nat) : Cut2 where
  i := 3207
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 32), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsT2 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  ret := 3208
  bounds := alignF ++ constB
  aliases := constAl

def c3208 (s : Nat) : Cut2 where
  i := 3208
  rs := rsF ++ constRs ++ [(150, 64)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 11 0), (.rbx, .var 31), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r13, .var 32), (.r14, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsT2 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 64)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c3225 (s : Nat) : Cut2 where
  i := 3225
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 31)]
  words := baseW ++ frameW slotsT3 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3228 (s : Nat) : Cut2 where
  i := 3228
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 31), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 32)]
  words := baseW ++ frameW slotsT3 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3231 (s : Nat) : Cut2 where
  i := 3231
  rs := rsF ++ constRs ++ [(150, 88)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 31), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .ptr 11 0)]
  words := baseW ++ frameW slotsT3 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 88)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c3253 (s : Nat) : Cut2 where
  i := 3253
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r8, .var 36), (.r12, .lit (3 * s)), (.r13, .var 37), (.r14, .var 38), (.r15, .var 39)]
  words := baseW ++ frameW slotsT4 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  ret := 3254
  bounds := alignF ++ constB
  aliases := constAl

def c3254 (s : Nat) : Cut2 where
  i := 3254
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r13, .var 32), (.r14, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsT4 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3265 (s : Nat) : Cut2 where
  i := 3265
  rs := rsF ++ constRs ++ [(150, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 81), (.rdx, .var 80), (.rsi, .var 32), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r13, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW slotsT5 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 16)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl ++ [(mkAdd64 (.var 80) (mkBin .mul .W64 (.var 81) (.lit 1)), 11, 0)]

def c3278 (s : Nat) : Cut2 where
  i := 3278
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 31)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3323 (s : Nat) : Cut2 where
  i := 3323
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 36)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3325 (s : Nat) : Cut2 where
  i := 3325
  rs := rsF ++ constRs ++ [(150, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r8, .ptr 11 0), (.r12, .lit (3 * s)), (.r14, .var 36)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 16)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c3328 (s : Nat) : Cut2 where
  i := 3328
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 34)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3334 (s : Nat) : Cut2 where
  i := 3334
  rs := rsF ++ constRs ++ [(150, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 32), (.rsi, .var 33), (.rdi, .ptr 11 0), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 34)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 32)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl

def c3341 (s : Nat) : Cut2 where
  i := 3341
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r9, .var 36), (.r12, .lit (3 * s)), (.r14, .var 37)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3343 (s : Nat) : Cut2 where
  i := 3343
  rs := rsF ++ constRs ++ [(150, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r8, .var 1002), (.r9, .var 81), (.r12, .lit (3 * s)), (.r14, .var 36)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 32)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl ++ [(mkAdd64 (.var 1002) (mkBin .mul .W64 (.var 81) (.lit 1)), 11, 16)]

def c3347 (s : Nat) : Cut2 where
  i := 3347
  rs := rsF ++ constRs ++ [(150, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rcx, .var 32), (.rdx, .var 33), (.rsi, .var 34), (.rdi, .var 35), (.rbp, .lit s), (.r9, .var 81), (.r12, .lit (3 * s)), (.r14, .var 36)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(11, 0, 16)]
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  born := [11]
  bounds := alignF ++ constB
  aliases := constAl ++ [(mkAdd64 (.var 1002) (mkBin .mul .W64 (.var 81) (.lit 1)), 11, 32)]

def c3357 (s : Nat) : Cut2 where
  i := 3357
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 31), (.rdi, .var 32), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 33)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  ret := 3358
  bounds := alignF ++ constB
  aliases := constAl

def c3358 (s : Nat) : Cut2 where
  i := 3358
  rs := rsF ++ constRs
  regs := [(.rsp, .ptr 0 8), (.rbp, .lit s), (.r12, .lit (3 * s)), (.r14, .var 31)]
  words := baseW ++ frameW slotsT6 ++ keepW ++ [⟨0, 112, 8, .lit (s + 1)⟩, ⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8, 9, 10]
  bounds := alignF ++ constB
  aliases := constAl

def c3368 : Cut2 where
  i := 3368
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 31), (.rsi, .var 32), (.rdi, .var 33)]
  words := baseW ++ frameW slotsT7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3369
  bounds := alignF

def c3369 : Cut2 where
  i := 3369
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsT7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3370 : Cut2 where
  i := 3370
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsT7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3371
  bounds := alignF

def c3371 : Cut2 where
  i := 3371
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsT7 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3374 : Cut2 where
  i := 3374
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsT8 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3375
  bounds := alignF

def c3375 : Cut2 where
  i := 3375
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsT8 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3385 : Cut2 where
  i := 3385
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r13, .var 32)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3392 : Cut2 where
  i := 3392
  rs := rsF ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 1002), (.rbp, .var 82), (.r12, .var 31), (.r13, .var 32)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 24)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 1002) (mkBin .mul .W64 (.var 82) (.lit 8)), 7, 0)]

def c3398 : Cut2 where
  i := 3398
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3402 : Cut2 where
  i := 3402
  rs := rsF ++ [(150, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 7 8), (.rbp, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 16)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF

def c3406 : Cut2 where
  i := 3406
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 32), (.rbp, .var 33), (.r12, .var 34), (.r13, .var 35), (.r14, .var 36), (.r15, .var 37)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3407
  bounds := alignF

def c3407 : Cut2 where
  i := 3407
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3408 : Cut2 where
  i := 3408
  rs := rsF ++ [(150, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 82), (.r12, .var 31), (.r13, .var 32), (.r14, .var 33)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 24)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF
  aliases := [(mkAdd64 (.var 1002) (mkBin .mul .W64 (.var 82) (.lit 8)), 7, 0)]

def c3414 : Cut2 where
  i := 3414
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31), (.r12, .var 32), (.r13, .var 33)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3415
  bounds := alignF

def c3415 : Cut2 where
  i := 3415
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.r12, .var 31), (.r13, .var 32)]
  words := baseW ++ frameW slotsT9 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3420 : Cut2 where
  i := 3420
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsT10 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3421
  bounds := alignF

def c3421 : Cut2 where
  i := 3421
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsT10 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3425 : Cut2 where
  i := 3425
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsT11 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3426
  bounds := alignF

def c3426 : Cut2 where
  i := 3426
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsT11 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3434 : Cut2 where
  i := 3434
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r14, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsT12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3438 : Cut2 where
  i := 3438
  rs := rsF ++ [(150, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r14, .var 33), (.r15, .ptr 7 8)]
  words := baseW ++ frameW slotsT12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 16)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignF

def c3442 : Cut2 where
  i := 3442
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 32), (.r12, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW slotsT12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3443
  bounds := alignF

def c3443 : Cut2 where
  i := 3443
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r12, .var 32), (.r14, .var 33), (.r15, .var 34)]
  words := baseW ++ frameW slotsT12 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3448 : Cut2 where
  i := 3448
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsT13 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3449
  bounds := alignF

def c3449 : Cut2 where
  i := 3449
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsT13 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3453 : Cut2 where
  i := 3453
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW slotsT14 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3454
  bounds := alignF

def c3454 : Cut2 where
  i := 3454
  rs := rsF
  regs := [(.rsp, .ptr 0 8)]
  words := baseW ++ frameW slotsT14 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3461 : Cut2 where
  i := 3461
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdx, .var 32), (.rsi, .var 33), (.rdi, .var 34)]
  words := baseW ++ frameW slotsT14 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3462
  bounds := alignF

def c3462 : Cut2 where
  i := 3462
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31)]
  words := baseW ++ frameW slotsT14 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c3466 : Cut2 where
  i := 3466
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 31), (.rsi, .var 32), (.rdi, .var 33)]
  words := baseW ++ frameW slotsT14 ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 3467
  bounds := alignF

def c4474 : Cut2 where
  i := 4474
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r14, .var 32)]
  words := baseW ++ frameW [] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 4475
  bounds := alignF

def c4475 : Cut2 where
  i := 4475
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r14, .var 32)]
  words := baseW ++ frameW [] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c4481 : Cut2 where
  i := 4481
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 31)]
  words := baseW ++ frameW [] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 4482
  bounds := alignF

end

end ProverAsm.Bus.X64.Balance
