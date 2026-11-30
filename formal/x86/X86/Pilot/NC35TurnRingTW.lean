module

public import X86.Spec.Kit
public import X86.Code.F.New_call_35
public meta import X86.Code.F.New_call_35
public meta import X86.Sym
public import X86.Pilot.NC35TurnWalks
public meta import X86.Pilot.NC35TurnWalks
public import X86.Pilot.NC35TurnRingTNF
public meta import X86.Pilot.NC35TurnRingTNF

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' turn's walks

Cut at the turn's head (471), past the `e_hi` test (484), past the tag test (490), at the merge (588) and the
turn's end (592). Region 0 is the frame from 32 below RSP (5920 bytes); the ring (1, 88 bytes), its `e_hi[h]`
(2, 16), its run (3, 3136). The transpose (490 to the `memset` at 536, `NC35TurnRingTWT`) runs with
`transpose_bits`' constants as literals. The fold's terms (`idxS`, `tpS`, `foldS`) are for its walk from 537: one
walk fully unrolled (512 bounded table indices) costs the kernel over 40 GB, so it is to run one outer turn (542) per
walk.
-/

namespace X86.Pilot.NC35TurnRingTW

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35Body X86.Pilot.NC35TurnWalks
open X86.Pilot.VecBytes X86.Pilot.NC35TurnRingTNF

@[expose] public section

def rcuts : List Nat := [471, 484, 490, 588, 592]

def mulR (r : Reg64) (c : Nat) : Sym := .bin .mul .W64 (.reg r) (.lit c)
def lit4 (a b c d : Nat) : VSym := .lanes4 (.lit a) (.lit b) (.lit c) (.lit d)

/-- `transpose_bits`' constants (`NC35TurnDefs.vc4` to `vc7`) as literals. -/
def c4S : VSym := lit4 0x0109010900080008 0x030B030B020A020A 0x0109010900080008 0x030B030B020A020A
def c5S : VSym := lit4 0x050D050D040C040C 0x070F070F060E060E 0x050D050D040C040C 0x070F070F060E060E
def c6S : VSym := lit4 0x0000000400000000 0x0000000500000001 0x0000000600000002 0x0000000700000003
def c7S : VSym := lit4 0x8040201008040201 0x8040201008040201 0x8040201008040201 0x8040201008040201

/-- The constants in YMM4 to YMM7. -/
def vkS (S : SState) : SState :=
  (((S.setVReg .mm4 (some c4S)).setVReg .mm5 (some c5S)).setVReg .mm6 (some c6S)).setVReg .mm7 (some c7S)

/-- From 471: the ring at `R9 + 88 RBX` (1), its `e_hi[h]` at `e_hi + 16 R12` (2). -/
def S471 : SState :=
  (((init [5920, 88, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .r9) (mulR .rbx 88)) 1
    0).withAlias (.bin .add .W64 (.load 1 32 8) (.bin .shl .W64 (.reg .r12) (.lit 4))) 2 0

/-- From 588. -/
def S588 : SState := (init [5920] [(.rsp, .ptr 0 32)]).withAlign 0 5

/-- From 484: the run at `RDI + 3136 RBX` (1). -/
def S484 : SState :=
  ((init [5920, 3136] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .rdi) (mulR .rbx 3136)) 1 0

/-- From 490: the transpose. -/
def S490 : SState :=
  vkS ((init [5920] [(.rsp, .ptr 0 32), (.r11, .ptr 0 224), (.r15, .ptr 0 576)]).withAlign 0 5)

/-- The table index the fold reads at frame byte `o` (region 0). -/
def idxS (o : Nat) : Sym := .bin .shl .W32 (.un (.zext .W8) .W32 (.load 0 o 1)) (.lit 4)
/-- The table pointer after `j` tables. -/
def tpS : Nat → Sym
  | 0 => .load 1 8 8
  | j + 1 => .bin .add .W64 (.lit 4096) (tpS j)

sym_walk w471 := run code jumps rcuts 471 S471
sym_walk w588 := run code jumps rcuts 588 S588

/-- Past the bound check: `e_hi[h]`'s limbs in RAX and RCX, R14 the ring, nothing written. -/
theorem w471_ok : (w471.S1.reg .rax == some (.load 2 0 8) && w471.S1.reg .rcx == some (.load 2 8 8) &&
    w471.S1.reg .r14 == some (.bin .add .W64 (.reg .r9) (mulR .rbx 88)) && w471.S1.reg .rsp == some (.ptr 0 32) &&
    kps w471.S1 [.rbx, .rbp, .r8, .r9, .r11, .r12, .r15, .rdi, .rsi] && vkp w471.S1 && writesWithin w471.S1 [] &&
    w471.S1.regions == [5920, 88, 16]) = true := by
  decide +kernel

/-- RBX one more, nothing written. -/
theorem w588_ok : (w588.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w588.S0.reg .rsp == some (.ptr 0 32) && kps w588.S0 [.rbp, .r8, .r9, .r11, .r12, .r15, .rdi, .rsi] &&
    vkp w588.S0 && writesWithin w588.S0 []) = true := by
  decide +kernel

/-! ## The transpose -/

/-- Column `j`'s 64 bytes at frame `4768 + 64 j` (region offset `+ 32`): bit `k` of byte `n` is bit `n` of word
`8 j + k` of `words` (frame 1184). -/
def colOk (S : SState) (j : Nat) : Bool :=
  (List.range 64).all fun n => (List.range 8).all fun k =>
    symBitT 40 (loadSym S.mem 0 (4800 + 64 * j + n) 1) k ==
      some ⟨false, [.bit 0 (1216 + 64 * j + 8 * k + n / 8) (n % 8)]⟩

/-! ## The fold -/

/-- Word `2 i + c` of the fold: the `XOR` over the tables `j < n` of the entry at column `j`'s byte `i`. -/
def foldS (i c : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (foldS i c j) (.loadx 2 (4096 * j + 8 * c) (idxS (4800 + 64 * j + i)) 8)

end

end X86.Pilot.NC35TurnRingTW
