module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.New_call_e2812849
public meta import X86.Code.F.New_call_e2812849
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `Lanes::fold`'s pool task: the walks

The task of `whir_lanes::Lanes::fold` (`crates/stable_prover/pcs/src/whir_lanes.rs`, `collect_chunks` through
`parallel::map_collect`) over its chunks `s..e`. The frame (region 0, 1280 bytes from 128 below the aligned RSP, 32-byte
aligned) holds the closure's words and every staging buffer; each walk ends at a call, a loop's head or the task's end.
The coefficient loops branch on each index, so they run one turn per walk at a known index (the families `wX`, `wA1`,
...), cut before each element's read (`wB1`, ...), the last turn a walk of its own.
-/

namespace X86.Pilot.NC33Walks

open X86.Sym X86.Code.F.New_call_e2812849

@[expose] public section

def rowL : Label :=
  "_RINvNtCs7AEUeLLfiuW_10stable_pcs10whir_lanes3rowNtNtNtCsfbRHrTo4UN0_17stable_primitives5field8gf2_64x24F128EB4_"
def row8L : Label :=
  "_RINvNtCs7AEUeLLfiuW_10stable_pcs10whir_lanes3rowNtNtNtCsfbRHrTo4UN0_17stable_primitives5field6gf2_643F64EB4_"
def xatL : Label :=
  "_RINvNtCs7AEUeLLfiuW_10stable_pcs4xmul4x_atNtNtNtCsfbRHrTo4UN0_17stable_primitives5field8gf2_64x24F128EB4_"
def xat8L : Label :=
  "_RINvNtCs7AEUeLLfiuW_10stable_pcs4xmul4x_atNtNtNtCsfbRHrTo4UN0_17stable_primitives5field6gf2_643F64EB4_"
def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def mbuL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x818mul_base_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-! ## States -/

/-- At the entry: the saves and the return address, 56 bytes from RSP - 48. -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- After the prologue: the frame, the closure. -/
def SP : SState := (init [1280, 40] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]).withAlign 0 5
/-- A task's head: the frame, the output stride (at the frame's word 200), the lanes (at R8). -/
def SH : SState := (((init [1280, 8, 40] [(.rsp, .ptr 0 128)]).withAlias (.load 0 200 8) 1 0).withAlias (.reg .r8) 2
  0).withAlign 0 5
/-- Past the division. -/
def SD : SState := (divState .W64 .rcx (leafState (run code jumps [31] 23 SH) 1 SH)).getD SH
/-- An arm's start: the frame, `self` at R8. -/
def S36 : SState := ((init [1280, 40] [(.rsp, .ptr 0 128)]).withAlias (.reg .r8) 1 0).withAlign 0 5
/-- Between calls: the frame. -/
def SF : SState := (init [1280] [(.rsp, .ptr 0 128)]).withAlign 0 5
/-- The exit: the saves, RBP 40 into them. -/
def SX0 : SState := init [56] [(.rbp, .ptr 0 40)]

/-- An element's address: `RBX + 16 RSI`, `RBX + 8 RCX`; the task's output, as each arm computes it. -/
def bA : Sym := .bin .add .W64 (.reg .rbx) (.bin .shl .W64 (.reg .rsi) (.lit 4))
def bA8 : Sym := .bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rcx) (.lit 8))
def oA2 : Sym := .bin .add .W64 (.load 0 192 8) (.bin .shl .W64 (.load 0 184 8) (.lit 7))
def oA4 : Sym := .bin .add .W64 (.load 0 192 8) (.bin .shl .W64 (.reg .rdx) (.lit 7))

/-- Back from `x_at` number `j`, R14 `16 j` (`8 j` over `F64`), R15 `j`. -/
def SX (j : Nat) : SState := (init [1280] [(.rsp, .ptr 0 128), (.r14, .lit (16 * j)), (.r15, .lit j)]).withAlign 0 5
def SY (j : Nat) : SState := (init [1280] [(.rsp, .ptr 0 128), (.r14, .lit j)]).withAlign 0 5
/-- A coefficient loop's head at index `j`, and its read. -/
def SA1 (j : Nat) : SState := (init [1280] [(.rsp, .ptr 0 128), (.rax, .lit (16 * j)), (.rdi, .lit j)]).withAlign 0 5
def SB1 (j : Nat) : SState :=
  ((init [1280, 16] [(.rsp, .ptr 0 128), (.rax, .lit (16 * j)), (.rdi, .lit j)]).withAlias bA 1 0).withAlign 0 5
def SA2 (j : Nat) : SState :=
  ((init [1280, 128] [(.rsp, .ptr 0 128), (.rax, .lit (16 * j)), (.rcx, .lit j)]).withAlias oA2 1 0).withAlign 0 5
def SB2 (j : Nat) : SState :=
  (((init [1280, 16, 128] [(.rsp, .ptr 0 128), (.rax, .lit (16 * j)), (.rcx, .lit j)]).withAlias bA 1 0).withAlias oA2 2
    0).withAlign 0 5
def SA3 (j : Nat) : SState := (init [1280] [(.rsp, .ptr 0 128), (.rax, .lit j)]).withAlign 0 5
def SB3 (j : Nat) : SState := ((init [1280, 8] [(.rsp, .ptr 0 128), (.rax, .lit j)]).withAlias bA8 1 0).withAlign 0 5
def SA4 (j : Nat) : SState := ((init [1280, 128] [(.rsp, .ptr 0 128), (.rax, .lit j)]).withAlias oA4 1 0).withAlign 0 5
def SB4 (j : Nat) : SState :=
  (((init [1280, 8, 128] [(.rsp, .ptr 0 128), (.rax, .lit j)]).withAlias bA8 1 0).withAlias oA4 2 0).withAlign 0 5

/-! ## Walks -/

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [23, 285] 10 SP
sym_walk wH := run code jumps [31] 23 SH
sym_walk wD := run code jumps [36, 158] 32 SD
sym_walk wF4 := run code jumps [] 36 S36
sym_walk wS23 := run code jumps [] 158 S36
sym_walk wXt := run code jumps [] 285 SX0
-- The `F128` arm.
sym_walk wR1 := run code jumps [] 47 SF
sym_walk wXL := run code jumps [65] 56 (SX 7)
sym_walk wA1L := run code jumps [65, 69] 65 (SA1 7)
sym_walk wB1L := run code jumps [65] 69 (SB1 7)
sym_walk wM1 := run code jumps [] 88 SF
sym_walk wM2 := run code jumps [] 95 SF
sym_walk wRd := run code jumps [] 99 SF
sym_walk wG0 := run code jumps [130] 127 SF
sym_walk wA2L := run code jumps [130, 134, 23, 285] 130 (SA2 7)
sym_walk wB2L := run code jumps [130, 23, 285] 134 (SB2 7)
-- The `F64` arm.
sym_walk wS1 := run code jumps [] 169 SF
sym_walk wYL := run code jumps [182] 177 (SY 7)
sym_walk wA3L := run code jumps [182, 186] 182 (SA3 7)
sym_walk wB3L := run code jumps [182] 186 (SB3 7)
sym_walk wN1 := run code jumps [] 201 SF
sym_walk wN2 := run code jumps [] 209 SF
sym_walk wRd2 := run code jumps [] 214 SF
sym_walk wG1 := run code jumps [245] 242 SF
sym_walk wA4L := run code jumps [245, 249, 23, 285] 245 (SA4 7)
sym_walk wB4L := run code jumps [245, 23, 285] 249 (SB4 7)

def wX (j : Nat) : Option (List Leaf) := run code jumps [65] 56 (SX j)
def wA1 (j : Nat) : Option (List Leaf) := run code jumps [65, 69] 65 (SA1 j)
def wB1 (j : Nat) : Option (List Leaf) := run code jumps [65] 69 (SB1 j)
def wA2 (j : Nat) : Option (List Leaf) := run code jumps [130, 134] 130 (SA2 j)
def wB2 (j : Nat) : Option (List Leaf) := run code jumps [130] 134 (SB2 j)
def wY (j : Nat) : Option (List Leaf) := run code jumps [182] 177 (SY j)
def wA3 (j : Nat) : Option (List Leaf) := run code jumps [182, 186] 182 (SA3 j)
def wB3 (j : Nat) : Option (List Leaf) := run code jumps [182] 186 (SB3 j)
def wA4 (j : Nat) : Option (List Leaf) := run code jumps [245, 249] 245 (SA4 j)
def wB4 (j : Nat) : Option (List Leaf) := run code jumps [245] 249 (SB4 j)

/-! ## Checks -/

/-- The registers `l` untouched. -/
def kept (S : SState) (l : List Reg64) : Bool := l.all fun q => S.reg q == some (.reg q)

/-- `j + R13` as the binary forms it, and the test that it is past the lane's end `lim`. -/
def addJ (j : Nat) : Sym := if j = 0 then .reg .r13 else .bin .add .W64 (.lit j) (.reg .r13)
def ncS (j : Nat) (lim : Reg64) : SBool := .not (.cmp .ult .W64 (addJ j) (.reg lim))
/-- The task loop's test, from the frame's index (`F128`) or RDX (`F64`). -/
def tcS (i : Sym) : SBool := .not (.cmp .eq .W64 (.bin .add .W64 i (.lit 1)) (.load 0 208 8))

/-- RSP after the prologue, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1152)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    kept wE.S0 [.rdi, .rsi, .rdx] &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wP_0 : (wP.S0.reg .rsp == some (.ptr 0 128) && kept wP.S0 [.rbp] &&
    writesWithin wP.S0 [(0, 208, 216)] && wP.S0.regions == [1280, 40]) = true := by decide +kernel

theorem wP_1 : (wP.S1.reg .rsp == some (.ptr 0 128) && kept wP.S1 [.rbp, .rsi] && wP.S1.reg .r8 == some (.load 1 8 8) &&
    loadSym wP.S1.mem 0 160 8 == .load 1 24 8 && loadSym wP.S1.mem 0 168 8 == .load 1 16 8 &&
    loadSym wP.S1.mem 0 176 8 == .load 1 8 8 && loadSym wP.S1.mem 0 192 8 == .load 1 32 8 &&
    loadSym wP.S1.mem 0 200 8 == .load 1 0 8 && loadSym wP.S1.mem 0 208 8 == .reg .rdx &&
    writesWithin wP.S1 [(0, 160, 216)] && wP.S1.regions == [1280, 40]) = true := by decide +kernel

theorem wH_1 : (wH.S1.reg .rsp == some (.ptr 0 128) && kept wH.S1 [.rbp, .rsi, .r8] &&
    wH.S1.reg .rcx == some (.load 1 0 8) && wH.S1.getR (.low .rdx .W64) == some (.lit 0) &&
    wH.S1.reg .rax == some (.bin .mul .W64 (.reg .rsi) (.lit 8)) && loadSym wH.S1.mem 0 184 8 == .reg .rsi &&
    writesWithin wH.S1 [(0, 184, 192)] && wH.S1.regions == [1280, 8, 40]) = true := by decide +kernel
theorem wH_d : (divState .W64 .rcx wH.S1).isSome = true := by decide +kernel
theorem lH1 : leafState (run code jumps [31] 23 SH) 1 SH = wH.S1 := by rw [wH]; rfl

/-- The quotient and the remainder of `8 i` by the stride. -/
def qS : Sym := .bin .udiv .W64 (.bin .mul .W64 (.reg .rsi) (.lit 8)) (.load 1 0 8)
def rS : Sym := .bin .umod .W64 (.bin .mul .W64 (.reg .rsi) (.lit 8)) (.load 1 0 8)
def q2S : Sym := .bin .add .W64 qS qS
def tagC : SBool := .cmp .eq .W64 (.load 2 0 8) (.lit 18446744073709551615)

/-- The variant's test: `Stack` to 158, `Folded` to 36, both leaves one state. -/
theorem wD_0 : (wD.S0.reg .rsp == some (.ptr 0 128) && kept wD.S0 [.rbp, .r8] && wD.S0.reg .r15 == some qS &&
    wD.S0.reg .r13 == some rS && loadSym wD.S0.mem 0 184 8 == .reg .rsi && writesWithin wD.S0 [(0, 184, 192)] &&
    wD.S0.regions == [1280, 8, 40]) = true := by decide +kernel
def r2S : Sym := .bin .add .W64 (.reg .r15) (.reg .r15)

/-- The `F128` arm's call of `row`. -/
theorem wF4_ok : (wF4.S0.reg .rsp == some (.ptr 0 120) && kept wF4.S0 [.rbp, .r13] &&
    wF4.S0.reg .rdi == some (.load 1 8 8) && wF4.S0.reg .rsi == some (.load 1 16 8) &&
    wF4.S0.reg .rdx == some (.load 1 32 8) && wF4.S0.reg .rcx == some r2S &&
    loadSym wF4.S0.mem 0 136 8 == .load 1 16 8 && loadSym wF4.S0.mem 0 144 8 == .load 1 8 8 &&
    loadSym wF4.S0.mem 0 152 8 == r2S && loadSym wF4.S0.mem 0 216 8 == .load 1 32 8 &&
    writesWithin wF4.S0 [(0, 120, 128), (0, 136, 160), (0, 216, 224)] && wF4.S0.regions == [1280, 40]) = true := by
  decide +kernel

/-- The `F64` arm's. -/
theorem wS23_ok : (wS23.S0.reg .rsp == some (.ptr 0 120) && kept wS23.S0 [.rbp, .r13] &&
    wS23.S0.reg .rdi == some (.load 1 16 8) && wS23.S0.reg .rsi == some (.load 1 24 8) &&
    wS23.S0.reg .rdx == some (.load 1 32 8) && wS23.S0.reg .rcx == some r2S && wS23.S0.reg .r15 == some r2S &&
    loadSym wS23.S0.mem 0 136 8 == .load 1 32 8 && loadSym wS23.S0.mem 0 144 8 == .load 1 24 8 &&
    loadSym wS23.S0.mem 0 152 8 == .load 1 16 8 && writesWithin wS23.S0 [(0, 120, 128), (0, 136, 160)] &&
    wS23.S0.regions == [1280, 40]) = true := by decide +kernel

theorem wXt_ok : (wXt.S0.reg .rsp == some (.ptr 0 56) &&
    [0, 1, 2, 3, 4, 5].all (fun i => wXt.S0.reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) ==
      some (.load 0 (8 * i) 8)) && wXt.S0.mem == []) = true := by decide +kernel

/-! ### The `F128` arm -/

theorem wR1_ok : (wR1.S0.reg .rsp == some (.ptr 0 120) && kept wR1.S0 [.rbp, .r13] &&
    wR1.S0.reg .rbx == some (.reg .rax) && wR1.S0.reg .r12 == some (.reg .rdx) &&
    wR1.S0.reg .rdi == some (.reg .rax) && wR1.S0.reg .rsi == some (.reg .rdx) && wR1.S0.reg .rdx == some (.reg .r13) &&
    wR1.S0.reg .r14 == some (.lit 0) && wR1.S0.reg .r15 == some (.lit 0) &&
    writesWithin wR1.S0 [(0, 120, 128)] && wR1.S0.regions == [1280]) = true := by decide +kernel

/-- Back from `x_at` number `j < 7`: its value stored, the next call. -/
def xLeaf (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call xatL 56 && lf.S.regions == [1280] && lf.S.reg .rdi == some (.reg .rbx) &&
    lf.S.reg .rsi == some (.reg .r12) && lf.S.reg .rdx == some (addJ (j + 1)) && lf.S.reg .rsp == some (.ptr 0 120) &&
    lf.S.reg .r14 == some (.lit (16 * (j + 1))) && lf.S.reg .r15 == some (.lit (j + 1)) &&
    kept lf.S [.rbx, .rbp, .r12, .r13] && loadSym lf.S.mem 0 (992 + 16 * j) 8 == .reg .rax &&
    loadSym lf.S.mem 0 (1000 + 16 * j) 8 == .reg .rdx &&
    writesWithin lf.S [(0, 120, 128), (0, 992 + 16 * j, 1008 + 16 * j)]
def xOk (j : Nat) : Bool := match wX j with
  | some [lf] => xLeaf j lf
  | _ => false
theorem wX_ok : ∀ j < 7, xOk j = true := by decide +kernel

theorem wXL_ok : (wXL.S0.reg .rsp == some (.ptr 0 128) && kept wXL.S0 [.rbx, .rbp, .r12, .r13] &&
    wXL.S0.reg .rax == some (.lit 0) && wXL.S0.reg .rdi == some (.lit 0) && wXL.S0.reg .rcx == some (.load 0 152 8) &&
    loadSym wXL.S0.mem 0 1104 8 == .reg .rax && loadSym wXL.S0.mem 0 1112 8 == .reg .rdx &&
    writesWithin wXL.S0 [(0, 1104, 1120)] && wXL.S0.regions == [1280]) = true := by decide +kernel

/-- A coefficient loop's turn `j < 7`: past the end (zeros) to the next head, or to the read. -/
def a1Leaf0 (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 65 && lf.conds == [(ncS j .r12, true)] && lf.S.regions == [1280] &&
    lf.S.reg .rsp == some (.ptr 0 128) && lf.S.reg .rax == some (.lit (16 * (j + 1))) &&
    lf.S.reg .rdi == some (.lit (j + 1)) && kept lf.S [.rbx, .rbp, .rcx, .r12, .r13] &&
    loadSym lf.S.mem 0 (1120 + 16 * j) 8 == .lit 0 && loadSym lf.S.mem 0 (1128 + 16 * j) 8 == .lit 0 &&
    writesWithin lf.S [(0, 1120 + 16 * j, 1136 + 16 * j)]
def aLeaf1 (j at_ : Nat) (lim : Reg64) (S0 : SState) (r : Reg64) (lf : Leaf) : Bool :=
  lf.stop == .at at_ && lf.conds == [(ncS j lim, false)] && lf.S.regions == S0.regions &&
    lf.S.reg r == some (addJ j) && lf.S.reg .rsp == some (.ptr 0 128) && kept lf.S [.rbx, .rbp, .r12, .r13, .r15] &&
    lf.S.mem == []
def a1Ok (j : Nat) : Bool :=
  match wA1 j with
  | some [l0, l1] => a1Leaf0 j l0 && aLeaf1 j 69 .r12 (SA1 j) .rsi l1 && l1.S.reg .rax == some (.lit (16 * j)) &&
    l1.S.reg .rdi == some (.lit j) && kept l1.S [.rcx]
  | _ => false
theorem wA1_ok : ∀ j < 7, a1Ok j = true := by decide +kernel

def b1Leaf (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 65 && lf.S.regions == [1280, 16] && lf.S.reg .rsp == some (.ptr 0 128) &&
    lf.S.reg .rax == some (.lit (16 * (j + 1))) && lf.S.reg .rdi == some (.lit (j + 1)) &&
    kept lf.S [.rbx, .rbp, .rcx, .r12, .r13] && loadSym lf.S.mem 0 (1120 + 16 * j) 8 == .load 1 0 8 &&
    loadSym lf.S.mem 0 (1128 + 16 * j) 8 == .load 1 8 8 && writesWithin lf.S [(0, 1120 + 16 * j, 1136 + 16 * j)]
def b1Ok (j : Nat) : Bool := match wB1 j with
  | some [lf] => b1Leaf j lf
  | _ => false
theorem wB1_ok : ∀ j < 7, b1Ok j = true := by decide +kernel

/-- The last turn: the next `row` call. -/
def rowCall (S : SState) (v0 v1 : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 120) && S.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    S.reg .rdx == some (.load 0 216 8) && S.reg .rsi == some (.load 0 136 8) && S.reg .rdi == some (.load 0 144 8) &&
    kept S [.rbp, .r13] && loadSym S.mem 0 1232 8 == v0 && loadSym S.mem 0 1240 8 == v1 &&
    writesWithin S [(0, 120, 128), (0, 1232, 1248)]
theorem wA1L_0 : (rowCall wA1L.S0 (.lit 0) (.lit 0) && wA1L.S0.regions == [1280]) = true := by decide +kernel
theorem wA1L_c : (ncS 7 .r12 == .not (.cmp .ult .W64 (addJ 7) (.reg .r12))) = true := by decide +kernel
theorem wA1L_1 : (wA1L.S1.reg .rsi == some (addJ 7) && wA1L.S1.reg .rcx == some (.reg .rcx) &&
    wA1L.S1.reg .rax == some (.lit 112) && wA1L.S1.reg .rdi == some (.lit 7) &&
    wA1L.S1.reg .rsp == some (.ptr 0 128) && kept wA1L.S1 [.rbx, .rbp, .r12, .r13] && wA1L.S1.mem == [] &&
    wA1L.S1.regions == [1280]) = true := by
  decide +kernel
theorem wB1L_ok : (rowCall wB1L.S0 (.load 1 0 8) (.load 1 8 8) && wB1L.S0.regions == [1280, 16]) = true := by
  decide +kernel

theorem wM1_ok : (wM1.S0.reg .rsp == some (.ptr 0 120) && kept wM1.S0 [.rbp, .r13] &&
    wM1.S0.reg .rbx == some (.reg .rax) && wM1.S0.reg .r15 == some (.reg .rdx) &&
    wM1.S0.reg .r14 == some (.ptr 0 480) &&
    wM1.S0.reg .rdi == some (.ptr 0 480) && wM1.S0.reg .rsi == some (.load 0 168 8) &&
    wM1.S0.reg .rdx == some (.ptr 0 1120) && writesWithin wM1.S0 [(0, 120, 128)] &&
    wM1.S0.regions == [1280]) = true := by
  decide +kernel

theorem wM2_ok : (wM2.S0.reg .rsp == some (.ptr 0 120) && kept wM2.S0 [.rbx, .rbp, .r13, .r14, .r15] &&
    wM2.S0.reg .rdi == some (.ptr 0 224) && wM2.S0.reg .rsi == some (.load 0 160 8) &&
    wM2.S0.reg .rdx == some (.ptr 0 992) && writesWithin wM2.S0 [(0, 120, 128)] &&
    wM2.S0.regions == [1280]) = true := by
  decide +kernel

/-- Before `reduce`: the two products' sum at 736. -/
def redCall (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 120) && kept S [.rbx, .rbp, .r13, .r14, .r15] && S.reg .rdi == some (.reg .r14) &&
    S.reg .rsi == some (.ptr 0 736) &&
    (List.range 32).all (fun w => loadSym S.mem 0 (736 + 8 * w) 8 ==
      .bin .xor .W64 (.load 0 (224 + 8 * w) 8) (.load 0 (480 + 8 * w) 8)) &&
    writesWithin S [(0, 120, 128), (0, 736, 992)] && S.regions == [1280]
theorem wRd_ok : redCall wRd.S0 = true := by decide +kernel

theorem wG0_ok : (wG0.S0.reg .rsp == some (.ptr 0 128) && kept wG0.S0 [.rbx, .rbp, .r13, .r15] &&
    wG0.S0.reg .rax == some (.lit 0) && wG0.S0.reg .rcx == some (.lit 0) && wG0.S0.reg .r8 == some (.load 0 176 8) &&
    wG0.S0.mem == [] && wG0.S0.regions == [1280]) = true := by decide +kernel

def a2Leaf0 (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 130 && lf.conds == [(ncS j .r15, true)] && lf.S.regions == [1280, 128] &&
    lf.S.reg .rsp == some (.ptr 0 128) && lf.S.reg .rax == some (.lit (16 * (j + 1))) &&
    lf.S.reg .rcx == some (.lit (j + 1)) && kept lf.S [.rbx, .rbp, .r8, .r13, .r15] &&
    loadSym lf.S.mem 0 (224 + 16 * j) 8 == .lit 0 && loadSym lf.S.mem 0 (232 + 16 * j) 8 == .lit 0 &&
    writesWithin lf.S [(0, 224 + 16 * j, 240 + 16 * j)]
def a2Ok (j : Nat) : Bool :=
  match wA2 j with
  | some [l0, l1] => a2Leaf0 j l0 && aLeaf1 j 134 .r15 (SA2 j) .rsi l1 && l1.S.reg .rax == some (.lit (16 * j)) &&
    l1.S.reg .rcx == some (.lit j) && kept l1.S [.r8]
  | _ => false
theorem wA2_ok : ∀ j < 7, a2Ok j = true := by decide +kernel

def b2Leaf (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 130 && lf.S.regions == [1280, 16, 128] && lf.S.reg .rsp == some (.ptr 0 128) &&
    lf.S.reg .rax == some (.lit (16 * (j + 1))) && lf.S.reg .rcx == some (.lit (j + 1)) &&
    kept lf.S [.rbx, .rbp, .r8, .r13, .r15] && loadSym lf.S.mem 0 (224 + 16 * j) 8 == .load 1 0 8 &&
    loadSym lf.S.mem 0 (232 + 16 * j) 8 == .load 1 8 8 && writesWithin lf.S [(0, 224 + 16 * j, 240 + 16 * j)]
def b2Ok (j : Nat) : Bool := match wB2 j with
  | some [lf] => b2Leaf j lf
  | _ => false
theorem wB2_ok : ∀ j < 7, b2Ok j = true := by decide +kernel

/-- The `F128` arm's output word `w`: the reduced sum at 480 plus `G`'s coefficient, the last element's `v0`, `v1`. -/
def gS (w : Nat) (v0 v1 : Sym) : Sym := if w = 14 then v0 else if w = 15 then v1 else .load 0 (224 + 8 * w) 8
/-- The store of the task's output (region `o`) and the test of the task loop. -/
def storeOk (S : SState) (o : Nat) (i : Sym) (out : Nat → Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 128) && S.reg .rsi == some (.bin .add .W64 i (.lit 1)) && kept S [.rbp, .r8] &&
    (List.range 16).all (fun w => loadSym S.mem o (8 * w) 8 == out w)
def out2 (v0 v1 : Sym) (w : Nat) : Sym := .bin .xor .W64 (.load 0 (480 + 8 * w) 8) (gS w v0 v1)
theorem wA2L_0 : (storeOk wA2L.S0 1 (.load 0 184 8) (out2 (.lit 0) (.lit 0)) &&
    writesWithin wA2L.S0 [(0, 336, 352), (1, 0, 128)] && wA2L.S0.regions == [1280, 128]) = true := by decide +kernel
theorem wA2L_2 : (wA2L.S1.reg .rsi == some (addJ 7) && wA2L.S1.reg .rcx == some (.lit 7) &&
    wA2L.S1.reg .rax == some (.lit 112) &&
    wA2L.S1.reg .rsp == some (.ptr 0 128) && kept wA2L.S1 [.rbx, .rbp, .r8, .r13, .r15] && wA2L.S1.mem == [] &&
    wA2L.S1.regions == [1280, 128]) = true := by decide +kernel
theorem wB2L_0 : (storeOk wB2L.S0 2 (.load 0 184 8) (out2 (.load 1 0 8) (.load 1 8 8)) &&
    writesWithin wB2L.S0 [(0, 336, 352), (2, 0, 128)] && wB2L.S0.regions == [1280, 16, 128]) = true := by
  decide +kernel

/-! ### The `F64` arm -/

theorem wS1_ok : (wS1.S0.reg .rsp == some (.ptr 0 120) && kept wS1.S0 [.rbp, .r13, .r15] &&
    wS1.S0.reg .rbx == some (.reg .rax) && wS1.S0.reg .r12 == some (.reg .rdx) &&
    wS1.S0.reg .rdi == some (.reg .rax) && wS1.S0.reg .rsi == some (.reg .rdx) && wS1.S0.reg .rdx == some (.reg .r13) &&
    wS1.S0.reg .r14 == some (.lit 0) && writesWithin wS1.S0 [(0, 120, 128)] && wS1.S0.regions == [1280]) = true := by
  decide +kernel

def yLeaf (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call xat8L 177 && lf.S.regions == [1280] && lf.S.reg .rdi == some (.reg .rbx) &&
    lf.S.reg .rsi == some (.reg .r12) && lf.S.reg .rdx == some (addJ (j + 1)) && lf.S.reg .rsp == some (.ptr 0 120) &&
    lf.S.reg .r14 == some (.lit (j + 1)) && kept lf.S [.rbx, .rbp, .r12, .r13, .r15] &&
    loadSym lf.S.mem 0 (992 + 8 * j) 8 == .reg .rax && writesWithin lf.S [(0, 120, 128), (0, 992 + 8 * j, 1000 + 8 * j)]
def yOk (j : Nat) : Bool := match wY j with
  | some [lf] => yLeaf j lf
  | _ => false
theorem wY_ok : ∀ j < 7, yOk j = true := by decide +kernel

theorem wYL_ok : (wYL.S0.reg .rsp == some (.ptr 0 128) && kept wYL.S0 [.rbx, .rbp, .r12, .r13, .r15] &&
    wYL.S0.reg .rax == some (.lit 0) && loadSym wYL.S0.mem 0 1048 8 == .reg .rax &&
    writesWithin wYL.S0 [(0, 1048, 1056)] && wYL.S0.regions == [1280]) = true := by decide +kernel

def a3Leaf0 (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 182 && lf.conds == [(ncS j .r12, true)] && lf.S.regions == [1280] &&
    lf.S.reg .rsp == some (.ptr 0 128) && lf.S.reg .rax == some (.lit (j + 1)) &&
    kept lf.S [.rbx, .rbp, .r12, .r13, .r15] && loadSym lf.S.mem 0 (1120 + 8 * j) 8 == .lit 0 &&
    writesWithin lf.S [(0, 1120 + 8 * j, 1128 + 8 * j)]
def a3Ok (j : Nat) : Bool :=
  match wA3 j with
  | some [l0, l1] => a3Leaf0 j l0 && aLeaf1 j 186 .r12 (SA3 j) .rcx l1 && l1.S.reg .rax == some (.lit j)
  | _ => false
theorem wA3_ok : ∀ j < 7, a3Ok j = true := by decide +kernel

def b3Leaf (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 182 && lf.S.regions == [1280, 8] && lf.S.reg .rsp == some (.ptr 0 128) &&
    lf.S.reg .rax == some (.lit (j + 1)) && kept lf.S [.rbx, .rbp, .r12, .r13, .r15] &&
    loadSym lf.S.mem 0 (1120 + 8 * j) 8 == .load 1 0 8 && writesWithin lf.S [(0, 1120 + 8 * j, 1128 + 8 * j)]
def b3Ok (j : Nat) : Bool := match wB3 j with
  | some [lf] => b3Leaf j lf
  | _ => false
theorem wB3_ok : ∀ j < 7, b3Ok j = true := by decide +kernel

def row8Call (S : SState) (v : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 120) && S.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    S.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && S.reg .rdx == some (.load 0 136 8) &&
    S.reg .rsi == some (.load 0 144 8) && S.reg .rdi == some (.load 0 152 8) && kept S [.rbp, .r13] &&
    loadSym S.mem 0 1176 8 == v && writesWithin S [(0, 120, 128), (0, 1176, 1184)]
theorem wA3L_0 : (row8Call wA3L.S0 (.lit 0) && wA3L.S0.regions == [1280]) = true := by decide +kernel
theorem wA3L_1 : (wA3L.S1.reg .rcx == some (addJ 7) && wA3L.S1.reg .rsp == some (.ptr 0 128) &&
    wA3L.S1.reg .rax == some (.lit 7) &&
    kept wA3L.S1 [.rbx, .rbp, .r12, .r13, .r15] &&
    wA3L.S1.mem == [] && wA3L.S1.regions == [1280]) = true := by decide +kernel
theorem wB3L_ok : (row8Call wB3L.S0 (.load 1 0 8) && wB3L.S0.regions == [1280, 8]) = true := by decide +kernel

/-- Four words of the frame from `o`, as a vector. -/
def ld4 (o : Nat) : VSym := .lanes4 (.load 0 o 8) (.load 0 (o + 8) 8) (.load 0 (o + 16) 8) (.load 0 (o + 24) 8)

theorem wN1_ok : (wN1.S0.reg .rsp == some (.ptr 0 120) && kept wN1.S0 [.rbp, .r13] &&
    wN1.S0.reg .rbx == some (.reg .rax) && wN1.S0.reg .r15 == some (.reg .rdx) &&
    wN1.S0.reg .r14 == some (.ptr 0 480) &&
    wN1.S0.reg .rdi == some (.ptr 0 480) && wN1.S0.reg .rsi == some (.load 0 168 8) &&
    wN1.S0.vreg .mm0 == some (ld4 1120) && wN1.S0.vreg .mm1 == some (ld4 1152) &&
    writesWithin wN1.S0 [(0, 120, 128)] && wN1.S0.regions == [1280]) = true := by decide +kernel

theorem wN2_ok : (wN2.S0.reg .rsp == some (.ptr 0 120) && kept wN2.S0 [.rbx, .rbp, .r13, .r14, .r15] &&
    wN2.S0.reg .rdi == some (.ptr 0 224) && wN2.S0.reg .rsi == some (.load 0 160 8) &&
    wN2.S0.vreg .mm0 == some (ld4 992) && wN2.S0.vreg .mm1 == some (ld4 1024) &&
    writesWithin wN2.S0 [(0, 120, 128)] && wN2.S0.regions == [1280]) = true := by decide +kernel

theorem wRd2_ok : redCall wRd2.S0 = true := by decide +kernel

theorem wG1_ok : (wG1.S0.reg .rsp == some (.ptr 0 128) && kept wG1.S0 [.rbx, .rbp, .r13, .r15] &&
    wG1.S0.reg .rax == some (.lit 0) && wG1.S0.reg .rdx == some (.load 0 184 8) &&
    wG1.S0.reg .r8 == some (.load 0 176 8) && wG1.S0.mem == [] && wG1.S0.regions == [1280]) = true := by decide +kernel

def a4Leaf0 (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 245 && lf.conds == [(ncS j .r15, true)] && lf.S.regions == [1280, 128] &&
    lf.S.reg .rsp == some (.ptr 0 128) && lf.S.reg .rax == some (.lit (j + 1)) &&
    kept lf.S [.rbx, .rbp, .rdx, .r8, .r13, .r15] && loadSym lf.S.mem 0 (736 + 8 * j) 8 == .lit 0 &&
    writesWithin lf.S [(0, 736 + 8 * j, 744 + 8 * j)]
def a4Ok (j : Nat) : Bool :=
  match wA4 j with
  | some [l0, l1] => a4Leaf0 j l0 && aLeaf1 j 249 .r15 (SA4 j) .rcx l1 && l1.S.reg .rax == some (.lit j) &&
    kept l1.S [.rdx, .r8]
  | _ => false
theorem wA4_ok : ∀ j < 7, a4Ok j = true := by decide +kernel

def b4Leaf (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 245 && lf.S.regions == [1280, 8, 128] && lf.S.reg .rsp == some (.ptr 0 128) &&
    lf.S.reg .rax == some (.lit (j + 1)) && kept lf.S [.rbx, .rbp, .rdx, .r8, .r13, .r15] &&
    loadSym lf.S.mem 0 (736 + 8 * j) 8 == .load 1 0 8 && writesWithin lf.S [(0, 736 + 8 * j, 744 + 8 * j)]
def b4Ok (j : Nat) : Bool := match wB4 j with
  | some [lf] => b4Leaf j lf
  | _ => false
theorem wB4_ok : ∀ j < 7, b4Ok j = true := by decide +kernel

/-- The `F64` arm's output word `w`: element `w / 2`'s reduced coefficient plus `G`'s (`v` the last). -/
def out4 (v : Sym) (w : Nat) : Sym :=
  .bin .xor .W64 (.load 0 (480 + 8 * w) 8) (if w % 2 = 1 then .lit 0 else if w = 14 then v else .load 0 (736 + 4 * w) 8)
theorem wA4L_0 : (storeOk wA4L.S0 1 (.reg .rdx) (out4 (.lit 0)) &&
    writesWithin wA4L.S0 [(0, 224, 352), (0, 792, 800), (1, 0, 128)] && wA4L.S0.regions == [1280, 128]) = true := by
  decide +kernel
theorem wA4L_2 : (wA4L.S1.reg .rcx == some (addJ 7) && wA4L.S1.reg .rsp == some (.ptr 0 128) &&
    wA4L.S1.reg .rax == some (.lit 7) &&
    kept wA4L.S1 [.rbx, .rbp, .rdx, .r8, .r13, .r15] &&
    wA4L.S1.mem == [] && wA4L.S1.regions == [1280, 128]) = true := by decide +kernel
theorem wB4L_0 : (storeOk wB4L.S0 2 (.reg .rdx) (out4 (.load 1 0 8)) &&
    writesWithin wB4L.S0 [(0, 224, 352), (0, 792, 800), (2, 0, 128)] && wB4L.S0.regions == [1280, 8, 128]) = true := by
  decide +kernel

/-! ### The families' leaves -/

theorem wX_some {j : Nat} (hj : j < 7) : ∃ lf, wX j = some [lf] ∧ xLeaf j lf = true := by
  have h := wX_ok j hj
  unfold xOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wB1_some {j : Nat} (hj : j < 7) : ∃ lf, wB1 j = some [lf] ∧ b1Leaf j lf = true := by
  have h := wB1_ok j hj
  unfold b1Ok at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wB2_some {j : Nat} (hj : j < 7) : ∃ lf, wB2 j = some [lf] ∧ b2Leaf j lf = true := by
  have h := wB2_ok j hj
  unfold b2Ok at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wY_some {j : Nat} (hj : j < 7) : ∃ lf, wY j = some [lf] ∧ yLeaf j lf = true := by
  have h := wY_ok j hj
  unfold yOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wB3_some {j : Nat} (hj : j < 7) : ∃ lf, wB3 j = some [lf] ∧ b3Leaf j lf = true := by
  have h := wB3_ok j hj
  unfold b3Ok at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wB4_some {j : Nat} (hj : j < 7) : ∃ lf, wB4 j = some [lf] ∧ b4Leaf j lf = true := by
  have h := wB4_ok j hj
  unfold b4Ok at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wA1_some {j : Nat} (hj : j < 7) : ∃ l0 l1, wA1 j = some [l0, l1] ∧
    (a1Leaf0 j l0 && aLeaf1 j 69 .r12 (SA1 j) .rsi l1 && l1.S.reg .rax == some (.lit (16 * j)) &&
      l1.S.reg .rdi == some (.lit j) && kept l1.S [.rcx]) = true := by
  have h := wA1_ok j hj
  unfold a1Ok at h
  split at h
  next l0 l1 hl => exact ⟨l0, l1, hl, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wA2_some {j : Nat} (hj : j < 7) : ∃ l0 l1, wA2 j = some [l0, l1] ∧
    (a2Leaf0 j l0 && aLeaf1 j 134 .r15 (SA2 j) .rsi l1 && l1.S.reg .rax == some (.lit (16 * j)) &&
      l1.S.reg .rcx == some (.lit j) && kept l1.S [.r8]) = true := by
  have h := wA2_ok j hj
  unfold a2Ok at h
  split at h
  next l0 l1 hl => exact ⟨l0, l1, hl, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wA3_some {j : Nat} (hj : j < 7) : ∃ l0 l1, wA3 j = some [l0, l1] ∧
    (a3Leaf0 j l0 && aLeaf1 j 186 .r12 (SA3 j) .rcx l1 && l1.S.reg .rax == some (.lit j)) = true := by
  have h := wA3_ok j hj
  unfold a3Ok at h
  split at h
  next l0 l1 hl => exact ⟨l0, l1, hl, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wA4_some {j : Nat} (hj : j < 7) : ∃ l0 l1, wA4 j = some [l0, l1] ∧
    (a4Leaf0 j l0 && aLeaf1 j 249 .r15 (SA4 j) .rcx l1 && l1.S.reg .rax == some (.lit j) &&
      kept l1.S [.rdx, .r8]) = true := by
  have h := wA4_ok j hj
  unfold a4Ok at h
  split at h
  next l0 l1 hl => exact ⟨l0, l1, hl, h⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC33Walks
