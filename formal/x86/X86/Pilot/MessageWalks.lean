module

public import X86.Spec.CallFrame
public import X86.Pilot.ReduceMap
public import X86.Code.F.New_call_9c1f59df
public meta import X86.Code.F.New_call_9c1f59df
public meta import X86.Sym

/-!
# The pool task of `constraints::message_joined`: the walks

`Task::new::call` of `for_each(map_collect(fold_reduce(sum_vectors(...))))` (`crates/stable_prover/parallel/src/lib.rs`,
`crates/stable_prover/lean_vm_core/src/constraints.rs`): items `s..e` (RSI, RDX) of the closure at RDI, each a block of
`fold_reduce`: `block(i, n, blocks)`'s tasks, each folding `add_state_message` over its vectors of eight rows into
three `Acc8`, then `Acc8::sum` into the item's three sums, written to the output.

The frame: `push rbp; mov rsp, rbp`, five pushes, `andq $-32`, `sub 1984`. Region 0 is the aligned frame from 160
below the final RSP (`partial`'s zone), 2144 bytes: a frame offset is RSP's plus 160. Frame words: 288 the range's
end, 264 the output, 280 `&n`, 272 `&blocks`, 200 `sum_vectors`' closure, 296 the item, 384 the sums (48 bytes), 328
the block's end, 304 `64 chunk`, 312 `vectors`, 320 `chunk`, 208 `64 chunk t`, 336 `t + 1`, 360 the task's end, 192
`width`, 216 `message_joined`'s closure, 248 `width / 2`, 344 `64 width`, 352 `lows.len()`, 240 `64 width b + 64`,
368 `b + 1`, 224 and 232 the rows' bases, 190 `ends` (2 bytes), 256 `256 e`, 376 `e`, 832 `256 (e + 1)`. Blocks:
1216 `eq`, 1344 the three accumulators, 448 and 576 a product's operands (and `reduce`'s output at 576), 704 the linear
part, 864 a product, spill slots `spillO q`.
-/

namespace X86.Pilot.MessageWalks

open X86.Sym X86.Code.F.New_call_9c1f59df
open X86.Pilot.ReduceMap (vS)

@[expose] public section

def blockL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"
def partialL : Label := "_RINvNtCsfbRHrTo4UN0_17stable_primitives11multilinear7partialNtNtNtB4_5field8gf2_64x24F128EB4_"
def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-- The entry: the pushes (region 0, from the pushes' base). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- The prologue: the frame (region 0), the closure (region 1). -/
def SP : SState := (init [2144, 40] [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0)]).withAlign 0 5
/-- An item's head: the frame, `n` and `blocks` (regions 1, 2). -/
def SH : SState :=
  (((init [2144, 8, 8] [(.rsp, .ptr 0 160)]).withAlias (.load 0 280 8) 1 0).withAlias (.load 0 272 8) 2 0).withAlign 0 5
/-- Back from `block`: the frame, `sum_vectors`' closure (1), `chunk` (2), `vectors` (3). -/
def SB : SState := ((((init [2144, 24, 8, 8] [(.rsp, .ptr 0 160)]).withAlias (.load 0 200 8) 1 0).withAlias
  (.load 1 0 8) 2 0).withAlias (.load 1 8 8) 3 0).withAlign 0 5
/-- The frame alone. -/
def SF : SState := (init [2144] [(.rsp, .ptr 0 160)]).withAlign 0 5
/-- Back from `memset`: the frame, `sum_vectors`' closure (1), `message_joined`'s (2), `width` (3). -/
def SM : SState := ((((init [2144, 24, 72, 8] [(.rsp, .ptr 0 160)]).withAlias (.load 0 200 8) 1 0).withAlias
  (.load 1 16 8) 2 0).withAlias (.load 2 0 8) 3 0).withAlign 0 5
/-- A vector's head: the frame, `message_joined`'s closure (1), `per` (2). -/
def SN : SState :=
  (((init [2144, 72, 8] [(.rsp, .ptr 0 160)]).withAlias (.load 0 216 8) 1 0).withAlias (.load 1 56 8) 2 0).withAlign 0 5
/-- `eqr[per b..]`, `RSI + 16 per b`. -/
def eqA : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .rcx) (.lit 4))
/-- Eight `eq` values: the frame, `eqr[per b..][..8]` (1), the closure (2), `ends` (3). -/
def SQ : SState := ((((init [2144, 128, 72, 2] [(.rsp, .ptr 0 160)]).withAlias eqA 1 0).withAlias
    (.load 0 216 8) 2 0).withAlias
  (.load 2 64 8) 3 0).withAlign 0 5
/-- Back from `partial`: the frame, the closure (1), `ends` (2). -/
def SR : SState :=
  (((init [2144, 72, 2] [(.rsp, .ptr 0 160)]).withAlias (.load 0 216 8) 1 0).withAlias (.load 1 64 8) 2 0).withAlign 0 5
/-- Row 0 of the vector, of `lows` (1) and of `highs` (2), from the frame words 224 and 232; registers `ks`. -/
def SR0 (ks : List (Reg64 × Sym)) : SState := (((init [2144, 128, 128] ((.rsp, .ptr 0 160) :: ks)).withAlias
    (.load 0 224 8) 1
  0).withAlias (.load 0 232 8) 2 0).withAlign 0 5 |>.withAlign 1 5 |>.withAlign 2 5
/-- Sum `e`'s head: `RCX = e`, `256 e` at 256. -/
def SEh (e : Nat) : SState := (SR0 [(.rcx, .lit e)]).withKnownList [⟨0, 256, 8, .lit (256 * e)⟩]
/-- Rows `2 g + 1` and `2 g + 2` of `lows` (1) and `highs` (2), at `R15 + 2 RBX` and `R13 + 2 RBX`. -/
def loA : Sym := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rbx) (.lit 2))
def hiA : Sym := .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbx) (.lit 2))
/-- The sum's register `q` (as `Acc8`'s bytes `32 q..`): YMM 11, 5, 10, 9, 8, 7, 6, 4. -/
def ymmR : Nat → RegMm
  | 0 => .mm11 | 1 => .mm5 | 2 => .mm10 | 3 => .mm9 | 4 => .mm8 | 5 => .mm7 | 6 => .mm6 | _ => .mm4
/-- Its spill slot. -/
def spillO (q : Nat) : Nat := [1120, 800, 1152, 1184, 704, 736, 768, 832].getD q 0
/-- Register `q`'s lanes, variables `4 q .. 4 q + 3`. -/
def accV (q : Nat) : VSym := .lanes4 (.var (4 * q)) (.var (4 * q + 1)) (.var (4 * q + 2)) (.var (4 * q + 3))
/-- A pair's head of sum `e`: the frame, the rows (1, 2), the sum in its registers. -/
def SG (e : Nat) : SState := (List.range 8).foldl (fun S q => S.setVReg (ymmR q) (some (accV q)))
  ((((init [2144, 256, 256] [(.rsp, .ptr 0 160), (.rcx, .lit e)]).withAlias loA 1 0).withAlias hiA 2 0).withAlign 0 5
    |>.withAlign 1 5 |>.withAlign 2 5)
/-- Back from a pair's product: `e` at 376, `256 e` at 256. -/
def SAp (e : Nat) : SState := (SR0 []).withKnownList [⟨0, 376, 8, .lit e⟩, ⟨0, 256, 8, .lit (256 * e)⟩]
/-- Back from the second product of sum `e`: `RBX = 256 e`, `R12 = e + 1`, `256 (e + 1)` at 832. -/
def SFe (e : Nat) : SState := ((init [2144] [(.rsp, .ptr 0 160), (.rbx, .lit (256 * e)), (.r12, .lit
    (e + 1))]).withAlign 0
  5).withKnownList [⟨0, 832, 8, .lit (256 * (e + 1))⟩]
/-- The item's output, at the output's address plus `48 i`. -/
def oA : Sym := .bin .add .W64 (.load 0 264 8)
  (.bin .shl .W64 (.bin .add .W64 (.load 0 296 8) (.bin .mul .W64 (.load 0 296 8) (.lit 2))) (.lit 4))
def SO : SState := ((init [2144, 48] [(.rsp, .ptr 0 160)]).withAlias oA 1 0).withAlign 0 5
/-- The exit through RBP. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [22, 483] 10 SP
sym_walk wH := run code jumps [] 22 SH
sym_walk wB := run code jumps [52, 467] 34 SB
sym_walk wT := run code jumps [] 52 SF
sym_walk wM := run code jumps [90, 402] 59 SM
sym_walk wN := run code jumps [120] 90 SN
sym_walk wQ := run code jumps [147] 120 SQ
sym_walk wR := run code jumps [147] 134 SR
def wEh (e : Nat) : Option (List Leaf) := run code jumps [176] 147 (SEh e)
def wG (e : Nat) : Option (List Leaf) := run code jumps [] 176 (SG e)
def wA (e : Nat) : Option (List Leaf) := run code jumps [176] 265 (SAp e)
sym_walk wD := run code jumps [] 349 SF
def wF (e : Nat) : Option (List Leaf) := run code jumps [147, 90, 402] 366 (SFe e)
sym_walk wS := run code jumps [52, 467] 402 SF
sym_walk wO := run code jumps [22, 483] 467 SO
sym_walk wX := run code jumps [] 483 SX

/-! ## The walks' leaves, decided -/

/-- The registers the walks keep: RBP. -/
def kb (S : SState) : Bool := S.reg .rbp == some (.reg .rbp)

def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1984)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    [Reg64.rdi, .rsi, .rdx].all (fun q => wE.S0.reg q == some (.reg q)) &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

/-- The range's end test. -/
def cR : SBool := .not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))

theorem wP_0 : (wP.S0.reg .rsp == some (.ptr 0 160) && kb wP.S0 && loadSym wP.S0.mem 0 288 8 == .reg .rdx &&
    writesWithin wP.S0 [(0, 288, 296)] && wP.S0.regions == [2144, 40]) = true := by decide +kernel

/-- The frame's constants as the prologue writes them: closure word `o` at frame offset `f`. -/
def cstSlots : List (Nat × Nat) := [(280, 8), (272, 16), (200, 24), (264, 32)]

theorem wP_1 : (wP.S1.reg .rsp == some (.ptr 0 160) && kb wP.S1 && wP.S1.reg .rcx == some (.reg .rsi) &&
    loadSym wP.S1.mem 0 288 8 == .reg .rdx && cstSlots.all (fun p => loadSym wP.S1.mem 0 p.1 8 == .load 1 p.2 8) &&
    writesWithin wP.S1 [(0, 200, 208), (0, 264, 296)] && wP.S1.regions == [2144, 40]) = true := by decide +kernel

theorem wH_0 : (wH.S0.reg .rdi == some (.reg .rcx) && wH.S0.reg .rsi == some (.load 1 0 8) &&
    wH.S0.reg .rdx == some (.load 2 0 8) && wH.S0.reg .rsp == some (.ptr 0 152) && kb wH.S0 &&
    loadSym wH.S0.mem 0 296 8 == .reg .rcx && (List.range 6).all (fun w => loadSym wH.S0.mem 0
        (384 + 8 * w) 8 == .lit 0) &&
    writesWithin wH.S0 [(0, 152, 160), (0, 296, 304), (0, 384, 432)] && wH.S0.regions == [2144, 8, 8]) = true := by
  decide +kernel

/-- The block's tasks test. -/
def cB : SBool := .not (.cmp .ult .W64 (.reg .rax) (.reg .rdx))

theorem wB_0 : (wB.S0.reg .rsp == some (.ptr 0 160) && kb wB.S0 && loadSym wB.S0.mem 0 328 8 == .reg .rdx &&
    writesWithin wB.S0 [(0, 328, 336)] && wB.S0.regions == [2144, 24, 8, 8]) = true := by decide +kernel

theorem wB_1 : (wB.S1.reg .rsp == some (.ptr 0 160) && kb wB.S1 && wB.S1.reg .rax == some (.reg .rax) &&
    loadSym wB.S1.mem 0 328 8 == .reg .rdx && loadSym wB.S1.mem 0 320 8 == .load 2 0 8 &&
    loadSym wB.S1.mem 0 312 8 == .load 3 0 8 && loadSym wB.S1.mem 0 304 8 == .bin .shl .W64 (.load 2 0 8) (.lit 6) &&
    loadSym wB.S1.mem 0 208 8 == .bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.load 2 0 8)) (.lit 6) &&
    writesWithin wB.S1 [(0, 208, 216), (0, 304, 336)] && wB.S1.regions == [2144, 24, 8, 8]) = true := by decide +kernel

theorem wT_0 : (wT.S0.reg .rdi == some (.ptr 0 1344) && wT.S0.reg .rsi == some (.lit 0) &&
    wT.S0.reg .rdx == some (.lit 768) && wT.S0.reg .rbx == some (.reg .rax) && wT.S0.reg .rsp == some (.ptr 0 152) &&
    kb wT.S0 && writesWithin wT.S0 [(0, 152, 160)] && wT.S0.regions == [2144]) = true := by decide +kernel

/-- `chunk (t + 1)` and the task's end `min(vectors, chunk (t + 1))`, as the binary computes them. -/
def c1S : Sym := .bin .mul .W64 (.load 0 320 8) (.bin .add .W64 (.reg .rbx) (.lit 1))
def endS : Sym := .ite (.cmp .ult .W64 (.load 0 312 8) c1S) (.load 0 312 8) c1S
/-- The task's first vector `chunk t`. -/
def bsS : Sym := .bin .mul .W64 (.load 0 320 8) (.reg .rbx)
def cM : SBool := .not (.cmp .ult .W64 bsS endS)

theorem wM_0 : (wM.S0.reg .rsp == some (.ptr 0 160) && kb wM.S0 && loadSym wM.S0.mem 0 360 8 == endS &&
    loadSym wM.S0.mem 0 336 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && writesWithin wM.S0 [(0, 336, 344), (0, 360,
        368)] &&
    wM.S0.regions == [2144, 24, 72, 8]) = true := by decide +kernel

theorem wM_1 : (wM.S1.reg .rsp == some (.ptr 0 160) && kb wM.S1 && wM.S1.reg .rcx == some bsS &&
    wM.S1.reg .rdi == some (.load 3 0 8) && loadSym wM.S1.mem 0 360 8 == endS &&
    loadSym wM.S1.mem 0 336 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym wM.S1.mem 0 192 8 == .load 3 0 8 &&
    loadSym wM.S1.mem 0 344 8 == .bin .shl .W64 (.load 3 0 8) (.lit 6) &&
    loadSym wM.S1.mem 0 240 8 == .bin .add .W64 (.lit 64) (.bin .mul .W64 (.load 3 0 8) (.load 0 208 8)) &&
    loadSym wM.S1.mem 0 248 8 == .bin .shr .W64 (.load 3 0 8) (.lit 1) && loadSym wM.S1.mem 0 352 8 == .load 2 16 8 &&
    loadSym wM.S1.mem 0 216 8 == .load 1 16 8 &&
    writesWithin wM.S1 [(0, 192, 200), (0, 216, 224), (0, 240, 256), (0, 336, 368)] &&
    wM.S1.regions == [2144, 24, 72, 8]) = true := by decide +kernel

/-- `x > y`, unsigned, as the binary tests it. -/
def gtS (x y : Sym) : SBool := .and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))
/-- The vector's rows `width b .. width (b + 1)`, and `per b`. -/
def rS0 : Sym := .bin .mul .W64 (.reg .rdi) (.reg .rcx)
def rS1 : Sym := .bin .mul .W64 (.reg .rdi) (.bin .add .W64 (.reg .rcx) (.lit 1))
def pbS : Sym := .bin .mul .W64 (.reg .rcx) (.load 2 0 8)
/-- `per <= 7`. -/
def p7 : SBool := .or (.cmp .ult .W64 (.load 2 0 8) (.lit 7)) (.cmp .eq .W64 (.load 2 0 8) (.lit 7))

/-- The registers a vector's head sets, as both its leaves have them. -/
def nOk (S : SState) : Bool :=
  S.reg .rcx == some pbS && S.reg .rsi == some (.load 1 40 8) && S.reg .rdx == some (.load 1 48 8) &&
    S.reg .r8 == some (.load 2 0 8) && S.reg .rbx == some rS0 && S.reg .r15 == some (.load 1 8 8) &&
    S.reg .r13 == some (.load 1 24 8) && kb S && loadSym S.mem 0 368 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    S.regions == [2144, 72, 8]

theorem wN_3 : (nOk wN.S3 && wN.S3.reg .rdi == some (.ptr 0 1216) && wN.S3.reg .rsp == some (.ptr 0 152) &&
    writesWithin wN.S3 [(0, 152, 160), (0, 368, 376)]) = true := by decide +kernel

theorem wN_5 : (nOk wN.S5 && wN.S5.reg .rdi == some (.reg .rdi) && wN.S5.reg .rsp == some (.ptr 0 160) &&
    writesWithin wN.S5 [(0, 368, 376)]) = true := by decide +kernel

/-- The rows' bases and `ends`, as a vector's head stores them before the sums. -/
def rowsOk (S : SState) (en : Nat) : Bool :=
  S.reg .rcx == some (.lit 0) && [Reg64.r13, .r15].all (fun q => S.reg q == some (.reg q)) &&
    S.reg .rsp == some (.ptr 0 160) && kb S && loadSym S.mem 0 256 8 == .lit 0 &&
    loadSym S.mem 0 190 2 == .un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load en 0 2))) &&
    loadSym S.mem 0 224 8 == .bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .rbx) (.lit 7)) &&
    loadSym S.mem 0 232 8 == .bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .rbx) (.lit 7))

theorem wQ_0 : (rowsOk wQ.S0 3 && wQ.S0.reg .rdi == some (.reg .rdi) &&
    (List.range 16).all (fun w => loadSym wQ.S0.mem 0 (1216 + 8 * w) 8 == .load 1 (8 * w) 8) &&
    writesWithin wQ.S0 [(0, 190, 192), (0, 224, 240), (0, 256, 264), (0, 1216, 1344)] &&
    wQ.S0.regions == [2144, 128, 72, 2]) = true := by decide +kernel

theorem wR_0 : (rowsOk wR.S0 2 && wR.S0.reg .rdi == some (.load 0 192 8) &&
    writesWithin wR.S0 [(0, 190, 192), (0, 224, 240), (0, 256, 264)] && wR.S0.regions == [2144, 72, 2]) = true := by
  decide +kernel

/-! ### The sums' walks, for each `e` -/

/-- `width = 0`, `width / 2 = 0`, `ends[e] = 0`. -/
def zW : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0)
def zH : SBool := .cmp .eq .W64 (.load 0 248 8) (.lit 0)
def zE (e : Nat) : SBool := .cmp .eq .W8 (.load 0 (190 + e) 1) (.lit 0)
/-- The linear part's word `w` of sum `e`: row 0 of `lows`, of `highs`, or zero. -/
def linS (e w : Nat) : Sym := if e = 2 then .lit 0 else .load (e + 1) (8 * w) 8
/-- A walk to `reduce` of sum `e`, the sum's word `w` (at 864 + 8 w) being `sw w`. -/
def redOk (e : Nat) (sw : Nat → Sym) (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 0 576) && S.reg .rsi == some (.ptr 0 864) && S.reg .r14 == some (.ptr 0 864) &&
    S.reg .rbx == some (.lit (256 * e)) && S.reg .r12 == some (.lit (e + 1)) && S.reg .rsp == some (.ptr 0 152) &&
    kb S && [Reg64.r13, .r15].all (fun q => S.reg q == some (.reg q)) &&
    loadSym S.mem 0 832 8 == .lit (256 * (e + 1)) &&
    (List.range 32).all (fun w => loadSym S.mem 0 (864 + 8 * w) 8 == sw w) &&
    (List.range 16).all (fun w => loadSym S.mem 0 (704 + 8 * w) 8 == linS e w) &&
    writesWithin S [(0, 152, 160), (0, 704, 1120)] && S.regions == [2144, 128, 128]

def zV (_q : Nat) : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)
/-- Sum `e`'s first pair's head. -/
def headOk (e : Nat) (S : SState) : Bool :=
  S.reg .rbx == some (.load 0 240 8) && S.reg .rcx == some (.lit e) && S.reg .r12 == some (.lit 2) &&
    S.reg .r14 == some (.load 0 248 8) && [Reg64.rdi, .r13, .r15].all (fun q => S.reg q == some (.reg q)) &&
    S.reg .rsp == some (.ptr 0 160) && kb S && (List.range 8).all (fun q => S.vreg (ymmR q) == some (zV q)) &&
    loadSym S.mem 0 376 8 == .lit e && writesWithin S [(0, 376, 384)] && S.regions == [2144, 128, 128]

def ehOk (e : Nat) : Bool :=
  match wEh e with
  | some lv => lv.all fun lf =>
      (lf.stop == .stuck 494 && lf.conds.contains (zW, true)) ||
      (lf.stop == .call redL 349 && redOk e (fun _ => .lit 0) lf.S &&
        (lf.conds.contains (zH, true) || (decide (e < 2) && lf.conds.contains (zE e, true)))) ||
      (lf.stop == .at 176 && headOk e lf.S && lf.conds.contains (zH, false) &&
        (e == 2 || lf.conds.contains (zE e, false)))
  | none => false

theorem eh_ok : ∀ e < 3, ehOk e = true := by decide +kernel

/-- Pair `g`'s rows of sum `e`: of `lows`, of `highs`, or their sum, from offset `o`. -/
def rowS (e o : Nat) : Sym :=
  if e = 0 then .load 1 o 8 else if e = 1 then .load 2 o 8 else .bin .xor .W64 (.load 2 o 8) (.load 1 o 8)
/-- The row tests. -/
def tG1 : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (.reg .r12) (.lit 18446744073709551615)) (.reg .rdi))
def tG2 : SBool := .not (.cmp .ult .W64 (.reg .r12) (.reg .rdi))

def gOk (e : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 0 864) && S.reg .rsi == some (.ptr 0 448) && S.reg .rdx == some (.ptr 0 576) &&
    S.reg .rsp == some (.ptr 0 152) && kb S &&
    [Reg64.rbx, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.reg q)) &&
    (List.range 16).all (fun w => loadSym S.mem 0 (448 + 8 * w) 8 == rowS e (8 * w) &&
      loadSym S.mem 0 (576 + 8 * w) 8 == rowS e (128 + 8 * w)) &&
    (List.range 8).all (fun q => (List.range 4).all fun j => loadSym S.mem 0 (spillO q + 8 * j) 8 == .var
        (4 * q + j)) &&
    writesWithin S [(0, 152, 160), (0, 448, 1216)] && S.regions == [2144, 256, 256]

def gwOk (e : Nat) : Bool :=
  match wG e with
  | some lv => lv.all fun lf =>
      (lf.stop == .stuck 494 && (lf.conds.contains (tG1, true) || lf.conds.contains (tG2, true))) ||
      (lf.stop == .call mulL 265 && gOk e lf.S)
  | none => false

theorem gw_ok : ∀ e < 3, gwOk e = true := by decide +kernel

/-- More pairs; `width = 0` read from the frame. -/
def cA : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0))
def zWA : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 192 8) (.load 0 192 8)) (.lit 0)
/-- Register `q`'s lane `j` after a pair: its spill slot's XOR the product's. -/
def xS (q j : Nat) : Sym := .bin .xor .W64 (.load 0 (spillO q + 8 * j) 8) (.load 0 (864 + 32 * q + 8 * j) 8)
def xV (q : Nat) : VSym := .lanes4 (xS q 0) (xS q 1) (xS q 2) (xS q 3)

def aHeadOk (e : Nat) (S : SState) : Bool :=
  S.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 18446744073709551488)) && S.reg .rcx == some (.lit e) &&
    S.reg .rdi == some (.load 0 192 8) && S.reg .r12 == some (.bin .add .W64 (.lit 2) (.reg .r12)) &&
    S.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && [Reg64.r13, .r15].all (fun q => S.reg q == some
        (.reg q)) &&
    S.reg .rsp == some (.ptr 0 160) && kb S && (List.range 8).all (fun q => S.vreg (ymmR q) == some (xV q)) &&
    S.mem == [] && S.regions == [2144, 128, 128]

def awOk (e : Nat) : Bool :=
  match wA e with
  | some lv => lv.all fun lf =>
      (lf.stop == .stuck 494 && lf.conds.contains (zWA, true)) ||
      (lf.stop == .call redL 349 && redOk e (fun w => xS (w / 4) (w % 4)) lf.S && lf.conds.contains (cA, false)) ||
      (lf.stop == .at 176 && aHeadOk e lf.S && lf.conds.contains (cA, true))
  | none => false

theorem aw_ok : ∀ e < 3, awOk e = true := by decide +kernel

theorem wD_0 : (wD.S0.reg .rdi == some (.reg .r14) && wD.S0.reg .rsi == some (.ptr 0 448) &&
    wD.S0.reg .rdx == some (.ptr 0 1216) && wD.S0.reg .rsp == some (.ptr 0 152) && kb wD.S0 &&
    [Reg64.rbx, .r12, .r13, .r14, .r15].all (fun q => wD.S0.reg q == some (.reg q)) &&
    (List.range 16).all (fun w => loadSym wD.S0.mem 0 (448 + 8 * w) 8 ==
      .bin .xor .W64 (.load 0 (704 + 8 * w) 8) (.load 0 (576 + 8 * w) 8)) &&
    writesWithin wD.S0 [(0, 152, 160), (0, 448, 576)] && wD.S0.regions == [2144]) = true := by decide +kernel

/-- Accumulator `e` plus the product. -/
def accOk (e : Nat) (S : SState) : Bool :=
  (List.range 32).all fun w => loadSym S.mem 0 (1344 + 256 * e + 8 * w) 8 ==
    .bin .xor .W64 (.load 0 (864 + 8 * w) 8) (.load 0 (1344 + 256 * e + 8 * w) 8)
/-- The next vector. -/
def cF : SBool := .cmp .ult .W64 (.load 0 368 8) (.load 0 360 8)

def fNext (e : Nat) (S : SState) : Bool :=
  S.reg .rbx == some (.lit (256 * e)) && S.reg .rcx == some (.lit (e + 1)) && S.reg .rdi == some (.load 0 192 8) &&
    [Reg64.r13, .r15].all (fun q => S.reg q == some (.reg q)) && S.reg .rsp == some (.ptr 0 160) && kb S &&
    loadSym S.mem 0 256 8 == .lit (256 * (e + 1)) && accOk e S &&
    writesWithin S [(0, 256, 264), (0, 1344 + 256 * e, 1600 + 256 * e)] && S.regions == [2144]

def fEnd (S : SState) : Bool :=
  S.reg .rdi == some (.load 0 192 8) && S.reg .rcx == some (.load 0 368 8) &&
    [Reg64.r13, .r15].all (fun q => S.reg q == some (.reg q)) && S.reg .rsp == some (.ptr 0 160) && kb S &&
    loadSym S.mem 0 240 8 == .bin .add .W64 (.load 0 344 8) (.load 0 240 8) && loadSym S.mem 0 256 8 == .lit 768 &&
    accOk 2 S && writesWithin S [(0, 240, 248), (0, 256, 264), (0, 1856, 2112)] && S.regions == [2144]

def fwOk (e : Nat) : Bool :=
  match wF e with
  | some lv => lv.all fun lf =>
      (decide (e < 2) && lf.stop == .at 147 && fNext e lf.S) ||
      (e == 2 && fEnd lf.S && ((lf.stop == .at 90 && lf.conds.contains (cF, true)) ||
        (lf.stop == .at 402 && lf.conds.contains (cF, false))))
  | none => false

theorem fw_ok : ∀ e < 3, fwOk e = true := by decide +kernel

/-! ### The task's sums, the output, the exit -/

/-- Lane `i` of coefficient `c` of accumulator `e`'s four registers XORed, as the binary does. -/
def yP (e c i : Nat) : Sym :=
  let b := 1344 + 256 * e + 32 * c + 8 * i
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.load 0 (b + 64) 8) (.load 0 b 8)) (.load 0 (b + 128) 8))
    (.load 0 (b + 192) 8)
/-- The two 128-bit lanes XORed. -/
def vP (e c : Nat) : VSym :=
  .bin .xor .W128 (.lanes4 (yP e c 2) (yP e c 3) (.lit 0) (.lit 0)) (.lanes4 (yP e c 0) (yP e c 1) (yP e c 2)
      (yP e c 3))
/-- `old + reduce(hi:lo)`, as the binary computes it. -/
def sumS (lo hi old : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 lo old) (.bin .add .W64 (vS hi) (vS hi)))
    (.bin .xor .W64 (.bin .shl .W64 (vS hi) (.lit 4)) (.bin .mul .W64 (vS hi) (.lit 8)))) (vS hi)
def sumW (e c : Nat) : Sym := sumS (.vlane (vP e c) 0) (.vlane (vP e c) 1) (.load 0 (384 + 16 * e + 8 * c) 8)

/-- The next task. -/
def cS : SBool := .not (.cmp .eq .W64 (.load 0 336 8) (.load 0 328 8))

theorem wS_sums : ∀ e < 3, ∀ c < 2, loadSym wS.S0.mem 0 (384 + 16 * e + 8 * c) 8 = sumW e c := by decide +kernel

theorem wS_rax : wS.S0.reg .rax = some (.load 0 336 8) := by decide +kernel
theorem wS_rsp : wS.S0.reg .rsp = some (.ptr 0 160) := by decide +kernel
theorem wS_rbp : wS.S0.reg .rbp = some (.reg .rbp) := by decide +kernel
theorem wS_208 : loadSym wS.S0.mem 0 208 8 = .bin .add .W64 (.load 0 304 8) (.load 0 208 8) := by decide +kernel
theorem wS_ww : writesWithin wS.S0 [(0, 208, 216), (0, 384, 432)] = true := by decide +kernel
theorem wS_rg : wS.S0.regions = [2144] := by decide +kernel

/-- The next item. -/
def cO : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.load 0 296 8) (.lit 1)) (.load 0 288 8))

theorem wO_0 : (wO.S0.reg .rcx == some (.bin .add .W64 (.load 0 296 8) (.lit 1)) && wO.S0.reg .rsp == some
    (.ptr 0 160) &&
    kb wO.S0 && (List.range 6).all (fun w => loadSym wO.S0.mem 1 (8 * w) 8 == .load 0 (384 + 8 * w) 8) &&
    writesWithin wO.S0 [(0, 1344, 1392), (1, 0, 48)] && wO.S0.regions == [2144, 48]) = true := by decide +kernel

theorem wX_0 : (wX.S0.reg .rsp == some (.ptr 0 56) && popsOk wX.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24),
    (.r15, 32), (.rbp, 40)] && wX.S0.mem == []) = true := by decide +kernel

end

end X86.Pilot.MessageWalks
