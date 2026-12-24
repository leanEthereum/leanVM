module

public import ProverX64V3Clmul.Pool.MleEvalPar.TrampExec
public meta import ProverX64V3Clmul.Pool.MleEvalPar.TrampExec
public import Bridge.ProverX64V3Clmul.Code.Field.MleEvalParClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Field.MleEvalParClosure0
public import ProverAsm.Runtime.Sites.MleEvalParSite
public import ProverAsm.Heavy

/-!
# The row evaluation's blocks, run by the symbolic executor (x86-64)

`mle_eval_par::{closure#0}` (`MleEvalParClosure0`), row `i` of the table:

- The entry (`c0` to `c4`, from `entryS`): region 0 the 24 bytes of locals and the return address
  (RSP at its offset 24), region 1 the captures `mc` (RSI), region 2 `high`'s pointer and length,
  region 3 the byte `low_vars`, region 4 `low`'s pointer and length, region 5 `high[i]`, all
  read-only but the frame.
  `b0`: `i ≥ |high|` to the panic (`L9`); `b1`, `b2`: the row's slice `[i << lv, (i + 1) << lv)` of
  the table out of bounds to the panic (`L10`); `b3`: `high[i]` in XMM0 and RCX, the slice's length
  (`lenS`) and `8 |low|` spilled, unequal to the panic (`L11`); `b4`: the chunks (`r10S`) none to
  `L5` (`c8`, `b8`: the sums zero), else `b5` (`c5`): RAX the row's second half-chunk, RDX `low`'s
  first `c2` array, the sums zero.
- The loop's body (`c6`, `b6`, from `loopS`): region 0 the chunk's weights (`rdx - 160`), region 1
  its eight words of the row (`rax - 32`); the three sums in XMM3, XMM2, XMM1 (`ymm`), each lane the
  old lane xor four carry-less products. `b7` (`c7`) jumps to `L8`.
- `L8` (`d9a`, the first ten instructions of `b9`, from `l8S`): the sums' halves folded, the
  coefficients' low and high words (`unpack`), the high words' top nibbles, the constant
  `.LCPI756_0` (region 0) in XMM1. The reductions and the product (`b9`'s next 64 instructions) are
  not the executor's (`Tail`, `E_313946`).
- The return (`d9c`, `b9`'s last five instructions, from `exitS`): region 0 the locals and the
  return address, region 1 the output (RDI); the result's three words stored, `ret`.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar.Eval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MleEvalParClosure0

@[expose] public section

/-- `high[i]`'s address, as `b3` computes it: `hp + 8 · 3i`. -/
def highA : Sym :=
  .bin .add .W64 (.load 2 0 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8))

/-- XMM1 to XMM3's lanes their atoms. -/
def accS (S : SState) : SState :=
  ((S.setVReg .mm1 (mkLanes 8 (.vreg .mm1))).setVReg .mm2 (mkLanes 8 (.vreg .mm2))).setVReg .mm3
    (mkLanes 8 (.vreg .mm3))

/-- At the entry: region 0 the locals and the return address (RSP at 24), region 1 the captures
(RSI), region 2 `high`'s pointer and length, region 3 `low_vars`, region 4 `low`'s pointer and
length, region 5 `high[i]`; XMM1 to XMM3's lanes their atoms, which `b5` and `b8` zero. -/
def entryS : SState :=
  accS (initRo [1, 2, 3, 4, 5] [32, 40, 16, 1, 16, 24] [(.rsp, .ptr 0 24), (.rsi, .ptr 1 0)] []
    [] [(.load 1 0 8, 2, -8), (.load 1 32 8, 3, 0), (.load 1 8 8, 4, -8), (highA, 5, 0)])

/-- At the loop's head (`L7`): region 0 the chunk's weights (`rdx - 160`), region 1 its words of
the row (`rax - 32`), XMM0 to XMM3's lanes their atoms. -/
def loopS : SState :=
  accS ((initRo [0, 1] [192, 64] [(.rdx, .ptr 0 160), (.rax, .ptr 1 32)]).setVReg .mm0
    (mkLanes 8 (.vreg .mm0)))

/-- At `L8`: region 0 the constant `.LCPI756_0`, 16-aligned, XMM0 to XMM3's lanes their atoms. -/
def l8S : SState :=
  accS ({ init [16] [] [(ProverAsm.Runtime.mleConst, 0)] [alignFact 0 16] with
    roRegions := [0] }.setVReg .mm0 (mkLanes 8 (.vreg .mm0)))

/-- At the stores: region 0 the locals and the return address (RSP), region 1 the output (RDI),
XMM2's lanes its atoms. -/
def exitS : SState :=
  (init [32, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]).setVReg .mm2 (mkLanes 8 (.vreg .mm2))

end

set_option Elab.async false

sym_part c0 := exec b0 entryS
sym_part c1 := exec b1 c0.out
sym_part c2 := exec b2 c1.out
sym_part c3 := exec b3 c2.out
sym_part c4 := exec b4 c3.out
sym_part c5 := exec b5 c4.out
sym_part c8 := exec b8 c4.out
sym_part c6 := exec b6 loopS
sym_part c7 := exec b7 c6.out
sym_part d9a := exec (slice b9 0 11) l8S
sym_part d9c := exec (slice b9 75 5) exitS

@[expose] public section

/-- `low_vars`, zero-extended. -/
def lvS : Sym := .un (.zext .W8) .W32 (.load 3 0 1)

/-- The row's slice of the table, `[i << lv, (i + 1) << lv)`, and its length. -/
def loS : Sym := .bin .shl .W64 (.reg .rdx) lvS
def hiS : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) lvS
def lenS : Sym := .bin .sub .W64 hiS loS

/-- `|low|`, the weights' blocks. -/
def w8S : Sym := .load 4 8 8

/-- The chunks: `min (len >> 3) |low|`. -/
def r10S : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .shr .W64 lenS (.lit 3)) w8S)) w8S (.bin .shr .W64 lenS (.lit 3))

/-- The registers every part keeps: the callee-saved ones, RDI. -/
def keptRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15, .rdi]

/-- `high[i]` in XMM0. -/
def highL : List Sym := [.load 5 0 8, .load 5 8 8]

/-- The entry's two spills: the slice's length at 8, `8 |low|` at 16. -/
def entryMem : List Write := [⟨0, 16, 8, .bin .mul .W64 w8S (.lit 8)⟩, ⟨0, 8, 8, lenS⟩]

/-- Two zero lanes. -/
def zeroL : List Sym := [.lit 0, .lit 0]

/-- A carry-less product's low and high words of a weight's word (region 0) and a word of the
row (region 1), at their offsets. -/
def cl (a b : Nat) : Sym := .bin .clmul .W64 (.load 0 a 8) (.load 1 b 8)
def ch (a b : Nat) : Sym := .bin .clmulhi .W64 (.load 0 a 8) (.load 1 b 8)
def xr (a b : Sym) : Sym := .bin .xor .W64 a b

/-- A lane after the loop's body: the old lane `v` xor four products. -/
def bodyLane (p0 v p1 p2 p3 : Sym) : Sym := xr (xr (xr p0 v) (xr p1 p2)) p3

/-- The coefficient of `y^0` after the body (XMM3). -/
def acc0L : List Sym :=
  [bodyLane (cl 0 0) (.vreg .mm3 0) (cl 32 32) (cl 64 8) (cl 96 40),
    bodyLane (ch 0 0) (.vreg .mm3 1) (ch 32 32) (ch 64 8) (ch 96 40),
    bodyLane (cl 16 16) (.vreg .mm3 2) (cl 48 48) (cl 80 24) (cl 112 56),
    bodyLane (ch 16 16) (.vreg .mm3 3) (ch 48 48) (ch 80 24) (ch 112 56)]

/-- The coefficient of `y^1` after the body (XMM2). -/
def acc1L : List Sym :=
  [bodyLane (cl 8 0) (.vreg .mm2 0) (cl 72 8) (cl 40 32) (cl 104 40),
    bodyLane (ch 8 0) (.vreg .mm2 1) (ch 72 8) (ch 40 32) (ch 104 40),
    bodyLane (cl 24 16) (.vreg .mm2 2) (cl 88 24) (cl 56 48) (cl 120 56),
    bodyLane (ch 24 16) (.vreg .mm2 3) (ch 88 24) (ch 56 48) (ch 120 56)]

/-- The coefficient of `y^2` after the body (XMM1). -/
def acc2L : List Sym :=
  [bodyLane (cl 128 0) (.vreg .mm1 0) (cl 136 8) (cl 160 32) (cl 168 40),
    bodyLane (ch 128 0) (.vreg .mm1 1) (ch 136 8) (ch 160 32) (ch 168 40),
    bodyLane (cl 144 16) (.vreg .mm1 2) (cl 152 24) (cl 176 48) (cl 184 56),
    bodyLane (ch 144 16) (.vreg .mm1 3) (ch 152 24) (ch 176 48) (ch 184 56)]

/-- Lanes `a` and `b` of vector register `r` xored. -/
def xl (r : RegMm) (a b : Nat) : Sym := xr (.vreg r a) (.vreg r b)

end

public section

theorem c0_out : c0.exit = .cond (.not (.cmp .ult .W64 (.reg .rdx) (.load 2 8 8))) label_9 ∧
    c0.out.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem c1_exit : c1.exit = .cond (.cmp .ult .W64 hiS loS) label_10 := by decide +kernel

theorem c2_exit : c2.exit = .cond (.and (.not (.cmp .ult .W64 hiS (.load 1 24 8)))
    (.not (.cmp .eq .W64 hiS (.load 1 24 8)))) label_10 := by
  decide +kernel

theorem c3_exit : c3.exit =
    .cond (.not (.cmp .eq .W64 lenS (.bin .mul .W64 w8S (.lit 8)))) label_11 := by
  decide +kernel

theorem c4_exit : c4.exit = .cond (.cmp .eq .W64 (.bin .and .W64 r10S r10S) (.lit 0)) label_5 := by
  decide +kernel

theorem c5_out : c5.exit = .fall ∧
    c5.out.reg .rax = some (.bin .add .W64 (.lit 32)
      (.bin .add .W64 (.load 1 16 8) (.bin .mul .W64 loS (.lit 8)))) ∧
    c5.out.reg .rdx = some (.bin .add .W64 (.lit 160) (.load 4 0 8)) ∧
    c5.out.reg .r10 = some r10S ∧ c5.out.reg .rcx = some (.load 5 16 8) ∧
    c5.out.reg .rsp = some (.ptr 0 0) ∧ keepsAll c5.out keptRegs = true ∧ c5.out.mem = entryMem ∧
    c5.out.vreg .mm0 = some highL ∧ c5.out.vreg .mm1 = some zeroL ∧ c5.out.vreg .mm2 = some zeroL ∧
    c5.out.vreg .mm3 = some zeroL := by
  decide +kernel

theorem c8_out : c8.exit = .fall ∧ c8.out.reg .rcx = some (.load 5 16 8) ∧
    c8.out.reg .rsp = some (.ptr 0 0) ∧ keepsAll c8.out keptRegs = true ∧ c8.out.mem = entryMem ∧
    c8.out.vreg .mm0 = some highL ∧ c8.out.vreg .mm1 = some zeroL ∧ c8.out.vreg .mm2 = some zeroL ∧
    c8.out.vreg .mm3 = some zeroL := by
  decide +kernel

theorem c6_out : c6.exit = .cond (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r10) (.lit 1)) (.lit 0)))
      label_7 ∧
    c6.out.reg .rax = some (.ptr 1 96) ∧ c6.out.reg .rdx = some (.ptr 0 352) ∧
    c6.out.reg .r10 = some (.bin .sub .W64 (.reg .r10) (.lit 1)) ∧
    keepsAll c6.out (.rsp :: .rcx :: keptRegs) = true ∧ c6.out.mem = [] ∧
    c6.out.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧ c6.out.vreg .mm1 = some acc2L ∧
    c6.out.vreg .mm2 = some acc1L ∧ c6.out.vreg .mm3 = some acc0L := by
  decide +kernel

theorem c7_out : c7.exit = .jump label_8 ∧ c7.out = c6.out := by decide +kernel

theorem d9a_out : d9a.exit = .fall ∧ keepsAll d9a.out (.rsp :: .rcx :: keptRegs) = true ∧
    d9a.out.mem = [] ∧ d9a.out.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧
    d9a.out.vreg .mm1 = some [.load 0 0 8, .load 0 8 8] ∧
    d9a.out.vreg .mm2 = some [xl .mm3 3 1, xl .mm2 3 1] ∧
    d9a.out.vreg .mm3 = some [.bin .shr .W64 (xl .mm3 3 1) (.lit 60),
      .bin .shr .W64 (xl .mm2 3 1) (.lit 60)] ∧
    d9a.out.vreg .mm4 = some [xl .mm1 2 0, xl .mm1 3 1] ∧
    d9a.out.vreg .mm5 = some [xl .mm3 2 0, xl .mm2 2 0] := by
  decide +kernel

theorem d9c_out : d9c.exit = .ret (.load 0 24 8) ∧ d9c.out.reg .rsp = some (.ptr 0 32) ∧
    keepsAll d9c.out (List.take 6 keptRegs) = true ∧
    d9c.out.mem = [⟨1, 16, 8, .reg .rsi⟩, ⟨1, 8, 8, .vreg .mm2 1⟩, ⟨1, 0, 8, .vreg .mm2 0⟩] := by
  decide +kernel

theorem b9_len : b9.length = 80 := by decide +kernel

end

end ProverX64V3Clmul.Pool.MleEvalPar.Eval
