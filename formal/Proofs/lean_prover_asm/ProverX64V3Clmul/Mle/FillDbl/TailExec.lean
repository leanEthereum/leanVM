module

public import ProverX64V3Clmul.Mle.FillDbl.BlockExec
public meta import ProverX64V3Clmul.Mle.FillDbl.BlockExec
public meta import Lean.Elab.Tactic

/-!
# `fill_eq_doubling`'s tail, run by the symbolic executor (x86-64)

A level of `half < 4` entries has no block of four: its entries are the tail (`.LBB758_8`,
directive 160), up to three scalar products, unrolled. As `half` is a power of two, a tail is one
entry (`half = 1`, walks `tA*`) or two (`half = 2`, walks `tB*`). Each walk starts from the tail with
`half` a literal in R14 and RSI, so that the executor folds the tail's addresses and branches:
region 0 is the frame (the coordinate's limbs spilled at `RSP`, `RSP + 32` and `RSP + 64`),
region 1 the table's `2 half` entries (`out[..2 half]`, at RDX), region 2 `.LCPI758_1`
(`G_SPILL_256`'s first 16 bytes, 16-aligned, read-only).

Each entry's product looks up `G_SPILL_256` twice by masks that are not literals; as for the block
(`BlockExec.lean`), the walks end after each lookup and the next starts with its two lanes as
variables (`vars2 i`). Entry `e`'s product `L e · rk` is stored to `hi` (`out[half + e]`) and added
to `lo` (`out[e]`): `storeA_eval`, `storeB_eval`.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Pool.FillEq (noWrite limb limb_mul dOf)

@[expose] public section

/-- `.LCPI758_1`, `G_SPILL_256`'s first 16 bytes. -/
def spill16 : Label := ".LCPI758_1"

/-- The mask `0x7FFFFFFFFFFFFFC` of R8, which rounds a count down to a multiple of four. -/
def maskR8 : Nat := 576460752303423484

/-- At the tail of a level of `h` entries per half: region 0 the frame, region 1 `out[..2 h]`,
region 2 the table's 16 bytes. -/
def tailS (h : Nat) : SState :=
  ({ init [160, 48 * h, 16] [(.rsp, .ptr 0 0), (.rdx, .ptr 1 0), (.r14, .lit h), (.rsi, .lit h),
      (.r8, .lit maskR8)] [(spill16, 2)] [alignFact 2 16] with roRegions := [0, 2] } : SState).setVReg
    .mm1 spill4

/-- The general registers the tail keeps, besides RSP, RDX and R8 (known). -/
def tailKept : List Reg64 := [.rax, .rbx, .rcx, .rdi, .r10, .r11]

/-- A lookup's two lanes: the variables from `i`. -/
def vars2 (i : Nat) : List Sym := [.var i, .var (i + 1)]

/-- The table's lanes as XMM0 loads them. -/
def tableL : List Sym := [.load 2 0 8, .load 2 8 8]

end

set_option Elab.async false

sym_walk tMA0 := run code (jumpTable code) [208] 160 (tailS 1)
sym_walk tGA0 := run code (jumpTable code) [209] 160 (tailS 1)
sym_walk tMA1 := run code (jumpTable code) [217] 209 (tGA0.S0.setVReg .mm8 (vars2 0))
sym_walk tGA1 := run code (jumpTable code) [218] 209 (tGA0.S0.setVReg .mm8 (vars2 0))
sym_walk tGA2 := run code (jumpTable code) [22] 218 (tGA1.S0.setVReg .mm7 (vars2 2))

sym_walk tMB0 := run code (jumpTable code) [208] 160 (tailS 2)
sym_walk tGB0 := run code (jumpTable code) [209] 160 (tailS 2)
sym_walk tMB1 := run code (jumpTable code) [217] 209 (tGB0.S0.setVReg .mm8 (vars2 0))
sym_walk tGB1 := run code (jumpTable code) [218] 209 (tGB0.S0.setVReg .mm8 (vars2 0))
sym_walk tMB2 := run code (jumpTable code) [258] 218 (tGB1.S0.setVReg .mm7 (vars2 2))
sym_walk tGB2 := run code (jumpTable code) [259] 218 (tGB1.S0.setVReg .mm7 (vars2 2))
sym_walk tMB3 := run code (jumpTable code) [267] 259 (tGB2.S0.setVReg .mm7 (vars2 4))
sym_walk tGB3 := run code (jumpTable code) [268] 259 (tGB2.S0.setVReg .mm7 (vars2 4))
sym_walk tGB4 := run code (jumpTable code) [22] 268 (tGB3.S0.setVReg .mm7 (vars2 6))

@[expose] public section

def tmaskA0 : List Sym := (tMA0.S0.vreg .mm8).getD []
def tmaskA1 : List Sym := (tMA1.S0.vreg .mm7).getD []
def tmaskB0 : List Sym := (tMB0.S0.vreg .mm8).getD []
def tmaskB1 : List Sym := (tMB1.S0.vreg .mm7).getD []
def tmaskB2 : List Sym := (tMB2.S0.vreg .mm7).getD []
def tmaskB3 : List Sym := (tMB3.S0.vreg .mm7).getD []

/-- The write of `out`'s qword `q`, one entry per half: `lo`'s newest. -/
def idxA (q : Nat) : Nat := if q < 3 then 2 - q else 8 - q

/-- The write of `out`'s qword `q`, two entries per half. -/
def idxB (q : Nat) : Nat :=
  if q < 3 then 8 - q else if q < 6 then 5 - q else if q < 9 then 17 - q else 14 - q

end

public section

theorem tlookupsA : tGA0.S0.vreg .mm8 = some (mkLanes 2 (shufLaneSym tableL tmaskA0)) ∧
    tGA1.S0.vreg .mm7 = some (mkLanes 2 (shufLaneSym tableL tmaskA1)) := by
  decide +kernel

theorem tlookupsB : tGB0.S0.vreg .mm8 = some (mkLanes 2 (shufLaneSym tableL tmaskB0)) ∧
    tGB1.S0.vreg .mm7 = some (mkLanes 2 (shufLaneSym tableL tmaskB1)) ∧
    tGB2.S0.vreg .mm7 = some (mkLanes 2 (shufLaneSym tableL tmaskB2)) ∧
    tGB3.S0.vreg .mm7 = some (mkLanes 2 (shufLaneSym tableL tmaskB3)) := by
  decide +kernel

theorem twritesA : ∀ i < 48,
    findWrite 1 i tGA2.S0.mem = some ((tGA2.S0.mem.getD (idxA (i / 8)) noWrite).v, i % 8) := by
  decide +kernel

theorem twritesB : ∀ i < 96,
    findWrite 1 i tGB4.S0.mem = some ((tGB4.S0.mem.getD (idxB (i / 8)) noWrite).v, i % 8) := by
  decide +kernel

theorem tailOutA : tGA2.S0.vreg .mm1 = some spill4 ∧
    ProverX64V3Clmul.Pool.GPowers.keepsAll tGA2.S0 tailKept = true ∧
    tGA2.S0.reg .rsp = some (.ptr 0 0) ∧ tGA2.S0.reg .rdx = some (.ptr 1 0) ∧
    tGA2.S0.reg .r8 = some (.lit maskR8) := by
  decide +kernel

theorem tailOutB : tGB4.S0.vreg .mm1 = some spill4 ∧
    ProverX64V3Clmul.Pool.GPowers.keepsAll tGB4.S0 tailKept = true ∧
    tGB4.S0.reg .rsp = some (.ptr 0 0) ∧ tGB4.S0.reg .rdx = some (.ptr 1 0) ∧
    tGB4.S0.reg .r8 = some (.lit maskR8) := by
  decide +kernel

theorem twrittenA : ∀ w ∈ tGA2.S0.mem, w.r = 1 ∧ w.off + w.n ≤ 48 := by decide +kernel
theorem twrittenB : ∀ w ∈ tGB4.S0.mem, w.r = 1 ∧ w.off + w.n ≤ 96 := by decide +kernel

end

/-! ## The algebra -/

@[expose] public section

/-- The entry and the coefficient of lookup lane `n`: four lanes an entry, the first two the
coefficients of `y^0` and `y^1`, the last two that of `y^2`. -/
def tEC (n : Nat) : Nat := if n % 4 < 2 then n % 4 else 2

/-- The high word of lookup lane `n`'s unreduced coefficient of `L e · H`. -/
def thiOf (H : ProverAsm.FieldE.F192) (L : Nat → ProverAsm.FieldE.F192) (n : Nat) : BitVec 64 :=
  (dOf (L (n / 4)) H (tEC n)).lane 64 1

/-- Lookup lane `n`'s value. -/
def tSpillVar (H : ProverAsm.FieldE.F192) (L : Nat → ProverAsm.FieldE.F192) (n : Nat) :
    BitVec 64 :=
  ProverAsm.FieldLanes64.gSpill (thiOf H L n >>> 60)

end

public section

theorem apply_mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- The values the tail reads, `n` entries per half: the coordinate `H`'s limbs (spilled to the frame
and in R12 and R15), `lo`'s entries' limbs (region 1) and the lookups (the variables). -/
structure TAtoms [Kraken.Labels] (env : Env) (H : ProverAsm.FieldE.F192)
    (L : Nat → ProverAsm.FieldE.F192) (n : Nat) : Prop where
  f0 : env.load 0 0 8 = H.c1
  f32 : env.load 0 32 8 = H.c2
  f64 : env.load 0 64 8 = H.c0
  r12 : env.regs .r12 = H.c1
  r15 : env.regs .r15 = H.c0
  ld : ∀ e < n, ∀ q < 3, env.load 1 (24 * e + 8 * q) 8 = limb (L e) q
  vars : ∀ v < 4 * n, env.vars v = tSpillVar H L v

end

open ProverX64V3Clmul.Pool.FillEq in
macro "tail_algA " ha:term:max " [" ids:ident,* "]" : tactic => `(tactic| (
    have l00 := ($ha).ld 0 (by decide) 0 (by decide)
    have l01 := ($ha).ld 0 (by decide) 1 (by decide)
    have l02 := ($ha).ld 0 (by decide) 2 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02
    have v0 := ($ha).vars 0 (by decide)
    have v1 := ($ha).vars 1 (by decide)
    have v2 := ($ha).vars 2 (by decide)
    have v3 := ($ha).vars 3 (by decide)
    simp only [tSpillVar, thiOf, tEC, Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, reduceIte] at v0 v1 v2 v3
    unfold $[$(ids.getElems)]*
    simp only [SState.vreg, vlookup, vlaneAt, List.getD_cons_zero, List.getD_cons_succ,
      Option.getD_some, reduceIte, Sym.eval, ($ha).f0, ($ha).f32, ($ha).f64, ($ha).r12, ($ha).r15,
      l00, l01, l02, v0, v1, v2, v3,
      thiOf, tEC, limb, idxA, idxB, apply_mul8, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceMul, Nat.reduceLT, reduceCtorEq]
    group_alg))

open ProverX64V3Clmul.Pool.FillEq in
macro "tail_algB " ha:term:max " [" ids:ident,* "]" : tactic => `(tactic| (
    have l00 := ($ha).ld 0 (by decide) 0 (by decide)
    have l01 := ($ha).ld 0 (by decide) 1 (by decide)
    have l02 := ($ha).ld 0 (by decide) 2 (by decide)
    have l10 := ($ha).ld 1 (by decide) 0 (by decide)
    have l11 := ($ha).ld 1 (by decide) 1 (by decide)
    have l12 := ($ha).ld 1 (by decide) 2 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02 l10 l11 l12
    have v0 := ($ha).vars 0 (by decide)
    have v1 := ($ha).vars 1 (by decide)
    have v2 := ($ha).vars 2 (by decide)
    have v3 := ($ha).vars 3 (by decide)
    have v4 := ($ha).vars 4 (by decide)
    have v5 := ($ha).vars 5 (by decide)
    have v6 := ($ha).vars 6 (by decide)
    have v7 := ($ha).vars 7 (by decide)
    simp only [tSpillVar, thiOf, tEC, Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, reduceIte] at v0 v1 v2 v3 v4 v5 v6 v7
    unfold $[$(ids.getElems)]*
    simp only [SState.vreg, vlookup, vlaneAt, List.getD_cons_zero, List.getD_cons_succ,
      Option.getD_some, reduceIte, Sym.eval, ($ha).f0, ($ha).f32, ($ha).f64, ($ha).r12, ($ha).r15,
      l00, l01, l02, l10, l11, l12, v0, v1, v2, v3, v4, v5, v6, v7,
      thiOf, tEC, limb, idxA, idxB, apply_mul8, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceMul, Nat.reduceLT, reduceCtorEq]
    group_alg))

public section

variable [Kraken.Labels] {env : Env} {H : ProverAsm.FieldE.F192} {L : Nat → ProverAsm.FieldE.F192}

set_option linter.unusedSimpArgs false

theorem tmaskA0_eval (ha : TAtoms env H L 1) :
    ∀ j < 2, (vlaneAt tmaskA0 j).eval env = thiOf H L (0 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> tail_algA ha [tmaskA0, tMA0.S0]

theorem tmaskA1_eval (ha : TAtoms env H L 1) :
    ∀ j < 2, (vlaneAt tmaskA1 j).eval env = thiOf H L (2 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> tail_algA ha [tmaskA1, tMA1.S0]

theorem tmaskB0_eval (ha : TAtoms env H L 2) :
    ∀ j < 2, (vlaneAt tmaskB0 j).eval env = thiOf H L (0 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> tail_algB ha [tmaskB0, tMB0.S0]

theorem tmaskB1_eval (ha : TAtoms env H L 2) :
    ∀ j < 2, (vlaneAt tmaskB1 j).eval env = thiOf H L (2 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> tail_algB ha [tmaskB1, tMB1.S0]

theorem tmaskB2_eval (ha : TAtoms env H L 2) :
    ∀ j < 2, (vlaneAt tmaskB2 j).eval env = thiOf H L (4 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> tail_algB ha [tmaskB2, tMB2.S0]

theorem tmaskB3_eval (ha : TAtoms env H L 2) :
    ∀ j < 2, (vlaneAt tmaskB3 j).eval env = thiOf H L (6 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> tail_algB ha [tmaskB3, tMB3.S0]

set_option maxRecDepth 8000 in
/-- **One entry's stores**: `lo`'s limb `q` gains that of `L 0 · H`, `hi`'s is it. -/
theorem storeA_eval (ha : TAtoms env H L 1) : ∀ q < 3,
    (tGA2.S0.mem.getD (idxA q) noWrite).v.eval env =
      limb (L 0) q ^^^ limb (ProverAsm.FieldE.mul (L 0) H) q ∧
    (tGA2.S0.mem.getD (idxA (3 + q)) noWrite).v.eval env =
      limb (ProverAsm.FieldE.mul (L 0) H) q := by
  intro q hq
  interval_cases q <;> refine ⟨?_, ?_⟩ <;> (rw [limb_mul]; tail_algA ha [tGA2.S0])

set_option maxRecDepth 8000 in
/-- **Two entries' stores.** -/
theorem storeB_eval (ha : TAtoms env H L 2) : ∀ e < 2, ∀ q < 3,
    (tGB4.S0.mem.getD (idxB (3 * e + q)) noWrite).v.eval env =
      limb (L e) q ^^^ limb (ProverAsm.FieldE.mul (L e) H) q ∧
    (tGB4.S0.mem.getD (idxB (6 + 3 * e + q)) noWrite).v.eval env =
      limb (ProverAsm.FieldE.mul (L e) H) q := by
  intro e he q hq
  interval_cases e <;> interval_cases q <;> refine ⟨?_, ?_⟩ <;>
    (rw [limb_mul]; tail_algB ha [tGB4.S0])

end

end ProverX64V3Clmul.Mle.FillDbl
