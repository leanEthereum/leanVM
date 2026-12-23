module

public import ProverX64V3Clmul.KeccakGkr.Skip.CofactorExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.CofactorExec
public import ProverAsm.Model.KeccakGkr.Clmul.SkipGroup

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- `R15 + 4 RSI`, `R8 + 8 RSI` and `R15 + RSI`, RSI `64 k` at vector `k`. -/
def fac4S : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .rsi) (.lit 4))
def acc8S : Sym := mkAdd64 (.reg .r8) (mkBin .mul .W64 (.reg .rsi) (.lit 8))
def fac1S : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .rsi) (.lit 1))

/-- At `.LBB236_126`: region 0 the frame's spill slots `RSP .. RSP + 448`, region 1
`factors[20 + 4 k ..]` (256 bytes from `R15 + 4 RSI + 27136`), region 2 the sums of the four
outputs' slots (480 bytes from `R8 + 8 RSI - 448`), region 3 `factors[56 + k]` (64 bytes from
`R15 + RSI + 29440`); the vector registers their atoms. -/
def extS : SState :=
  [RegMm.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm13, .mm15].foldl
    (fun S r ↦ S.setVReg r (atomsL r))
    (initRo [] [448, 256, 480, 64] [] []
      [alignFact 0 32, alignFact 1 32, alignFact 2 32, alignFact 3 32]
      [(.reg .rsp, 0, 0), (fac4S, 1, -27136), (acc8S, 2, 448), (fac1S, 3, -29440)])

end

set_option Elab.async false

sym_part ext := exec b104 extS

@[expose] public section

open ProverAsm.Model.KeccakGkr.Clmul

/-- `wlow`'s four low mixed points of four registers `w 0 .. w 3`. -/
def lowM (w : Nat → Ymm) (l : Nat) : Ymm :=
  if l = 0 then (w 0).xor (w 1) else if l = 1 then (w 2).xor (w 3)
  else if l = 2 then (w 0).xor (w 2) else (w 1).xor (w 3)

/-- A register of the run's entry, by its eight atoms' first four lanes. -/
def regY [Kraken.Labels] (env : Env) (r : RegMm) : Ymm := fun j ↦ lane64 (env.zmms r) j

/-- Four words of region `r` from offset `o`. -/
def memY [Kraken.Labels] (env : Env) (r o : Nat) : Ymm := fun j ↦ env.load r (o + 8 * j) 8

/-- Vector `l` of group `f` (`e[0]`, `e[1]`, `e[2]`, `e[4]`) at the run's entry. -/
def vOf [Kraken.Labels] (env : Env) (f l : Nat) : Ymm :=
  match f, l with
  | 0, 0 => regY env .mm15 | 0, 1 => regY env .mm5 | 0, 2 => regY env .mm11 | 0, _ => regY env .mm0
  | 1, 0 => memY env 0 288 | 1, 1 => regY env .mm10 | 1, 2 => regY env .mm7 | 1, _ => regY env .mm1
  | 2, 0 => memY env 0 192 | 2, 1 => regY env .mm6 | 2, 2 => regY env .mm9 | 2, _ => regY env .mm3
  | _, 0 => memY env 0 320 | _, 1 => memY env 0 32 | _, 2 => memY env 0 384 | _, _ => memY env 0 416

/-- `w[4]`'s three words: YMM2, YMM8, YMM13. -/
def w4Of [Kraken.Labels] (env : Env) (k : Nat) : Ymm :=
  if k = 0 then regY env .mm2 else if k = 1 then regY env .mm8 else regY env .mm13

/-- What the run stores at offset `off` of region `r`: `factors[20 + 4 k + l]` (region 1), the
sums at output `20 + 4 k + l`'s slot after `firstRow` (region 2), `factors[56 + k]` (region 3). -/
def extModel [Kraken.Labels] (env : Env) (r off : Nat) : BitVec 64 :=
  let j : Fin 4 := ⟨off % 32 / 8, by omega⟩
  if r = 1 then lowM (vOf env (2 + off % 64 / 32)) (off / 64) j
  else if r = 2 then
    firstRow (fun _ ↦ w4Of env) (0, fun f ↦ lowM (vOf env f) (off / 128))
      (fun k ↦ memY env 2 (128 * (off / 128) + 32 * k)) (off % 128 / 32) j
  else ((lowM (vOf env (2 + off / 32)) 0).xor (lowM (vOf env (2 + off / 32)) 1)) j

end

public section

/-- Close an equation of `xor`s of atoms and of carry-less products whose operands are `xor`s:
the operands' order by `xor_comm`, then the sums' by `ac_rfl`. -/
macro "xor_close" : tactic => `(tactic| first
  | ac_rfl
  | (simp only [BitVec.xor_comm]; done)
  | (simp only [BitVec.xor_comm]; ac_rfl))

/-- Write `i` of the run, newest first. -/
def extW (i : Nat) : Write := ext.out.mem.getD i noWrite

/-- The region of write `i`: `factors[56 + k]` (`0` to `7`), then per output `l` from `3` down,
its sums (`12` writes) and its factors (`8`), output `0`'s factors split by four frame writes
(`84` to `87`); the rest the frame's. -/
def extRegion (i : Nat) : Nat :=
  if i < 8 then 3 else if i < 84 then (if (i - 8) % 20 < 12 then 2 else 1)
  else if i < 88 then 0 else if i < 92 then 1 else 0

theorem extW_regions : (∀ i < 120, (extW i).r = extRegion i) ∧ ext.out.mem.length = 120 := by
  decide +kernel

open ProverAsm.Model.KeccakGkr.Clmul in
set_option linter.unusedSimpArgs false in
theorem extW_eval0 [Kraken.Labels] (env : Env) : ∀ i, 0 ≤ i → i < 8 →
    (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i h1 h2
  delta extW ext.out
  interval_cases i <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, extModel, lowM, vOf, w4Of, regY, memY, firstRow, Ymm.xor_apply,
      Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.unpacklo, Fin.isValue, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, reduceIte, Nat.reduceEqDiff, Nat.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceAdd, Fin.coe_ofNat_eq_mod]
  all_goals xor_close

open ProverAsm.Model.KeccakGkr.Clmul in
set_option linter.unusedSimpArgs false in
theorem extW_eval1 [Kraken.Labels] (env : Env) : ∀ i, 8 ≤ i → i < 28 →
    (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i h1 h2
  delta extW ext.out
  interval_cases i <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, extModel, lowM, vOf, w4Of, regY, memY, firstRow, Ymm.xor_apply,
      Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.unpacklo, Fin.isValue, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, reduceIte, Nat.reduceEqDiff, Nat.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceAdd, Fin.coe_ofNat_eq_mod]
  all_goals xor_close

open ProverAsm.Model.KeccakGkr.Clmul in
set_option linter.unusedSimpArgs false in
theorem extW_eval2 [Kraken.Labels] (env : Env) : ∀ i, 28 ≤ i → i < 48 →
    (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i h1 h2
  delta extW ext.out
  interval_cases i <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, extModel, lowM, vOf, w4Of, regY, memY, firstRow, Ymm.xor_apply,
      Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.unpacklo, Fin.isValue, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, reduceIte, Nat.reduceEqDiff, Nat.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceAdd, Fin.coe_ofNat_eq_mod]
  all_goals xor_close

open ProverAsm.Model.KeccakGkr.Clmul in
set_option linter.unusedSimpArgs false in
theorem extW_eval3 [Kraken.Labels] (env : Env) : ∀ i, 48 ≤ i → i < 68 →
    (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i h1 h2
  delta extW ext.out
  interval_cases i <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, extModel, lowM, vOf, w4Of, regY, memY, firstRow, Ymm.xor_apply,
      Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.unpacklo, Fin.isValue, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, reduceIte, Nat.reduceEqDiff, Nat.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceAdd, Fin.coe_ofNat_eq_mod]
  all_goals xor_close

open ProverAsm.Model.KeccakGkr.Clmul in
set_option linter.unusedSimpArgs false in
theorem extW_eval4 [Kraken.Labels] (env : Env) : ∀ i, 68 ≤ i → i < 76 →
    (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i h1 h2
  delta extW ext.out
  interval_cases i <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, extModel, lowM, vOf, w4Of, regY, memY, firstRow, Ymm.xor_apply,
      Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.unpacklo, Fin.isValue, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, reduceIte, Nat.reduceEqDiff, Nat.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceAdd, Fin.coe_ofNat_eq_mod]
  all_goals xor_close

open ProverAsm.Model.KeccakGkr.Clmul in
set_option linter.unusedSimpArgs false in
theorem extW_eval6 [Kraken.Labels] (env : Env) : ∀ i, 76 ≤ i → i < 84 →
    (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i h1 h2
  delta extW ext.out
  interval_cases i <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, extModel, lowM, vOf, w4Of, regY, memY, firstRow, Ymm.xor_apply,
      Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.unpacklo, Fin.isValue, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, reduceIte, Nat.reduceEqDiff, Nat.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceAdd, Fin.coe_ofNat_eq_mod]
  all_goals xor_close

open ProverAsm.Model.KeccakGkr.Clmul in
set_option linter.unusedSimpArgs false in
theorem extW_eval5 [Kraken.Labels] (env : Env) : ∀ i, 88 ≤ i → i < 92 →
    (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i h1 h2
  delta extW ext.out
  interval_cases i <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, extModel, lowM, vOf, w4Of, regY, memY, firstRow, Ymm.xor_apply,
      Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.unpacklo, Fin.isValue, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, reduceIte, Nat.reduceEqDiff, Nat.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceAdd, Fin.coe_ofNat_eq_mod]
  all_goals xor_close

/-- **The run's stores out of the frame are the model's** (`extModel`). -/
theorem ext_eval [Kraken.Labels] (env : Env) :
    ∀ i < 92, (i < 84 ∨ 88 ≤ i) → (extW i).v.eval env = extModel env (extW i).r (extW i).off := by
  intro i hi hi'
  by_cases h0 : i < 8
  · exact extW_eval0 env i (by omega) h0
  by_cases h1 : i < 28
  · exact extW_eval1 env i (by omega) h1
  by_cases h2 : i < 48
  · exact extW_eval2 env i (by omega) h2
  by_cases h3 : i < 68
  · exact extW_eval3 env i (by omega) h3
  by_cases h4 : i < 76
  · exact extW_eval4 env i (by omega) h4
  by_cases h6 : i < 84
  · exact extW_eval6 env i (by omega) h6
  · exact extW_eval5 env i (by omega) hi

end

end ProverX64V3Clmul.KeccakGkr.Skip
