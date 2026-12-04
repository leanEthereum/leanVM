/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Model

  **`Bytecode::evaluate`'s partial values** (wave B2): the Model's sums as the loops build them. `psum` is a member's
  positions' sum of low weights after `i` positions, `bvJ` a block's value after `j` members, `accK` the weighted sum
  after `k` blocks; `GoodK` says the positions of the first `k` blocks are in the low table. Each has its step in
  limbs (`Model.limbs` of a sum is the XOR of the limbs, of `mulKE` the two `baseMul`s, of a product `eMul`).

  ## Main definitions

  * `lw`, `hw`, `nZ`, `psum`, `mval`, `bvJ`, `accK`, `GoodK`

  ## Main results

  * `limbs_add`, `psum_zero`, `psum_succ`, `limbs_mval`, `bvJ_zero`, `bvJ_succ`, `bvJ_len`, `accK_zero`,
    `accK_succ`, `evaluate_some`, `lw_length`, `hw_length`, `nZ_eq`, `notFail_of_good`, `fail_of_pos`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs
import Rv64mc.Model.Extra.Transcript
import Rv64mc.Proof.Bytecode.EvaluateW.Model

namespace Rv64mc.ProofF.Bytecode.Evaluate

open LeanVM.Parameters

/-- The low table, `eq_kernel` of the first `lowLog n` coordinates. -/
def lw (pt : List E) : List E := Model.eqKernelRust (pt.take (lowLog pt.length))

/-- The high table, `eq_kernel` of the rest. -/
def hw (pt : List E) : List E := Model.eqKernelRust (pt.drop (lowLog pt.length))

/-- The zip's length, `min(blocks.len, high.len)`. -/
def nZ (bc : Model.BytecodeRust) (pt : List E) : Nat := (bc.blocks.zip (hw pt)).length

/-- **A member's positions' sum after `i` positions.** -/
def psum (l : List E) (ps : List (BitVec 16)) (i : Nat) : E :=
  ((ps.take i).map fun p => l.getD p.toNat 0).foldl (· + ·) 0

/-- **A member's value**: its positions' sum times its word. -/
def mval (l : List E) (mb : BitVec 64 × List (BitVec 16)) : E :=
  Model.mulKE (psum l mb.2 mb.2.length) (BF64.ofBitVec mb.1)

/-- **A block's value after `j` members.** -/
def bvJ (l : List E) (blk : List (BitVec 64 × List (BitVec 16))) (j : Nat) : E :=
  ((blk.take j).map (mval l)).foldl (· + ·) 0

/-- **The weighted sum after `k` blocks.** -/
def accK (bc : Model.BytecodeRust) (pt : List E) (k : Nat) : E :=
  (((bc.blocks.zip (hw pt)).take k).map fun bw => bw.2 * Model.blockValueRust (lw pt) bw.1).foldl (· + ·) 0

/-- **The positions of the first `k` blocks are in the low table.** -/
def GoodK (bc : Model.BytecodeRust) (pt : List E) (k : Nat) : Prop :=
  ∀ k' (h : k' < bc.blocks.length), k' < k → ∀ mb ∈ bc.blocks[k'], ∀ p ∈ mb.2, p.toNat < 2 ^ lowLog pt.length

theorem limbs_add (a b : E) :
    Model.limbs (a + b) = ((Model.limbs a).1 ^^^ (Model.limbs b).1, (Model.limbs a).2 ^^^ (Model.limbs b).2) := by
  rw [← Model.eAdd_eq, Model.eAdd]

/-- A sum's limbs from the left's. -/
theorem foldl_add_limbs (l : List E) (a : E) : l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 + x)]; ring

theorem foldl_snoc (l : List E) (x : E) : (l ++ [x]).foldl (· + ·) 0 = l.foldl (· + ·) 0 + x := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem psum_zero (l : List E) (ps : List (BitVec 16)) : psum l ps 0 = 0 := by simp [psum]

theorem psum_succ (l : List E) {ps : List (BitVec 16)} {i : Nat} (hi : i < ps.length) :
    psum l ps (i + 1) = psum l ps i + l.getD ps[i].toNat 0 := by
  unfold psum
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton, foldl_snoc]

theorem getD_lt {l : List E} {n : Nat} (h : n < l.length) : l.getD n 0 = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem limbs_mval (l : List E) (mb : BitVec 64 × List (BitVec 16)) :
    Model.limbs (mval l mb) = (Model.baseMul (Model.limbs (psum l mb.2 mb.2.length)).1 mb.1,
      Model.baseMul (Model.limbs (psum l mb.2 mb.2.length)).2 mb.1) := by
  rw [mval, Model.mulKE, Model.limbs_ofLimbsW, Model.eMulK]
  rfl

theorem bvJ_zero (l : List E) (blk : List (BitVec 64 × List (BitVec 16))) : bvJ l blk 0 = 0 := by simp [bvJ]

theorem bvJ_succ (l : List E) {blk : List (BitVec 64 × List (BitVec 16))} {j : Nat} (hj : j < blk.length) :
    bvJ l blk (j + 1) = bvJ l blk j + mval l blk[j] := by
  unfold bvJ
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton, foldl_snoc]

theorem bvJ_len (l : List E) (blk : List (BitVec 64 × List (BitVec 16))) :
    bvJ l blk blk.length = Model.blockValueRust l blk := by
  have e : mval l = fun x => Model.mulKE (List.foldl (fun x1 x2 ↦ x1 + x2) 0 (List.map (fun i ↦ l.getD i.toNat 0) x.2))
      (BF64.ofBitVec x.1) := funext fun mb => by rw [mval, psum, List.take_length]
  simp only [bvJ, List.take_length, Model.blockValueRust, e]

theorem accK_zero (bc : Model.BytecodeRust) (pt : List E) : accK bc pt 0 = 0 := by simp [accK]

theorem accK_succ {bc : Model.BytecodeRust} {pt : List E} {k : Nat} (hk : k < nZ bc pt) :
    accK bc pt (k + 1) = accK bc pt k + (hw pt)[k]'(by
      have := hk; unfold nZ at this; rw [List.length_zip] at this; omega) *
      Model.blockValueRust (lw pt) (bc.blocks[k]'(by
      have := hk; unfold nZ at this; rw [List.length_zip] at this; omega)) := by
  have hk' : k < (bc.blocks.zip (hw pt)).length := hk
  unfold accK
  rw [List.take_succ_eq_append_getElem hk', List.map_append, List.map_singleton, foldl_snoc]
  simp only [List.getElem_zip]

theorem lw_length (pt : List E) (h : pt.length < 64) : (lw pt).length = 2 ^ lowLog pt.length := by
  rw [lw, Proof.Bytecode.EvaluateW.length_eqKernelRust, List.length_take]
  unfold lowLog
  congr 1
  simp only [Model.blockLog]
  omega

theorem hw_length (pt : List E) (h : pt.length < 64) : (hw pt).length = 2 ^ (pt.length - lowLog pt.length) := by
  rw [hw, Proof.Bytecode.EvaluateW.length_eqKernelRust, List.length_drop]
  congr 1
  omega

theorem nZ_eq (bc : Model.BytecodeRust) (pt : List E) :
    nZ bc pt = min bc.blocks.length (hw pt).length := by
  rw [nZ, List.length_zip]

/-- **The Model's value** where the size check passes: the weighted sum over the zip. -/
theorem evaluate_some {bc : Model.BytecodeRust} {pt : List E} (h : SizeOk bc pt.length) :
    Model.evaluateRust bc pt = some (accK bc pt (nZ bc pt)) := by
  obtain ⟨h1, h2⟩ := h
  unfold Model.evaluateRust accK nZ
  simp only [h1, h2, and_self, ↓reduceIte, List.take_length, lw, hw, lowLog]

/-- **No panic** once every position of the zip's blocks is in the low table. -/
theorem notFail_of_good {bc : Model.BytecodeRust} {pt : List E} (hs : SizeOk bc pt.length)
    (h : GoodK bc pt (nZ bc pt)) : ¬ EvaluateFail bc pt := by
  rintro ⟨-, blk, hb, mb, hmb, p, hp, hle⟩
  rw [← hw_length pt hs.1] at hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  rw [List.length_take] at hk
  have := h k (by omega) (by rw [nZ_eq]; omega) mb (by simpa using hmb) p hp
  omega

/-- **The panic**: a position of a block the zip reaches outside the low table. -/
theorem fail_of_pos {bc : Model.BytecodeRust} {pt : List E} (hs : SizeOk bc pt.length) {k j i : Nat}
    (hk : k < nZ bc pt) (hkl : k < bc.blocks.length) (hj : j < bc.blocks[k].length)
    (hi : i < bc.blocks[k][j].2.length) (hle : 2 ^ lowLog pt.length ≤ bc.blocks[k][j].2[i].toNat) :
    EvaluateFail bc pt := by
  refine ⟨hs, bc.blocks[k], ?_, _, List.getElem_mem hj, _, List.getElem_mem hi, hle⟩
  rw [← hw_length pt hs.1]
  rw [nZ_eq] at hk
  exact List.mem_iff_getElem.2 ⟨k, by rw [List.length_take]; omega, by simp⟩

end Rv64mc.ProofF.Bytecode.Evaluate
