/-
  LeanVM.Guest.B1.Pcs.LevelCount

  The words of `pcs_level`'s shape and its three frame runs: what its placed lemma takes of the
  deployed frame sizes and certificates.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelKids
public import LeanVM.Guest.B1.Pcs.FinalStatic
public import LeanVM.Guest.Budget.PcsCount
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.GuestConst
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_level__L»
import LeanVM.Guest.Data.Consts
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_level`'s words and frame runs

* `ood_fs_le`, `levelOod_fs_le`: the out-of-domain point's arm's frame is within its leaf's
  words, one kernel check over the arms (`oodOk_all`).
* `levelShp_eval`: the words of `levelShp` are `pcs_level`'s frame, its two buffers and its six
  callees' words; `levelSizes_sum`: the buffers' words are the shape's.
* `levelRuns_fit`, `levelRuns_apart`: the three permutations' runs lie in the frame and apart, from
  the sharing check (`DeployedRuns.fit`, `DeployedRuns.inj`); `levelRuns_within`, `levelRuns_disj`: the same
  of the layout of the three runs.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The out-of-domain point's arm -/

/-- **The out-of-domain point's arm `y` is counted**: its frame is within its leaf's words. -/
def oodOkG (cert : FnId → Cert) (fs : FnId → ℕ) (y : ℕ) : Bool :=
  match (armShp pcsSqueezeArms y []).eval true cert fs with
  | some v => Nat.ble (fs (pcsSqueezeArms.getD y 0)) v
  | none => false

/-- Every arm is counted, at the certificates and the frame sizes by index. -/
theorem oodOk_all : (List.range pcsMus).all (oodOkG wcertFast fsFast) = true := by
  decide +kernel

theorem oodOk {y : ℕ} (hy : y < pcsMus) : oodOkG wcertOf LeanVM.Guest.Deployed.fs y = true := by
  have h := List.all_eq_true.mp oodOk_all y (List.mem_range.mpr hy)
  rw [wcertFast_eq, fsFast_eq] at h
  exact h

/-- **The out-of-domain point's arm's frame is within its leaf's words**, at `mu` variables
left. -/
theorem ood_fs_le {mu : ℕ} (hlo : pcsMuMin ≤ mu) (hhi : mu < pcsMuMin + pcsMus) {v : ℕ}
    (hv : (armShp pcsSqueezeArms (mu - pcsMuMin) []).eval true wcertOf LeanVM.Guest.Deployed.fs =
      some v) :
    LeanVM.Guest.Deployed.fs (spfName mu) ≤ v := by
  have hlt : mu - pcsMuMin < oodArms.length := by
    simp only [oodArms, List.length_map, List.length_range]
    omega
  have ha : pcsSqueezeArms.getD (mu - pcsMuMin) 0 = spfName mu := by
    rw [oodArms_eq', List.getD_eq_getElem _ _ hlt]
    simp only [oodArms, List.getElem_map, List.getElem_range]
    rw [Nat.sub_add_cancel hlo]
  have h := oodOk (y := mu - pcsMuMin) (by omega)
  rw [oodOkG, hv] at h
  rw [← ha]
  exact Nat.le_of_ble_eq_true h

/-- **The out-of-domain point's arm's frame is within its leaf's words**, at level `i` of `2^n`
words, a level before the final one. -/
theorem levelOod_fs_le {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n) {v : ℕ}
    (hv : (armShp pcsSqueezeArms (levelVars n i - pcsMuMin) []).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v) :
    LeanVM.Guest.Deployed.fs (spfName (levelVars n i)) ≤ v := by
  have hmu := (levelTables h16 h32 (show i < levelCount n by omega)).vars_bounds
  obtain ⟨hlo, hhi⟩ := hmu hi
  exact ood_fs_le hlo hhi hv

/-! ## The shape's words -/

/-- `levelShp` is the node of `pcs_level`'s specialization over its six callees' shapes. -/
theorem levelShp_eq (n i : ℕ) :
    levelShp n i = .node (levelFn i)
      (guest_const% PCS_MU_CAP + 4 * guest_const% LIG_POS_CAP) (levelKidShps n i) := rfl

/-- The two buffers' words are the shape's. -/
theorem levelSizes_sum :
    [pcsMuMin + pcsMus, 4 * guest_const% LIG_POS_CAP].sum =
      guest_const% PCS_MU_CAP + 4 * guest_const% LIG_POS_CAP := by decide

/-- **The words of `levelShp`** are `pcs_level`'s frame, its two buffers and its six callees'
words. -/
theorem levelShp_eval {n i v : ℕ}
    (hv : (levelShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    ∃ vs : List ℕ, vs.length = 6 ∧
      (∀ j < 6, ((levelKidShps n i).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs =
        some (vs.getD j 0)) ∧
      v = LeanVM.Guest.Deployed.fs (levelFn i) +
        (guest_const% PCS_MU_CAP + 4 * guest_const% LIG_POS_CAP) + vs.sum := by
  rw [levelShp_eq, Shp.eval] at hv
  cases hm : Shp.evalL true wcertOf LeanVM.Guest.Deployed.fs (levelKidShps n i) with
  | none =>
    rw [hm] at hv
    exact absurd hv (by simp)
  | some m =>
    rw [hm] at hv
    have hvm : v = LeanVM.Guest.Deployed.fs (levelFn i) +
        (guest_const% PCS_MU_CAP + 4 * guest_const% LIG_POS_CAP) + m :=
      (Option.some.inj hv).symm
    rw [levelKidShps] at hm
    obtain ⟨v0, m0, h0, t0, rfl⟩ := Shp.evalL_cons_some hm
    obtain ⟨v1, m1, h1, t1, rfl⟩ := Shp.evalL_cons_some t0
    obtain ⟨v2, m2, h2, t2, rfl⟩ := Shp.evalL_cons_some t1
    obtain ⟨v3, m3, h3, t3, rfl⟩ := Shp.evalL_cons_some t2
    obtain ⟨v4, m4, h4, t4, rfl⟩ := Shp.evalL_cons_some t3
    obtain ⟨v5, m5, h5, t5, rfl⟩ := Shp.evalL_cons_some t4
    obtain rfl : m5 = 0 := (Option.some.inj t5).symm
    refine ⟨[v0, v1, v2, v3, v4, v5], rfl, fun j hj ↦ ?_, by rw [hvm]; simp [List.sum_cons]⟩
    interval_cases j
    exacts [h0, h1, h2, h3, h4, h5]

/-! ## The frame runs -/

/-- The frame pointers a block takes at its top level, each with its run. -/
def addrRuns : List Stmt → List (V × List V)
  | [] => []
  | .atom (.frameAddr p outs) :: ss => (p, outs) :: addrRuns ss
  | _ :: ss => addrRuns ss

theorem mem_of_addrRuns {p : V} {outs : List V} :
    ∀ {ss : List Stmt}, (p, outs) ∈ addrRuns ss → Stmt.atom (.frameAddr p outs) ∈ ss
  | [], h => absurd h (by simp [addrRuns])
  | s :: ss, h => by
    unfold addrRuns at h
    split at h
    · cases h
    · rename_i p' outs' ss' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_addrRuns h)
    · rename_i s' ss' _ heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact List.mem_cons_of_mem _ (mem_of_addrRuns h)

/-- The body's three frame pointers and their runs: the next root's permutation's, the query
grind's and `λ`'s. -/
theorem levelBody_addrRuns (folds : ℕ) (tree : FnId) :
    addrRuns (levelBody folds tree) =
      [(.n (valf% «pcs_level» "sz.ptr"), vRun (valf% «pcs_level» "sz[0]") 13),
        (.n (valf% «pcs_level» "sq.ptr"), vRun (valf% «pcs_level» "sq[0]") 13),
        (.n (valf% «pcs_level» "sl.ptr"), vRun (valf% «pcs_level» "sl[0]") 13)] := rfl

/-- The pointer the body takes to the run from the value `r`, one of its three. -/
def levelRunPtr (r : ℕ) : V :=
  .n (if r = valf% «pcs_level» "sz[0]" then valf% «pcs_level» "sz.ptr"
    else if r = valf% «pcs_level» "sq[0]" then valf% «pcs_level» "sq.ptr"
    else valf% «pcs_level» "sl.ptr")

/-- Each of the three runs is a frame run of `pcs_level`'s body. -/
theorem levelRun_mem (i : ℕ) {fn : Fn} (hb : fn.body = levelBody (levelFold i) (treeFn i))
    {r : ℕ} (hr : r ∈ [valf% «pcs_level» "sz[0]", valf% «pcs_level» "sq[0]",
      valf% «pcs_level» "sl[0]"]) :
    Atom.frameAddr (levelRunPtr r) (.n r :: vRun (r + 1) 12) ∈ blockAtoms fn.body := by
  rw [hb, ← vRun_13]
  refine mem_blockAtoms (mem_of_addrRuns ?_)
  rw [levelBody_addrRuns]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [levelRunPtr]

/-- **The three permutations' runs lie in `pcs_level`'s frame**, thirteen cells each. -/
theorem levelRuns_fit (hR : B1.VerifySub.DeployedRuns cert) (i : ℕ) :
    ∀ r ∈ [valf% «pcs_level» "sz[0]", valf% «pcs_level» "sq[0]",
      valf% «pcs_level» "sl[0]"],
      cert (levelFn i) (.n r) + 13 ≤ LeanVM.Guest.Deployed.fs (levelFn i) := by
  intro r hr
  obtain ⟨fn, hf, -, hb⟩ := levelFn_is i
  have h := hR.fit (levelFn i) fn hf _ _ _ (levelRun_mem i hb hr)
  rw [length_vRun] at h
  exact h

/-- **The three permutations' runs are apart in `pcs_level`'s frame.** -/
theorem levelRuns_apart (hR : B1.VerifySub.DeployedRuns cert) (i : ℕ) :
    ∀ r ∈ [valf% «pcs_level» "sz[0]", valf% «pcs_level» "sq[0]",
      valf% «pcs_level» "sl[0]"],
    ∀ r' ∈ [valf% «pcs_level» "sz[0]", valf% «pcs_level» "sq[0]",
      valf% «pcs_level» "sl[0]"], r ≠ r' →
      cert (levelFn i) (.n r) + 13 ≤ cert (levelFn i) (.n r') ∨
        cert (levelFn i) (.n r') + 13 ≤ cert (levelFn i) (.n r) := by
  intro r hr r' hr' hne
  obtain ⟨fn, hf, -, hb⟩ := levelFn_is i
  have hm := levelRun_mem i hb hr
  have hm' := levelRun_mem i hb hr'
  -- two cells of the two runs that meet hold one value
  have key : ∀ k < 13, ∀ k' < 13,
      cert (levelFn i) (.n r) + k =
        cert (levelFn i) (.n r') + k' → r + k = r' + k' := by
    intro k hk k' hk' hc
    have h := hR.inj (levelFn i) fn hf _ _ _ _ _ _ hm hm' k
      (by simp; omega) k' (by simp; omega) hc
    rw [vRun13_get r k hk, vRun13_get r' k' hk'] at h
    exact congrArg V.idx h
  have hfar : r + 13 ≤ r' ∨ r' + 13 ≤ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
    rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;> omega
  by_contra hcon
  rw [not_or, Nat.not_le, Nat.not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rcases Nat.le_total (cert (levelFn i) (.n r))
      (cert (levelFn i) (.n r')) with h | h
  · have := key (cert (levelFn i) (.n r') -
      cert (levelFn i) (.n r)) (by omega) 0 (by omega) (by omega)
    omega
  · have := key 0 (by omega) (cert (levelFn i) (.n r) -
      cert (levelFn i) (.n r')) (by omega) (by omega)
    omega

/-- **The three runs' layout is in `pcs_level`'s frame**: `λ`'s permutation's, then the next
root's and the query grind's. -/
theorem levelRuns_within (hR : B1.VerifySub.DeployedRuns cert) (i fp : ℕ) {c1 c2 c3 : List E}
    (h1 : c1.length = 13) (h2 : c2.length = 13) (h3 : c3.length = 13) :
    Within ([(levelFsAt cert i fp, c3)] ++
        [(levelRootRunAt cert i fp, c1), (levelQueryRunAt cert i fp, c2)]) fp
      (LeanVM.Guest.Deployed.fs (levelFn i)) := by
  have f1 := levelRuns_fit hR i (valf% «pcs_level» "sz[0]") (by simp)
  have f2 := levelRuns_fit hR i (valf% «pcs_level» "sq[0]") (by simp)
  have f3 := levelRuns_fit hR i (valf% «pcs_level» "sl[0]") (by simp)
  intro q hq
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · simp only [levelFsAt, h3]; omega
  · simp only [levelRootRunAt, h1]; omega
  · simp only [levelQueryRunAt, h2]; omega

/-- **The three runs' layout is disjoint.** -/
theorem levelRuns_disj (hR : B1.VerifySub.DeployedRuns cert) (i fp : ℕ) {c1 c2 c3 : List E}
    (h1 : c1.length = 13) (h2 : c2.length = 13) (h3 : c3.length = 13) :
    DisjL ([(levelFsAt cert i fp, c3)] ++
      [(levelRootRunAt cert i fp, c1), (levelQueryRunAt cert i fp, c2)]) := by
  have a1 := levelRuns_apart hR i (valf% «pcs_level» "sl[0]") (by simp) (valf% «pcs_level» "sz[0]")
    (by simp) (by decide)
  have a2 := levelRuns_apart hR i (valf% «pcs_level» "sl[0]") (by simp) (valf% «pcs_level» "sq[0]")
    (by simp) (by decide)
  have a3 := levelRuns_apart hR i (valf% «pcs_level» "sz[0]") (by simp) (valf% «pcs_level» "sq[0]")
    (by simp) (by decide)
  simp only [DisjL, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
    IsEmpty.forall_iff, implies_true, levelFsAt, levelRootRunAt, levelQueryRunAt, h1, h2, h3]
  omega

end
end LeanVM.Guest.B1.Pcs
