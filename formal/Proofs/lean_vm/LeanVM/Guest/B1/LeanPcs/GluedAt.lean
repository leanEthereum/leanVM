/-
  LeanVM.Guest.B1.LeanPcs.GluedAt

  `lean_pcs_glued`'s placed lemma in the form of the leanPCS verifier's functions: its shape
  `gluedShp n i`, no pop, exact at every node, within its shape's words.
-/

module

public import LeanVM.Guest.B1.LeanPcs.GluedPlaced
public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.Budget.LeanPcsShape
public import LeanVM.Guest.Count.StaticV
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.Consts

/-!
# `lean_pcs_glued`, placed at its shape

`lean_pcs_glued_placedMQ` gives a node of `gluedKidShps`' leaves within `gluedWords`, the sum of the
function's frame, its buffers and its callees' words, at a count `m + 6` of variables and `Q`
queries. Here it is put at level `i` of an opening of `2^n` words, in the form `PlacedAt`:

* `gluedShp_eq`: `Budget.gluedShp n i` is that node, the count's arms the lists of names
  `lean_pcs_glued`'s dispatches enter;
* `gluedOk_all`: the kernel checks, at every level before the final one of every size, that each
  leaf and loop under `lean_pcs_glued` has a words bound and that `gluedWords` is at most the shape's
  (`gluedOkG`, at the certificates by index);
* **`lean_pcs_glued_placed`**: `PlacedAt «lean_pcs_glued» Lin args (Returns []) (gluedShp n i) []`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The shape -/

theorem vanishArms_eq : leanPcsVanishArms = vanishInvsNames := by decide

theorem residualArms_eq : leanPcsResidualArms = lrNames := by decide

theorem slowArms_eq : leanPcsSlowArms = slowNames := by decide

/-- **`gluedShp n i` is the node of `gluedKidShps`' leaves**, at a level that leaves `m + 6`
variables. -/
theorem gluedShp_eq {n i m : ℕ} (hm : levelVars n i = m + 6) :
    gluedShp n i = .node fn_idx% «lean_pcs_glued» (3 * guest_const% LEAN_PCS_MU_CAP + 1)
      (gluedKidShps m (levelQueries n i)) := by
  have hmm : m + 6 - leanPcsMuMin = m := Nat.add_sub_cancel (n := m) (m := 6)
  simp only [gluedShp, armShp, gluedKidShps, hm, hmm, vanishArms_eq, residualArms_eq,
    slowArms_eq]

/-! ## The words -/

/-- A shape's words under the certificates `cert` and the frame sizes `fs`, `0` if it has no
bound. -/
def shpWG (cert : FnId → Cert) (fs : FnId → ℕ) (s : Shp) : ℕ := (s.eval true cert fs).getD 0

/-- `gluedWords` under the certificates `cert` and the frame sizes `fs`. -/
def gluedWordsG (cert : FnId → Cert) (fs : FnId → ℕ) (m Q : ℕ) : ℕ :=
  fs fn_idx% «lean_pcs_glued» + 82 +
    (shpWG cert fs (.leaf (vanishInvsNames.getD m 0) []) +
      (fs fn_idx% «lean_pcs_basis_row» + 2 * (m + 6 + 1) +
          (shpWG cert fs (.loop fn_idx% «lean_pcs_basis_row_loop0» 0 (m + 6)) +
            (shpWG cert fs (.leaf fn_idx% «is_zero» []) +
              shpWG cert fs (.loop fn_idx% «lean_pcs_basis_row_loop1» 0 (m + 6)))) +
        (shpWG cert fs (.leaf (lrNames.getD m 0) [(3, Q / leanPcsResBatch), (4, Q % leanPcsResBatch)]) +
          (fs (slowNames.getD m 0) +
              shpWG cert fs
                (.leaf (lrsNames.getD m 0) [(5, Q / leanPcsResBatch), (6, Q % leanPcsResBatch)]) +
            shpWG cert fs (.leaf fn_idx% «eq_prefix_chain» [])))))

theorem gluedWords_eq (m Q : ℕ) : gluedWords m Q = gluedWordsG wcertOf Deployed.fs m Q := rfl

/-- **Level `i` of `2^n` words is counted**: every leaf and loop under `lean_pcs_glued` has a words
bound, and the function's words are at most its shape's. -/
def gluedOkG (cert : FnId → Cert) (fs : FnId → ℕ) (n i : ℕ) : Bool :=
  (gluedLeaves (levelVars n i - leanPcsMuMin) (levelQueries n i)).all
      (fun s ↦ (s.eval true cert fs).isSome) &&
    match (gluedShp n i).eval true cert fs with
    | some v => Nat.ble (gluedWordsG cert fs (levelVars n i - leanPcsMuMin) (levelQueries n i)) v
    | none => false

/-- **Every level before the final one of every size is counted**, at the certificates and the
frame sizes by index. -/
theorem gluedOk_all : sizes.all (fun n ↦
    (List.range (levelCount n - 1)).all fun i ↦ gluedOkG wcertFast fsFast n i) = true := by
  decide +kernel

theorem gluedOk {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n) :
    gluedOkG wcertOf Deployed.fs n i = true := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp gluedOk_all n (mem_sizes h16 h32)) i
    (List.mem_range.mpr (by omega))
  rw [wcertFast_eq, fsFast_eq] at h
  exact h

/-! ## The placed lemma -/

/-- **`lean_pcs_glued(lv, ls, pts, pts1, acc)` is complete, placed, at level `i` of an opening of `2^n`
words**, `16 ≤ n ≤ 32`, before the final level: on a layout holding the level's glued cells (the
pointer to its queries, `λ`, its inverse, the scale `λ² λ^Q` and the pointer to its out-of-domain
point), its counts' cells of the shape record, the queries' positions and folds, the out-of-domain
point, the closing point's coordinates `x` after the level's folds, each plus one, and the four
cells of `acc`, the two it writes with the values `GluedOut` states. Its tree has the shape
`gluedShp n i`, pops nothing and is exact at every node, within the shape's words. The folds are a
function `fo` of the positions. -/
theorem lean_pcs_glued_placed (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i + 1 < levelCount n) (d : LevelData) (x : List E) {lamInv scale : E}
    (hli : d.lam ≠ 0 → lamInv = d.lam⁻¹) (hs : scale = d.lam * d.lam * d.lam ^ d.queries.length)
    (hzl : d.oodPoint.length = levelVars n i) (hql : d.queries.length = levelQueries n i)
    (hfl : (d.folds i).length = d.queries.length) (hxl : x.length = levelVars n i) {fo : E → E}
    (hfo : ∀ k < levelQueries n i, (d.folds i).getD k 0 = fo (eOfNat (d.queries.getD k 0)))
    {Lin : Layout} {lvE lsE ptsE pts1E accE queriesE oodE : ℕ} {a0 a1 : E}
    (hlv : (lvE + lvQueries, [ptr queriesE, d.lam, lamInv, scale, ptr oodE]) ∈ Lin)
    (hlsq : (lsE + lsQb, [gen ^ (levelQueries n i / leanPcsResBatch),
      gen ^ (levelQueries n i % leanPcsResBatch)]) ∈ Lin)
    (hlsm : (lsE + lsMusel, [gen ^ (levelVars n i - leanPcsMuMin), gen ^ levelVars n i]) ∈ Lin)
    (hq : (queriesE, d.queries.map eOfNat) ∈ Lin) (hf : (queriesE + qFold, d.folds i) ∈ Lin)
    (hood : (oodE, d.oodPoint) ∈ Lin) (hpts : (ptsE, x) ∈ Lin)
    (hpts1 : (pts1E, x.map (1 + ·)) ∈ Lin)
    (hacc : (accE, [a0, a1,
      a0 + d.lam * eqEval d.oodPoint x +
        d.lam * d.lam * inducedWeight (levelVars n i) d.queries
          (powers d.lam d.queries.length) x,
      a1 + d.lam * d.lam * d.batched i * x.prod]) ∈ Lin) :
    PlacedAt cert fn_idx% «lean_pcs_glued» Lin [ptr lvE, ptr lsE, ptr ptsE, ptr pts1E, ptr accE]
      (Returns []) (gluedShp n i) [] := by
  have hrow := levelTables h16 h32 (show i < levelCount n by omega)
  have hQlt := hrow.queries_lt
  have hmu := hrow.vars_bounds
  obtain ⟨hmu6, hmu27⟩ := hmu hi
  have hQ14 := (level_bounds h16 h32 (show i < levelCount n by omega)).1
  obtain ⟨m, hm⟩ : ∃ m, levelVars n i = m + 6 :=
    ⟨levelVars n i - 6, (Nat.sub_add_cancel hmu6).symm⟩
  have hm21 : m < 21 := by
    have : m + 6 < 6 + 21 := hm ▸ hmu27
    omega
  have hmm : m + 6 - leanPcsMuMin = m := Nat.add_sub_cancel (n := m) (m := 6)
  have hok := gluedOk h16 h32 hi
  simp only [gluedOkG, Bool.and_eq_true, List.all_eq_true] at hok
  rw [hm, hmm] at hok hlsm
  rw [hm] at hzl hxl hacc
  obtain ⟨hW, hv⟩ := hok
  rcases hev : (gluedShp n i).eval true wcertOf Deployed.fs with _ | v
  · rw [hev] at hv
    exact absurd hv Bool.false_ne_true
  rw [hev] at hv
  refine ⟨v, hev, ?_⟩
  refine (lean_pcs_glued_placedMQ hR hm21 (le_trans (by decide) hQ14) hQlt d i x hli hs hzl hql hfl hxl
    hfo hlv hlsq hlsm hq hf hood hpts hpts1 hacc hW).mono
    (by rw [gluedWords_eq]; exact Nat.le_of_ble_eq_true hv) fun rd t h ↦ ⟨⟨?_, h.1.2⟩, h.2⟩
  rw [gluedShp_eq hm, Shp.Holds]
  exact h.1.1

end
end LeanVM.Guest.B1.LeanPcs
