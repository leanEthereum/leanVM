/-
  LeanVM.Guest.CoreMode.Fn.pcs_path.SemShake

  The semantic contracts' obligations (`CoreMode.SemF`) of `shake_window` and `shake_part`.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.B1.Pcs.ShakeT
import LeanVM.Guest.B1.Pcs.Shake
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemL0

/-!
# `shake_window` and `shake_part`: the siblings behind the run

The body is atoms then `ret` (`B1.Pcs.shakeLevelsT k levels`), so it has no calls. Its contract
(`shakeSem levels`) has no entry set, and a return set the three cells of each level's sibling
behind the returned run pointer. The returned value is a copy of the run's address, the value of the
body's `frameAddr`, and cell `PCS_BLK·r + PCS_SIB + j` of the run is the value `shC k r + j`, a
destination of level `r`'s `pcs_siblings` hint: frame run cells guaranteed at return (`FAW`,
`faNeed`).

* `shRunCell_sib`, `shRun_sib`: the run's cells of a level's sibling.
* `shake_semF`: the obligations of core data whose body is the template, of at most six levels, on a
  path whose events hold.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_path

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (AllAtoms)
open LeanVM.Guest.B1.Pcs
open LeanVM.Guest.CoreMode.Own.opening_queries (atom_of_mem_flatMap)

public section

/-- Cell `j < 3` of level `r`'s sibling in the run: the level's value `shC k r + j`. -/
theorem shRunCell_sib {k levels r j : ℕ} (hr : r < levels) (hj : j < 3) :
    shRunCell k levels (20 * r + 13 + j) = .n (shC k r + j) := by
  have h1 : (20 * r + 13 + j) / 20 = r := by omega
  have h2 : (20 * r + 13 + j) % 20 = 13 + j := by omega
  unfold shRunCell
  simp only [h1, h2]
  rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (Or.inl (by omega)),
    Nat.add_sub_cancel_left]

/-- The run holds that cell, at six levels or fewer. -/
theorem shRun_sib {k levels r j : ℕ} (hl : levels ≤ 6) (hr : r < levels) (hj : j < 3) :
    (shRun k levels)[20 * r + 13 + j]? = some (.n (shC k r + j)) := by
  have hi : 20 * r + 13 + j < 133 := by omega
  simp only [shRun, List.getElem?_map, List.getElem?_range hi, Option.map_some, shRunCell_sib hr hj]

/-- Level `r`'s hint of its sibling's three cells is a statement of the body. -/
theorem mem_shakeLevelsA_hint {k levels r : ℕ} (hr : r < levels) :
    Stmt.atom
    (.hint (.witness "pcs_siblings" (.stack [.n (shC k r), .n (shC k r + 1), .n (shC k r + 2)]))) ∈
      shakeLevelsA k levels :=
  mem_shakeLevelsA_level hr (mem_shLevelT_prep (by simp [shPrepT]))

/-- The run's address is a statement of the body. -/
theorem mem_shakeLevelsA_addr (k levels : ℕ) :
    Stmt.atom (.frameAddr (.n (shA k levels)) (shRun k levels)) ∈ shakeLevelsA k levels := by
  unfold shakeLevelsA
  exact List.mem_append_right _ List.mem_cons_self

/-- The copy of the run's address into the returned value is a statement of the body. -/
theorem mem_shakeLevelsA_copy (k levels : ℕ) :
    Stmt.atom (.copy (.n (shRet k levels)) (.n (shA k levels))) ∈ shakeLevelsA k levels := by
  unfold shakeLevelsA
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **`shake_window`'s and `shake_part`'s obligations** at core data whose body is the template of
`levels ≤ 6` levels, whose contract is `shakeSem levels`, whose frame run cells are guaranteed at
return (`faNeed`), on a path whose events hold: the return set is the levels' sibling cells, cells
of the frame run whose address is returned, each defined by its level's `pcs_siblings` hint. -/
theorem shake_semF {rd : Reader} {Cf : CFun} {σ : Val} {k levels : ℕ} (hl : levels ≤ 6)
    (hbody : Cf.fn.body = shakeLevelsT k levels) (hpar : Cf.fn.params = shakeParams)
    (hsm : Cf.sm Cf.fn.id = some (shakeSem levels)) (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hfa : faNeed Cf = true)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hat : AllAtoms (shakeLevelsA k levels) := shakeLevelsA_atoms k levels
  have hw := opening_queries.walk_atoms_ret σ hat [.n (shRet k levels)]
  rw [show shakeLevelsA k levels ++ [Stmt.ret [.n (shRet k levels)]] =
      shakeLevelsT k levels from rfl, ← hbody] at hw
  have hev : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs →
      es = (shakeLevelsA k levels).flatMap (slEvs σ) ∧ vs = [.n (shRet k levels)] := fun h ↦ by
    rw [hw, Out.ret.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hcall :
      ∀ {es vs g args rets} {pre : List Ev} {es' : List Ev}, walk σ Cf.fn.body = .ret es vs →
      es = pre ++ Ev.call g args rets :: es' → False := fun h he ↦ by
    obtain ⟨a, ha⟩ := atom_of_mem_flatMap hat
      (((hev h).1 ▸ he) ▸ List.mem_append_right _ List.mem_cons_self)
    cases ha
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ _ pre args rets es vs S hwk _ ↦ (hcall hwk rfl).elim
      tail := fun pre args es vs S hwk _ ↦ (hcall hwk rfl).elim
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨by rw [hpar]; rfl, fun es vs hwk ↦ by rw [(hev hwk).2]; rfl⟩
  · rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨rfl, rfl⟩ := hev hwk
    have hcopy : σ (.n (shRet k levels)) = σ (.n (shA k levels)) :=
      hholds _ _ hwk (.atom (.copy (.n (shRet k levels)) (.n (shA k levels))))
        (atom_mem_slEvs (mem_shakeLevelsA_copy k levels))
    rw [hpar] at hy
    obtain ⟨r, hr, j, hj, rfl⟩ := hy
    refine .inr
        (.inr ⟨hfa, .inl ⟨.n (shA k levels), shRun k levels, 20 * r + 13 + j, .n (shC k r + j),
      atom_mem_slEvs (mem_shakeLevelsA_addr k levels), shRun_sib hl hr hj,
      ⟨.hint (.witness "pcs_siblings" (.stack [.n (shC k r), .n (shC k r + 1), .n (shC k r + 2)])),
        atom_mem_slEvs (mem_shakeLevelsA_hint hr), ?_⟩, ?_⟩⟩)
    · show V.n (shC k r + j) ∈ [V.n (shC k r), .n (shC k r + 1), .n (shC k r + 2)]
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl | rfl <;> simp
    · show (σ (.n (shRet k levels))).limb 0 * addressOfIndex (20 * r + 13 + j) =
        (σ (.n (shA k levels))).limb 0 * addressOfIndex (20 * r + 13 + j)
      rw [hcopy]

end

end LeanVM.Guest.CoreMode.Own.pcs_path
