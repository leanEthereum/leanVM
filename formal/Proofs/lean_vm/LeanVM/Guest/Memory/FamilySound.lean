/-
  LeanVM.Guest.Memory.FamilySound

  A family whose ranges pass covers the guest's core IR, and its checks give a checked program:
  every coordinate of a vector family (`checked_of_chkV`), and a scalar one (`checked_of_chkS`).
-/

module

public import LeanVM.Guest.Memory.Family
import LeanVM.Guest.Memory.CalleeIdx
public import LeanVM.Core.Memory.StaticVecSound
public import LeanVM.Guest.Memory.GuestIdx
public import LeanVM.Core.Memory.Size
public import LeanVM.Core.Memory.StaticSound

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core LeanVM.Guest

@[expose] public section

theorem lookV_ok (cert : ℕ → CertV) (i : ℕ) :
    LookOk (fun g => (lookV cert g).proj i) (fun g => (cert (coreIdx g)).proj i) := fun _ _ ↦ rfl

theorem lookS_ok (cert : ℕ → Cert) : LookOk (lookS cert) fun g => cert (coreIdx g) := fun _ _ ↦ rfl

theorem omLookS_ok {om : ℕ → ℕ} {ω : FnId → ℕ}
    (hω : ∀ j (hj : j < coreProgram.length), ω coreProgram[j].id = om j) (j : ℕ) :
    WlOk (omLookS om j) ω := by
  intro g n hg
  unfold omLookS at hg
  rcases hk : calleeIdx j g with _ | k
  · rw [hk] at hg; cases hg
  · rw [hk, Option.map_some, Option.some.injEq] at hg
    have hs := calleeIdx_spec hk
    rcases hj : coreProgram[k]? with _ | fn
    · rw [hj] at hs; cases hs
    · rw [hj, Option.map_some, Option.some.injEq] at hs
      obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hj
      rw [← hs, ← hfn, hω k hlt, hg]

/-! ## Checked families -/

/-- **Coordinate `i` of a vector family whose ranges pass checks**, at frame weights `ω` agreeing
with the family's on the functions it certifies. -/
theorem checked_of_chkV {cert : ℕ → CertV} {om : ℕ → Vec}
    (h : RangeOk (chkV cert om) 0 coreProgram.length) (i : ℕ) {ω : FnId → ℕ}
    (hω : ∀ j (hj : j < coreProgram.length), cert j ≠ .none → ω coreProgram[j].id = (om j).getD i 0) :
    Checked coreProgram false (fun g => (cert (coreIdx g)).proj i) ω := by
  intro fn hfn _
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfn
  refine ⟨fun g => (lookV cert g).proj i, fun _ => none, lookV_ok cert i,
    fun _ _ h => by simp at h, ?_⟩
  dsimp only
  rw [coreIdx_getElem hj]
  by_cases hn : cert j = .none
  · rw [hn]; rfl
  · rw [hω j hj hn]
    exact chkFnV_proj i (RangeOk.all h hj) _

/-- **A scalar family whose ranges pass checks**, at frame weights `ω` agreeing with the
family's. -/
theorem checked_of_chkS {α : Bool} {cert : ℕ → Cert} {om : ℕ → ℕ}
    (h : RangeOk (chkS α cert om) 0 coreProgram.length) {ω : FnId → ℕ}
    (hω : ∀ j (hj : j < coreProgram.length), ω coreProgram[j].id = om j) :
    Checked coreProgram α (fun g => cert (coreIdx g)) ω := by
  intro fn hfn _
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfn
  refine ⟨lookS cert, omLookS om j, lookS_ok cert, omLookS_ok hω j, ?_⟩
  dsimp only
  rw [coreIdx_getElem hj, hω j hj]
  exact RangeOk.all h hj

end
end LeanVM.Guest.Memory
