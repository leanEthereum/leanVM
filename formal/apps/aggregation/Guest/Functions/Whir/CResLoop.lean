/-
  Guest.Functions.Whir.CResLoop

  The words a reader holds and `x^resBatch` in order, for the residual loops at their honest arguments.
-/

module

public import Guest.Functions.Whir.CFinRs
public import Guest.Functions.Whir.CLoop
public import Guest.CoreData
public import Guest.Functions.Whir.DataSpec

/-!
# The residual loops' pieces, honestly

`rdMem`: the word a reader holds at a pointer and offset; `osBatchPow_ssaP`: a batches' loop's `x^resBatch` evaluated
in order (`Place/LrLoops.lean`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-- The word a reader holds at `p·g^off` (`0` where it holds none). -/
def rdMem (rd : Reader) (p : E) (off : ℕ) : E := (rd (p.limb 0 * addressOfIndex off)).getD 0

theorem rdMem_of {rd : Reader} {p : E} {off : ℕ} {v : E} (h : LoadHolds rd p off v) :
    rdMem rd p off = v ∧ LoadHolds rd p off (rdMem rd p off) := by
  have e : rdMem rd p off = v := by unfold rdMem; rw [h.2]; rfl
  exact ⟨e, by rw [e]; exact h⟩

/-! ## `x^resBatch`, honestly -/

/-- The square-and-multiply steps from `k` write `k, k + 1, …` in order, ending below. -/
theorem osPowSteps_ssaP (x : ℕ) : ∀ (ds : List Bool) (acc k : ℕ), acc < k → x < k →
    SsaP k (osPowSteps x ds acc k).1 (k + (ds.length + (ds.filter id).length)) ∧
      (osPowSteps x ds acc k).2 < k + (ds.length + (ds.filter id).length)
  | [], _, k, hak, _ => ⟨by simpa [osPowSteps] using (SsaP.nil (w := k)), by simpa [osPowSteps] using hak⟩
  | true :: ds, acc, k, hak, hxk => by
    obtain ⟨h1, h2⟩ := osPowSteps_ssaP x ds (k + 1) (k + 2) (by omega) (by omega)
    have e : k + ((true :: ds).length + ((true :: ds).filter id).length) =
        k + 2 + (ds.length + (ds.filter id).length) := by simp; omega
    rw [e]
    simp only [osPowSteps, ↓reduceIte]
    exact ⟨.mul le_rfl hak hak (.mul le_rfl (by omega) (by omega) h1), h2⟩
  | false :: ds, acc, k, hak, hxk => by
    obtain ⟨h1, h2⟩ := osPowSteps_ssaP x ds k (k + 1) (by omega) (by omega)
    have e : k + ((false :: ds).length + ((false :: ds).filter id).length) =
        k + 1 + (ds.length + (ds.filter id).length) := by simp; omega
    rw [e]
    simp only [osPowSteps, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.mul le_rfl hak hak h1, h2⟩

theorem osPowSteps_loads (x : ℕ) : ∀ (ds : List Bool) (acc k : ℕ),
    loadsOf (osPowSteps x ds acc k).1 = []
  | [], _, _ => rfl
  | true :: ds, acc, k => by simpa [osPowSteps, osMul, loadsOf] using osPowSteps_loads x ds (k + 1) (k + 2)
  | false :: ds, acc, k => by simpa [osPowSteps, osMul, loadsOf] using osPowSteps_loads x ds k (k + 1)

theorem osBatchPow_ssaP (k : ℕ) (hk : 0 < k) :
    SsaP k (osBatchPow k).1 (k + batchLen) ∧ (osBatchPow k).2 < k + batchLen :=
  osPowSteps_ssaP 0 _ 0 k hk hk

theorem osBatchPow_loads (k : ℕ) : loadsOf (osBatchPow k).1 = [] := osPowSteps_loads 0 _ 0 k

end
end LeanVM.Guest.Functions.Whir
