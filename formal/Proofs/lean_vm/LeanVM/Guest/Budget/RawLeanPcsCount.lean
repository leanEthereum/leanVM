/-
  LeanVM.Guest.Budget.RawLeanPcsCount

  `main`'s loops that mark a leanPCS slot (`main_loop5`, `main_loop9`): their trees' instructions, a frame and
  the callee's bound an iteration.
-/

module

public import LeanVM.Guest.B1.Main.SlotLoopAt
public import LeanVM.Guest.B1.Main.WordsDefs
public import LeanVM.Guest.Budget.Chain
public import LeanVM.Guest.Budget.Kids
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The leanPCS slot loops' instructions

The iterations of a loop that marks a leanPCS slot weigh at most its frame's weight and the callee's
bound each (`slot_weight_le`), linear in a count of each iteration when the callee's bound is
(`slot_weight_le_lin`). Their words are `SlotLoop.B_le`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.B1.Main (SlotLoop SlotFrom)

@[expose] public section

/-! ## Sums over the statements -/

/-- A constant and a multiple, summed over iterations. -/
theorem iterSum_affine (a s : ℕ) (cnt : ℕ → ℕ) : ∀ m j,
    iterSum (fun i => a + s * cnt i) j m = a * m + s * iterSum cnt j m
  | 0, _ => by simp [iterSum]
  | m + 1, j => by
    rw [iterSum_succ, iterSum_succ, iterSum_affine a s cnt m (j + 1)]
    ring

/-- The sum over one more iteration, the last one split off. -/
theorem iterSum_succ_last (B : ℕ → ℕ) (c m : ℕ) :
    iterSum B c (m + 1) = iterSum B c m + B (c + m) := by
  simp [iterSum, List.range_succ]

/-- The sum over the iterations from `c` as a sum over a range. -/
theorem iterSum_eq_sum_range (B : ℕ → ℕ) (c : ℕ) :
    ∀ m, iterSum B c m = ∑ i ∈ Finset.range m, B (c + i)
  | 0 => by simp [iterSum]
  | m + 1 => by rw [Finset.sum_range_succ, iterSum_succ_last, iterSum_eq_sum_range B c m]

/-! ## Instructions -/

/-- **A loop's instructions**: the iterations from `j` weigh at most the loop's frame and the callee's bound
`V i` each. -/
theorem slot_weight_le (ω : FnId → ℕ) {L : SlotLoop} {fn : Fn} (hL : L.Is fn) {slot : ℕ → ℕ}
    {Ps : ℕ → Tree → Prop} (V : ℕ → ℕ) (N : ℕ)
    (hV : ∀ j, j < N → ∀ (rd : Reader) (t : Tree) (args rets : List E), Ps j t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → t.weight ω ≤ V j) :
    ∀ m j (rd : Reader) (t : Tree) (args rets : List E), j + m ≤ N → SlotFrom L slot Ps m j t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight ω ≤ iterSum (fun i => ω L.f + V i) j m
  | 0, _, _, _, _, _, _, h, _, _ => h.elim
  | m + 1, j, rd, t, args, rets, hN, h, hv, hb => by
    obtain ⟨σ, bufs, ks, rfl, -, hKT⟩ := h
    have hv' := hv
    obtain ⟨fn', hf, -, es', vs', hw, -, hes, hk⟩ := hv'
    rw [hL.idx, Option.some.injEq] at hf
    subst hf
    rw [B1.Main.SlotLoop.walk_eq hL σ] at hw
    injection hw with he
    subst he
    rw [L.calls_eq σ] at hk
    have hk' := kids_weight_leL ω (L.callList σ) [Ps j, SlotFrom L slot Ps m (j + 1)]
      [V j, iterSum (fun i => ω L.f + V i) (j + 1) m]
      ks hk hb.2 hKT (by simp [SlotLoop.callList]) (by simp [SlotLoop.callList])
      (fun i hi _ _ ht t' rets' hn hv'' hb'' hT' => by
        have hi2 : i < 2 := by simpa [SlotLoop.callList] using hi
        interval_cases i <;>
          simp only [SlotLoop.callList, List.getElem_cons_zero, List.getElem_cons_succ] at ht hn hv'' hT' ⊢
        · exact hV j (by omega) rd t' _ rets' hT' hv'' hb''
        · exact slot_weight_le ω hL V N hV m (j + 1) rd t' _ rets' (by omega) hT' hv'' hb'')
    rw [Tree.weight, iterSum_succ]
    simp only [List.sum_cons, List.sum_nil] at hk'
    omega

/-- **A loop's instructions, linear**: if each callee's tree weighs at most `a + s · cnt j`, the `n` iterations
weigh at most `(ω f + a) · n + s · Σ cnt`. -/
theorem slot_weight_le_lin (ω : FnId → ℕ) {L : SlotLoop} {fn : Fn} (hL : L.Is fn) {slot : ℕ → ℕ}
    {Ps : ℕ → Tree → Prop} (a s : ℕ) (cnt : ℕ → ℕ) (n : ℕ)
    (hV : ∀ j, j < n → ∀ (rd : Reader) (t : Tree) (args rets : List E), Ps j t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → t.weight ω ≤ a + s * cnt j)
    {rd : Reader} {t : Tree} {args rets : List E} (hT : SlotFrom L slot Ps n 0 t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight ω ≤ (ω L.f + a) * n + s * iterSum cnt 0 n := by
  have h := slot_weight_le ω hL (fun j => a + s * cnt j) n hV n 0 rd t args rets (by omega) hT hv hb
  have e : iterSum (fun i => ω L.f + (a + s * cnt i)) 0 n = (ω L.f + a) * n + s * iterSum cnt 0 n := by
    rw [← iterSum_affine (ω L.f + a) s cnt n 0]
    exact congrArg (iterSum · 0 n) (funext fun i => (Nat.add_assoc _ _ _).symm)
  rwa [e] at h

end
end LeanVM.Guest.Budget
