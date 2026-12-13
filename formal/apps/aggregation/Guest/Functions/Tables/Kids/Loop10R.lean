/-
  Guest.Functions.Tables.Kids.Loop10R

  `verify_tables_loop0`'s relation on a memory holding its words and its frames' runs.
-/

module

public import Guest.Functions.Tables.Kids.Loop10C
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# The rounds loop's relation

`vt_loopRel`: on a memory holding the words iteration `0` reads (`l10Lin`) and, for every iteration `j`, the run
of round `j + 1`'s state at its frame's cell of `.n 35` (frames `fs` apart from `fpL`), `verify_tables_loop0`
entered at `1` relates its arguments to no return. By induction on the iterations left: iteration `k`'s valuation
(`l10_it`) holds its atoms; its self-call is entered iff `k + 1 < n`, on the next iteration's words
(`l10Lin_mem`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (MemL)
open LeanVM.Guest.Functions.VerifySub (ptr loopParams loopBody)
open Common Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Iterations `k ..< n`, `d + 1` of them, relate at depth `d + 1`.** -/
theorem vt_loopRelN {rd : Reader} {S0 : KeccakState} {cl0 : E} {xs : List E} {n : ℕ}
    (hxl : xs.length = 3 * n) (rb bcur bk bp : ℕ) (tabs : E) :
    ∀ (d k : ℕ), k + d + 1 = n → ∀ (a fp : ℕ), MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp) →
      (∀ j, k ≤ j → j < n → ReadsAt rd (ptr (fp + (j - k) * fs fn_idx% «verify_tables_loop0» +
        cert fn_idx% «verify_tables_loop0» (.n 35))) (cellsList (zcRec S0 cl0 xs (j + 1)).1)) →
      coreProgram.relN rd (d + 1) fn_idx% «verify_tables_loop0» [gen ^ k, gen ^ n, ptr rb, tabs, ptr bk, ptr bp] [] := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro k hkd a fp hL hR
    have hk : k < n := by omega
    have hR0 := hR k le_rfl hk
    rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hR0
    obtain ⟨σ, hpar, hA, h66, h68, -, -⟩ := l10_it (fs := fs) (cert := cert) (bcur := bcur) (tabs := tabs) hxl hk a fp hL hR0
    obtain ⟨fn, hf, hpm, hb⟩ := l10Found
    simp only [Program.relN, Fn.Sem]
    refine ⟨fn, hf, σ, by rw [hpm]; exact hpar, ?_⟩
    rw [hb, l10_body, loopBody, holdsList_append, holdsList_atoms l10_atoms]
    refine ⟨hA, ?_⟩
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_nil, and_true]
    refine ⟨by rw [h66, ← pow_succ]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _), fun hne ↦ ?_⟩
  · exfalso
    apply hne
    rw [h66, ← pow_succ, show k + 1 = n by omega]
    exact CharTwo.add_self_eq_zero _
  · simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq] at hpar
    obtain ⟨-, p1, p2, p3, p4, p5, -⟩ := hpar
    simp only [List.map_cons, List.map_nil, h68, ← pow_succ, p1, p2, p3, p4, p5]
    refine ih (k + 1) (by omega) _ _ (l10Lin_mem (by omega) hL hR0) fun j hj1 hj2 ↦ ?_
    have := hR j (by omega) hj2
    have e : fp + (j - k) * fs fn_idx% «verify_tables_loop0» = fp + fs fn_idx% «verify_tables_loop0» +
        (j - (k + 1)) * fs fn_idx% «verify_tables_loop0» := by
      rw [show j - k = (j - (k + 1)) + 1 by omega, Nat.succ_mul]
      ring
    rwa [e] at this

/-- **`verify_tables_loop0` entered at `1` relates** on a memory holding iteration `0`'s words and every
iteration's run. -/
theorem vt_loopRel {rd : Reader} {S0 : KeccakState} {cl0 : E} {xs : List E} {n : ℕ} (hxl : xs.length = 3 * n)
    (hn0 : 0 < n) (rb bcur bk bp a fpL : ℕ) (tabs : E)
    (hL : MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp 0 a fpL))
    (hR : ∀ j < n, ReadsAt rd (ptr (fpL + j * fs fn_idx% «verify_tables_loop0» +
      cert fn_idx% «verify_tables_loop0» (.n 35))) (cellsList (zcRec S0 cl0 xs (j + 1)).1)) :
    coreProgram.Rel rd fn_idx% «verify_tables_loop0» [1, gen ^ n, ptr rb, tabs, ptr bk, ptr bp] [] := by
  have h := vt_loopRelN (fs := fs) (cert := cert) (rd := rd) hxl rb bcur bk bp tabs (n - 1) 0 (by omega) a fpL hL
    fun j _ hj ↦ by simpa using hR j hj
  rw [pow_zero] at h
  exact ⟨_, h⟩

end
end LeanVM.Guest.Functions.Tables
