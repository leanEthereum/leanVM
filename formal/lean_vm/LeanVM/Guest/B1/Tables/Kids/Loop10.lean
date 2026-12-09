/-
  LeanVM.Guest.B1.Tables.Kids.Loop10

  `verify_tables_loop0` (the table sumcheck's rounds) loads from any region holding the rounds'
  records, the challenges, the running products and the round polynomials at the records' cursors.
-/

module

public import LeanVM.Guest.B1.Tables.Kids.Loop9
public import LeanVM.Guest.B1.Tables.Vt.Loop10
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables_loop0
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# `verify_tables_loop0`, loading from a region

Iteration `k < K` of `verify_tables_loop0` (`x = g^k`, the end `g^K`) reads record `k` at
`rounds·g^(3k)` (its `6` words: the token, the cursor, the claim, the next record's token, cursor and
claim) and the `3` words at its cursor (the round, inlined; not `tabs`), writes the challenge at
`rk·g^k` and the running product at `cprod·g^k` (offsets `0`, `1`). `loop10_relIn`: by induction on
the derivation's depth, every iteration loads from `R` when the runs `rounds` (`3(K+1)`), `rk` (`K`),
`cprod` (`K+1`) lie in `R` and every record's cursor word points at `3` words in `R`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `verify_tables_loop0`'s statements before its `ret`. -/
def l10Pre : List Stmt := l10Body.dropLast

theorem l10Body_eq : l10Body = l10Pre ⧺ [.ret []] := by simp [l10Pre, l10Body]

theorem l10_flat : l10Pre.all Stmt.flat = true := by decide +kernel

theorem l10_noDisp : l10Pre.all noDispB = true := by decide +kernel

/-- The pointers `verify_tables_loop0` loads through, and their runs. -/
def l10Tbl : List (ℕ × ℕ) := [(8, 6), (9, 3), (35, 1), (38, 2), (41, 2)]

theorem l10_loads : l10Pre.all (loadsViaB l10Tbl) = true := by decide +kernel

theorem l10_calls : l10Pre.filterMap Main.Stmt.callS =
    [(some (.n 44), fn_idx% «verify_tables_loop0», [.n 46, .n 1, .n 2, .n 3, .n 4, .n 5], [])] := by
  decide +kernel

/-- **`verify_tables_loop0` loads from `R`**, every iteration `k < K`. -/
theorem loop10_relIn {rd : Reader} {R : ℕ → Prop} {K : ℕ}
    {rounds tabs rkb cprod : E} (hr : PtrIn R rounds (3 * (K + 1))) (hc : PtrIn R rkb K)
    (hp : PtrIn R cprod (K + 1))
    (hcur : ∀ k < K, ∀ c, LoadHolds rd (rounds * gen ^ (3 * k)) 1 c → PtrIn R c 3) :
    ∀ d k, k < K →
      coreProgram.relN rd d fn_idx% «verify_tables_loop0» [gen ^ k, gen ^ K, rounds, tabs, rkb, cprod] [] →
      coreProgram.RelIn rd R fn_idx% «verify_tables_loop0» [gen ^ k, gen ^ K, rounds, tabs, rkb, cprod] [] := by
  intro d
  induction d with
  | zero => intro k _ h; exact h.elim
  | succ d ih =>
    intro k hk h
    obtain ⟨fn, hf, hsem⟩ := h
    obtain ⟨fn', hf', hpm, hb⟩ := l10Found
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    refine relIn_of_flat hf (by rw [hb, l10Body_eq]) l10_flat hsem fun σ hpar hh ↦ ?_
    rw [hpm] at hpar
    simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.cons.injEq, and_true] at hpar
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hpar
    rw [hb, l10Body, holdsList_append, holdsList_atoms l10_atoms] at hh
    obtain ⟨hA, hT⟩ := hh
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hT
    obtain ⟨-, hnext, -⟩ := hT
    have A : ∀ a, Stmt.atom a ∈ l10Atoms → a.Holds rd σ := hA
    have m6 := A (.mul (.n 6) (.n 0) (.n 0)) (by simp [l10Atoms])
    have m7 := A (.mul (.n 7) (.n 6) (.n 0)) (by simp [l10Atoms])
    have m8 := A (.mul (.n 8) (.n 2) (.n 7)) (by simp [l10Atoms])
    have l9 := A (.load (.n 9) (.n 8) 1) (by simp [l10Atoms])
    have m35 := A (.mul (.n 35) (.n 4) (.n 0)) (by simp [l10Atoms])
    have m38 := A (.mul (.n 38) (.n 5) (.n 0)) (by simp [l10Atoms])
    have m41 := A (.mul (.n 41) (.n 5) (.n 0)) (by simp [l10Atoms])
    have c42 := A (.const (.n 42) (word 2 0)) (by simp [l10Atoms])
    have m43 := A (.mul (.n 43) (.n 0) (.n 42)) (by simp [l10Atoms])
    have a44 := A (.add (.n 44) (.n 43) (.n 1)) (by simp [l10Atoms])
    have c45 := A (.const (.n 45) (word 2 0)) (by simp [l10Atoms])
    have m46 := A (.mul (.n 46) (.n 0) (.n 45)) (by simp [l10Atoms])
    simp only [Atom.Holds] at m6 m7 m8 l9 m35 m38 m41 c42 m43 a44 c45 m46
    rw [word_gen] at c42 c45
    have e8 : σ (.n 8) = rounds * gen ^ (3 * k) := by
      rw [m8, m7, m6, p0, p2]; ring
    refine ⟨fun s hs ↦ dispOk_of_noDisp (List.all_eq_true.mp l10_noDisp s hs),
      loads_via l10_loads fun pb hpb ↦ ?_, fun c hc' ht ↦ ?_⟩
    · simp only [l10Tbl, List.mem_cons, List.not_mem_nil, or_false] at hpb
      rcases hpb with rfl | rfl | rfl | rfl | rfl
      · rw [e8]; exact ptrIn_mul (ptrIn_mono hr (by omega))
      · exact hcur k hk _ (by rw [← e8]; exact l9)
      · rw [m35, p4, p0]; exact ptrIn_mul (ptrIn_mono hc (by omega))
      · rw [m38, p5, p0]; exact ptrIn_mul (ptrIn_mono hp (by omega))
      · rw [m41, p5, p0]; exact ptrIn_mul (ptrIn_mono hp (by omega))
    · rw [filterMap_callSF l10_noDisp, l10_calls] at hc'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl
      · -- the next iteration
        simp only [Main.mkCall, decide_eq_true_eq] at ht ⊢
        have e25 : σ (.n 46) = gen ^ (k + 1) := by rw [m46, c45, p0, pow_succ]
        have e23 : σ (.n 44) = gen ^ (k + 1) + gen ^ K := by rw [a44, m43, c42, p0, p1, pow_succ]
        have hk1 : k + 1 < K := by
          rcases Nat.lt_or_ge (k + 1) K with h' | h'
          · exact h'
          · exfalso
            apply ht
            rw [e23, show k + 1 = K by omega, e_add_eq_zero_iff]
        have hrel := hnext ht
        simp only [List.map_cons, List.map_nil, e25, p1, p2, p3, p4, p5] at hrel ⊢
        exact ih (k + 1) hk1 hrel

end
end LeanVM.Guest.B1.Tables
