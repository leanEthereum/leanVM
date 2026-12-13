/-
  Guest.Functions.Tables.Kids.Loop10

  `verify_tables_loop0` (the table sumcheck's rounds) loads from any region holding the rounds'
  records, the challenges, the running products and the round polynomials at the records' cursors.
-/

module

public import Guest.Functions.Tables.Kids.Loop9
public import Guest.Functions.Tables.VerifyTables.Loop10
public import Guest.Data.NameStrings
import Guest.ValRef
import Guest.Data.ValNames.verify_tables_loop0
import Guest.StmtsAppend
import Guest.Value.FieldBits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# `verify_tables_loop0`, loading from a region

Iteration `k < K` of `verify_tables_loop0` (`x = g^k`, the end `g^K`) reads record `k` at
`rounds·g^(3k)` (its `6` words: the state pointer, the cursor, the claim, the next record's pointer, cursor and
claim), the `3` words at its cursor and the state's capacity cells at its pointer (offsets `8 ..< 13`), writes the
challenge at `rk·g^k` and the running product at `cprod·g^k` (offsets `0`, `1`). `loop10_relIn`: by induction on
the derivation's depth, every iteration loads from `R` when the runs `rounds` (`3(K+1)`), `rk` (`K`), `cprod`
(`K+1`) lie in `R` and every record's pointer word points at `13` words in `R` and its cursor word at `3`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open Common.Parameters (gen)

@[expose] public section

/-- `verify_tables_loop0`'s statements before its `ret`. -/
def l10Pre : List Stmt := l10Body.dropLast

theorem l10Body_eq : l10Body = l10Pre ⧺ [.ret []] := by simp [l10Pre, l10Body]

theorem l10_flat : l10Pre.all Stmt.flat = true := by decide +kernel

theorem l10_noDisp : l10Pre.all noDispB = true := by decide +kernel

/-- The pointers `verify_tables_loop0` loads through, and their runs. -/
def l10Tbl : List (ℕ × ℕ) := [(8, 6), (9, 3), (11, 13), (57, 1), (60, 2), (63, 2)]

theorem l10_loads : l10Pre.all (loadsViaB l10Tbl) = true := by decide +kernel

theorem l10_calls : l10Pre.filterMap Main.Stmt.callS =
    [(some (.n 66), fn_idx% «verify_tables_loop0», [.n 68, .n 1, .n 2, .n 3, .n 4, .n 5], [])] := by
  decide +kernel

/-- **`verify_tables_loop0` loads from `R`**, every iteration `k < K`. -/
theorem loop10_relIn {rd : Reader} {R : ℕ → Prop} {K : ℕ}
    {rounds tabs rkb cprod : E} (hr : PtrIn R rounds (3 * (K + 1))) (hc : PtrIn R rkb K)
    (hp : PtrIn R cprod (K + 1))
    (hst : ∀ k < K, ∀ c, LoadHolds rd (rounds * gen ^ (3 * k)) 0 c → PtrIn R c 13)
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
    have l11 := A (.load (.n 11) (.n 8) 0) (by simp [l10Atoms])
    have m57 := A (.mul (.n 57) (.n 4) (.n 0)) (by simp [l10Atoms])
    have m60 := A (.mul (.n 60) (.n 5) (.n 0)) (by simp [l10Atoms])
    have m63 := A (.mul (.n 63) (.n 5) (.n 0)) (by simp [l10Atoms])
    have c64 := A (.const (.n 64) (word 2 0)) (by simp [l10Atoms])
    have m65 := A (.mul (.n 65) (.n 0) (.n 64)) (by simp [l10Atoms])
    have a66 := A (.add (.n 66) (.n 65) (.n 1)) (by simp [l10Atoms])
    have c67 := A (.const (.n 67) (word 2 0)) (by simp [l10Atoms])
    have m68 := A (.mul (.n 68) (.n 0) (.n 67)) (by simp [l10Atoms])
    simp only [Atom.Holds] at m6 m7 m8 l9 l11 m57 m60 m63 c64 m65 a66 c67 m68
    rw [word_gen] at c64 c67
    have e8 : σ (.n 8) = rounds * gen ^ (3 * k) := by
      rw [m8, m7, m6, p0, p2]; ring
    refine ⟨fun s hs ↦ dispOk_of_noDisp (List.all_eq_true.mp l10_noDisp s hs),
      loads_via l10_loads fun pb hpb ↦ ?_, fun c hc' ht ↦ ?_⟩
    · simp only [l10Tbl, List.mem_cons, List.not_mem_nil, or_false] at hpb
      rcases hpb with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e8]; exact ptrIn_mul (ptrIn_mono hr (by omega))
      · exact hcur k hk _ (by rw [← e8]; exact l9)
      · exact hst k hk _ (by rw [← e8]; exact l11)
      · rw [m57, p4, p0]; exact ptrIn_mul (ptrIn_mono hc (by omega))
      · rw [m60, p5, p0]; exact ptrIn_mul (ptrIn_mono hp (by omega))
      · rw [m63, p5, p0]; exact ptrIn_mul (ptrIn_mono hp (by omega))
    · rw [filterMap_callSF l10_noDisp, l10_calls] at hc'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl
      · -- the next iteration
        simp only [Main.mkCall, decide_eq_true_eq] at ht ⊢
        have e25 : σ (.n 68) = gen ^ (k + 1) := by rw [m68, c67, p0, pow_succ]
        have e23 : σ (.n 66) = gen ^ (k + 1) + gen ^ K := by rw [a66, m65, c64, p0, p1, pow_succ]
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
end LeanVM.Guest.Functions.Tables
