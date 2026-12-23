/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorRet

  The cursors the stream's readers return: `pcs_fold_rounds` past its rounds' words,
  `opening_message` past its message and its nonce.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRounds
public import LeanVM.Guest.B1.Fs.MessageComplete
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.Ring

/-!
# Returned cursors

A level of the leanPCS opening passes its stream cursor to `pcs_fold_rounds__L{bits}` and, at the
final level, to `opening_message__L{2^yr}_L1`, and goes on from the cursor each returns. What they
return is read off their relations, with no hypothesis on the memory:

* `fold_cursor`: `pcs_fold_rounds__L{bits}` on the cursor `cur` and `rounds_g` returns
  `cur · rounds_g^2`, or `cur · rounds_g^3` where the level grinds (its template,
  `foldRoundsTable_ok`);
* `message_cursor`: `opening_message__L{n}_L{nonce}` returns `cur · g^(n + nonce)`
  (`opening_message_holds`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams)

public section

/-- The fold rounds' specializations in order: entry `j` grinds `j` bits. -/
theorem foldTable_idx : ∀ j (hj : j < foldRoundsTable.length), foldRoundsTable[j].1 = j := by decide

/-- **`pcs_fold_rounds__L{bits}` returns the cursor past its rounds' words**: two a round, three
where the level grinds. -/
theorem fold_cursor {e : ℕ × FnId × FnId} (he : e ∈ foldRoundsTable) {rd : Reader}
    {a0 a1 a2 a3 a4 a5 : E} {rets : List E}
    (h : coreProgram.Rel rd e.2.1 [a0, a1, a2, a3, a4, a5] rets) :
    ∃ r0 r2, rets = [r0, a1 * a5 ^ (if e.1 = 0 then 2 else 3), r2] := by
  obtain ⟨⟨fn, hfind, hps, hbody⟩, -⟩ := foldRoundsTable_ok e he
  obtain ⟨bits, name, loop⟩ := e
  dsimp only at hbody hfind h ⊢
  obtain ⟨σ, hargs, hbd⟩ := (rel_iff_fnSem hfind _ _).mp h
  obtain ⟨-, rfl, -, -, -, rfl⟩ : σ (.n 0) = a0 ∧ σ (.n 1) = a1 ∧ σ (.n 2) = a2 ∧
      σ (.n 3) = a3 ∧ σ (.n 4) = a4 ∧ σ (.n 5) = a5 := by
    simpa [hps, osParams, List.range_succ] using hargs
  rw [hbody, foldRoundsBody, holdsList_append] at hbd
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil,
    true_and] at hbd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hend⟩ := hbd
  by_cases hb0 : bits = 0
  · rw [ite_eq_left hb0] at hend
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hend
    obtain ⟨e15, e16, -, e18, -, rfl⟩ := hend
    refine ⟨σ (.n 17), σ (.n 19), ?_⟩
    rw [e18, e16, e15, ite_eq_left hb0, pow_two]
  · rw [ite_eq_right hb0] at hend
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hend
    obtain ⟨e15, e16, e17, -, e19, -, rfl⟩ := hend
    refine ⟨σ (.n 18), σ (.n 20), ?_⟩
    rw [e19, e17, e16, e15, ite_eq_right hb0,
      show σ (.n 5) ^ 3 = σ (.n 5) * σ (.n 5) * σ (.n 5) by ring]

/-- **`opening_message__L{n}_L{nonce}` returns the cursor past its message and its nonce.** -/
theorem message_cursor {p : ℕ × ℕ} (hp : p ∈ omDeployed) {rd : Reader} {a0 a1 a2 : E}
    {rets : List E} (h : coreProgram.Rel rd (omName p) [a0, a1, a2] rets) :
    ∃ r0 r1 r2, rets = [r0, r1, r2, a1 * gen ^ (p.1 + p.2)] := by
  obtain ⟨xs, -, -, -, nn, -, ws, -, q, -, rfl⟩ := (opening_message_holds p hp rd _ _).mp h
  exact ⟨_, _, _, rfl⟩

end

end LeanVM.Guest.B1.Pcs
