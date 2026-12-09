/-
  LeanVM.Guest.B1.Whir.LevelPositionsKeccak

  `level_positions`' loop's `KECCAK` is exact: one squeeze from the token its row holds.
-/

module

public import LeanVM.Guest.B1.Fs.PermKeccak
public import LeanVM.Guest.B1.Common.PathKeccak
public import LeanVM.Guest.B1.Whir.HelperAll

/-!
# `level_positions`' squeeze

An iteration of `level_positions`' loop (`lpLoopBody`, `sqLoopBody`) loads the token of its row
into `6`, sets the padding run `7`, `8`, `9`, permutes the zero rate into `10`, `11`, `12` (the
challenge, the second cell, the next token), asserts the next row holds `12` and decodes `10`.
Its only `KECCAK` is that permutation and the zeros lead its body (`lp_loops_ok`, one kernel
evaluation over `lpTable`'s templates).

`level_positions_loop_keccakExact`: on a node whose path holds on a reader `rdm` of the memory,
whose loaded token names `S`, whose challenge, second cell and token are those of the squeeze of
`S`, the `KECCAK` is exact on `rd`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-- The loop's permutation: the zero rate from the token `6`, writing `10`, `11`, `12`. -/
def lpPerm : Atom := .keccak ((osMsg [] 8).map V.n) (.n 6) (osRun 10 3) 0 fsFlags

/-- The padding zeros the permutation reads. -/
def lpZeros : List Atom := [.const (.n 8) (word 0 0), .const (.n 9) (word 0 0)]

/-- A loop body whose only `KECCAK` is `lpPerm`, its zeros in its leading run. -/
def lpLoopOk (b : List Stmt) : Bool :=
  onlyKeccak lpPerm b && lpZeros.all fun c ↦ (leadAtoms b).any (atomEqb · c)

/-- **Every `level_positions` loop's template passes `lpLoopOk`.** -/
theorem lp_loops_ok : lpTable.all (fun e ↦ lpLoopOk (lpLoopBody e.2.2.1 e.2.2.2 e.2.1)) = true := by
  decide +kernel

/-- **`level_positions`' loop's `KECCAK` is exact**: on a node whose path holds on a reader `rdm` of
the memory, whose loaded token `6` names `S`, writing the challenge, second cell and token of the
squeeze of `S`. -/
theorem level_positions_loop_keccakExact {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) {fn : Fn}
    (hf : coreProgram.find? e.2.1 = some fn) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState}
    (hS : rd.TokenOf (σ (.n 6)) S) (hch : σ (.n 10) = challengeOf (⟨S, []⟩ : Fs).perm)
    (hpow : σ (.n 11) = powCell (⟨S, []⟩ : Fs).perm) (htok : rd.TokenOf (σ (.n 12)) (⟨S, []⟩ : Fs).perm) :
    KeccakExactAt coreProgram rd e.2.1 σ := by
  obtain ⟨-, fn', hf', -, hb⟩ := lpTable_ok e he
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  have hok := List.all_eq_true.mp lp_loops_ok e he
  rw [← hb] at hok
  simp only [lpLoopOk, Bool.and_eq_true, List.all_eq_true] at hok
  have h8 : σ (.n 8) = 0 :=
    (lead_holds (a := .const (.n 8) (word 0 0)) hw hes (hok.2 _ (by simp [lpZeros]))).trans word_zero
  have h9 : σ (.n 9) = 0 :=
    (lead_holds (a := .const (.n 9) (word 0 0)) hw hes (hok.2 _ (by simp [lpZeros]))).trans word_zero
  have hm : ((osMsg [] 8).map V.n).map σ = permMsgs [] := by
    rw [show osMsg [] 8 = [8, 8, 8, 8, 8, 8, 8, 9, 8] by decide, permMsgs_eq [] (by simp)]
    simp [h8, h9, pendCells]
  unfold KeccakExactAt
  intro a ha
  rw [B1.events_node hf hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  rw [eq_of_onlyKeccak hok.1 (by rw [hw]; exact ha) hk, lpPerm, show osRun 10 3 = [.n 10, .n 11, .n 12] from rfl]
  exact keccakExact_perm (s := ⟨S, []⟩) (by simp) hm hS hch hpow htok

end
end LeanVM.Guest.B1.Whir
