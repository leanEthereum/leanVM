/-
  LeanVM.Guest.B1.Whir.LevelPositionsKNode

  `level_positions`' nodes at every re-choice of their tokens and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Whir.LevelPositionsKeccak
public import LeanVM.Guest.B1.Common.KNodeStraight

/-!
# `level_positions`, `KNode`

An iteration of the loop (`lpLoopBody`) loads its row's token into `6` and permutes it into `10`, `11`, `12` (the
next token), in its leading run of atoms (`lp_lead`). Its decoration (`lpSp S`): the loaded token the row's state `S`,
`12` the permutation's. Its `KECCAK` reads, besides the tokens, the challenge and second cell (`LpD`), data values in
its body, which a re-choice keeps: `lp_loop_knode`. `level_positions` itself has no `KECCAK` (`lp_knode`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-- **An iteration's decoration** from its row's state `S`: the permutation's token `12` its output, every other
token `S`. -/
def lpSp (S : KeccakState) (v : V) : KeccakState := if v.idx = 12 then (⟨S, []⟩ : Fs).perm else S

/-- An iteration's data: its challenge and second cell those of the squeeze of `S`. -/
def LpD (S : KeccakState) (σ : Val) : Prop :=
  σ (.n 10) = challengeOf (⟨S, []⟩ : Fs).perm ∧ σ (.n 11) = powCell (⟨S, []⟩ : Fs).perm

/-- The loop's permutation leads its body, which names its challenge and second cell. -/
theorem lp_lead : lpTable.all (fun e ↦ (leadAtoms (lpLoopBody e.2.2.1 e.2.2.2 e.2.1)).contains lpPerm &&
    (Stmt.usesList (lpLoopBody e.2.2.1 e.2.2.2 e.2.1)).contains (.n 10) &&
    (Stmt.usesList (lpLoopBody e.2.2.1 e.2.2.2 e.2.1)).contains (.n 11)) = true := by
  decide +kernel

theorem lp_not_free : ∀ e ∈ lpTable, e.2.1 ∉ freeFns ∧ e.1 ∉ keccakFns := by decide +kernel

/-- **An iteration of `level_positions`' loop is `KNode`** on its decoration from its row's state `S`, its
challenge and second cell the squeeze's. -/
theorem lp_loop_knode {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) {tk : FnId → V → Bool} {σ : Val}
    {S : KeccakState} (hk : tk e.2.1 (.n 10) = false ∧ tk e.2.1 (.n 11) = false)
    (ht : tk e.2.1 (.n 6) = true ∧ tk e.2.1 (.n 12) = true) (hD : LpD S σ) :
    KNode coreProgram tk e.2.1 σ (lpSp S) [] := by
  obtain ⟨-, fn0, hf0, -, hb0⟩ := lpTable_ok e he
  have hok := List.all_eq_true.mp lp_lead e he
  rw [← hb0] at hok
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hok
  obtain ⟨⟨hlead, h10⟩, h11⟩ := hok
  refine KNode.of_exactAt (lp_not_free e he).1 (LpD S) hD (fun σ' hσ hd => ?_)
    fun σ' rdm rd fn es vs hf hw hes hd hnm => ?_
  · unfold LpD at hd ⊢
    rw [hσ _ hk.1 (not_mem_temps_of_uses hf0 h10), hσ _ hk.2 (not_mem_temps_of_uses hf0 h11)]
    exact hd
  rw [hf0] at hf
  cases hf
  have hm : Ev.atom lpPerm ∈ es := by
    have := leadAtoms_mem (σ := σ') (by rw [hw]; simp) lpPerm hlead
    rwa [hw] at this
  have hu : ∀ v ∈ atomUses lpPerm, tk e.2.1 v = true → rd.TokenOf (σ' v) (lpSp S v) :=
    fun v hv hv' => hnm v hv' (Or.inr ⟨_, hm, hv⟩)
  have h6 := hu (.n 6) (by decide) ht.1
  have h12 := hu (.n 12) (by decide) ht.2
  rw [lpSp, ite_eq_right (by decide)] at h6
  rw [lpSp, ite_eq_left rfl] at h12
  exact level_positions_loop_keccakExact he hf0 hw hes h6 hd.1 hd.2 h12

/-- **`level_positions` is `KNode`**, on any decoration: it has no `KECCAK`. -/
theorem lp_knode {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) {tk : FnId → V → Bool} {σ : Val}
    {sp : V → KeccakState} : KNode coreProgram tk e.1 σ sp [] :=
  KNode.of_free (lp_not_free e he).2

end
end LeanVM.Guest.B1.Whir
