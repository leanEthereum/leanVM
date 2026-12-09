/-
  LeanVM.Guest.B1.Digest.StatementKNode

  `statement_digest`'s node at every re-choice of its token values and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Common.KNodeKeep
public import LeanVM.Guest.B1.Digest.StatementKeccak
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

/-!
# `statement_digest`, `KNode`

Its sponge's tokens `43 + k` name the states after `k + 1` blocks of its 32 cells (`SdSp`); a re-choice keeps the
cells and the returned words (`sdKeep`), so `statement_digest_keccakExactV` applies at every re-choice.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- `statement_digest`'s 32 cells' values. -/
def sdVars : List V :=
  [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 17, .n 18, .n 19, .n 20, .n 21, .n 22, .n 23, .n 24, .n 25,
    .n 26, .n 27, .n 28, .n 29, .n 30, .n 31, .n 32, .n 33, .n 34, .n 35, .n 36, .n 37, .n 38, .n 39, .n 40]

/-- Its cells and returned words. -/
def sdKeep : List V := sdVars ++ [.n 51, .n 52]

/-- **`statement_digest`'s decoration**: its token `43 + k` the state after `k + 1` blocks. -/
def SdSp (sp : V → KeccakState) (σ : Val) : Prop := ∀ k < 3, sp (.n (43 + k)) = sdState σ (k + 1)

/-- Its returned words the digest of its cells. -/
def SdD (σ : Val) : Prop := [σ (.n 51), σ (.n 52)] = digestCells (keccak256 (cellsBytes (sdCells σ)))

theorem sd_not_free : fn_idx% «statement_digest» ∉ freeFns := by decide

theorem sd_toks_used : ∀ k < 3, V.n (43 + k) ∈ sdAtoms.flatMap atomUses := by decide +kernel

theorem sdCells_eq (σ : Val) : sdCells σ = sdVars.map σ := by
  simp only [sdCells, sdVars, List.map_cons, List.map_nil]

theorem sdCells_congr {σ σ' : Val} (h : ∀ v ∈ sdKeep, σ' v = σ v) : sdCells σ' = sdCells σ := by
  rw [sdCells_eq, sdCells_eq]
  exact List.map_congr_left fun v hv => h v (List.mem_append_left _ hv)

/-- **`statement_digest` is `KNode`** on a decoration naming its sponge's states, when its cells and returned words
are neither tokens nor temporaries and its tokens are tokens. -/
theorem statement_digest_knode {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState}
    (hk : ∀ v ∈ sdKeep, tk fn_idx% «statement_digest» v = false ∧ v ∉ coreProgram.temps fn_idx% «statement_digest»)
    (ht : ∀ k < 3, tk fn_idx% «statement_digest» (.n (43 + k)) = true)
    (hsp : SdSp sp σ) (hD : SdD σ) : KNode coreProgram tk fn_idx% «statement_digest» σ sp [] := by
  intro σ' hσ rdm rd fn es vs hf hw hes hn
  have hkp : ∀ v ∈ sdKeep, σ' v = σ v := fun v hv => hσ v (hk v hv).1 (hk v hv).2
  rw [find_statement_digest] at hf
  cases hf
  have hw0 := walk_straight (σ := σ') sd_straight
  rw [hw0] at hw
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
  have hS : ∀ k, sdState σ' k = sdState σ k := fun k => by simp only [sdState, sdCells_congr hkp]
  refine keccakExactAtF_of_not_free sd_not_free (statement_digest_keccakExactV hw0 hes ?_ fun k hk' => ?_)
  · rw [sdCells_congr hkp, hkp _ (List.mem_append_right _ (by simp)), hkp _ (List.mem_append_right _ (by simp))]
    exact hD
  · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp (sd_toks_used k hk')
    have h := hn _ (ht k hk') (Or.inr ⟨.atom a, List.mem_map_of_mem ha, hu⟩)
    rw [hsp k hk'] at h
    rw [hS]
    exact h

/-! ## The guest's kinds -/

theorem sd_keep_kinds : ∀ v ∈ sdKeep, guestTk fn_idx% «statement_digest» v = false ∧
    v ∉ coreProgram.temps fn_idx% «statement_digest» := by
  decide +kernel

theorem sd_tok_kinds : ∀ k < 3, guestTk fn_idx% «statement_digest» (.n (43 + k)) = true := by decide +kernel

/-- **`statement_digest` is `KNode`** at the guest's kinds. -/
theorem statement_digest_knodeG {σ : Val} {sp : V → KeccakState} (hsp : SdSp sp σ) (hD : SdD σ) :
    KNode coreProgram guestTk fn_idx% «statement_digest» σ sp [] :=
  statement_digest_knode sd_keep_kinds sd_tok_kinds hsp hD

end
end LeanVM.Guest.B1.Digest
