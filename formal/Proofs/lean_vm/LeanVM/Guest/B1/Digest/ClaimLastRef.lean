/-
  LeanVM.Guest.B1.Digest.ClaimLastRef

  `claim_list_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.RecRef
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Digest.ChildLastRef

/-!
# `claim_list_last(state, slots, k)`, from its source

`clRef k` is `claim_list_last` of `LeanVM/Guest/Program/` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k`: for `k = 0` the record `state` read (`recLoads`) and
the padding block continuing its state; else the `k` claims' cells read in the slots from `slots`, the record,
and their hash continuing the record's state. `clRef_sem` is its meaning `ClaimLastM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

/-- The names of `claim_list_last`. -/
inductive ClName where
  | st | blk
  /-- Cell `i` of the claims at `slots`. -/
  | cell (i : ℕ)
  /-- Cell `c` of the record `state`. -/
  | rc (c : ℕ)
  /-- Cell `j` of the blocks' states. -/
  | run (j : ℕ)
  /-- `digest[j]`. -/
  | out (j : ℕ)
  /-- The halves of the cells two blocks share: cell `j` of them `half (2 j)` and `half (2 j + 1)`. -/
  | half (j : ℕ)
  deriving DecidableEq

instance : Coded ClName where
  code
    | .st => 0
    | .blk => 1
    | .cell i => 5 * i + 2
    | .rc c => 5 * c + 3
    | .run j => 5 * j + 4
    | .out j => 5 * j + 5
    | .half j => 5 * j + 6

/-- The `n` claim cells. -/
def clMsg (n : ℕ) : List (Tm ClName) := (List.range n).map fun i => .v (.cell i)

/-- **`claim_list_last(state, slots, k)`.** -/
def clRef (k : ℕ) : Func ClName where
  params := [.st, .blk]
  body := if k = 0 then
      recLoads .rc (.v .st) 0 ++ absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
          ((padCells [0] 0).map Tm.const) 1 [.v (.out 0), .v (.out 1)] .two
    else
      unroll 0 (claimCells * k) (fun i => [.load (.v (.cell i)) (.v .blk) (slotAt i)]) ++ recLoads .rc (.v .st) 0 ++
        absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
          (appR (clMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const)) (blocks (claimCells * k))
          [.v (.out 0), .v (.out 1)] .two
  rets := [.v (.out 0), .v (.out 1)]

/-- **`claim_list_last(state, slots, k)`'s meaning**: the state `init` of the record `state`, and the
`CLAIM_CELLS · k` cells of the claims in the slots from `slots` hashed from it, padded, into the digest's cells (for `k = 0` the
padding block alone). -/
def ClaimLastM (k : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, blk], [d0, d1] => ∃ init, RecAt rd st init ∧ ∃ cells : List E,
      cells.length = claimCells * k ∧ SlotsAt rd blk cells ∧
      ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) .two [d0, d1]
  | _, _ => False

variable {rd : Reader}

private theorem clPad_eval (ρ : ClName → E) (n : ℕ) :
    (appR (clMsg n) ((padTail n).map Tm.const)).map (Tm.eval ρ) =
      padCells ((List.range n).map fun i => ρ (.cell i)) (16 * n) := by
  have := sponge_padded ρ (clMsg n)
  have hl : (clMsg n).length = n := by simp [clMsg]
  have he : (clMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
    simp [clMsg, Tm.eval]
  rw [hl, he] at this
  simpa using this

private theorem const_eval (ρ : ClName → E) (l : List E) : (l.map Tm.const).map (Tm.eval ρ) = l := by
  simp [Function.comp_def, Tm.eval]

private theorem reads_iff (ρ : ClName → E) (n : ℕ) :
    Cmd.SatList rd ρ (unroll 0 n (fun i => [.load (.v (.cell i)) (.v .blk) (slotAt i)])) ↔
      SlotsAt rd (ρ .blk) ((List.range n).map fun i => ρ (.cell i)) := by
  rw [Cmd.satList_unroll]
  constructor
  · intro h i hi
    have := h i (Nat.zero_le _) (by simpa using hi)
    simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using this
  · intro h i _ hi
    have := h i (by simpa using hi)
    simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using this

private theorem rec_iff (ρ : ClName → E) :
    Cmd.SatList rd ρ (recLoads .rc (.v .st) 0) ↔ RecAt rd (ρ .st) ((recTms .rc).map (Tm.eval ρ)) := by
  rw [recLoads_iff]; exact recAt_zero

/-- **`claim_list_last`'s reference function is its meaning.** -/
theorem clRef_sem (k : ℕ) (rd : Reader) (args rets : List E) :
    (clRef k).Sem rd args rets ↔ ClaimLastM k rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    simp only [clRef] at hb
    split at hb
    · rename_i hk
      subst hk
      rw [Cmd.satList_append, rec_iff] at hb
      refine ⟨_, hb.1, [], rfl, slotsAt_nil _ _, ?_⟩
      have := absorbCmds_chainR (fun _ hj => absurd hj (by omega)) hb.2
      rw [const_eval] at this
      exact chain_zero.mp this
    · rw [Cmd.satList_append, Cmd.satList_append, reads_iff, rec_iff] at hb
      obtain ⟨⟨hr, hrc⟩, hch⟩ := hb
      refine ⟨_, hrc, (List.range (claimCells * k)).map fun i => ρ (.cell i), by simp, hr, ?_⟩
      have := absorbCmds_chainR (splitVars_pad (by simp [clMsg]) (by simp [clMsg])) hch
      rwa [clPad_eval] at this
  · intro hm
    obtain ⟨st, blk, d0, d1, rfl, rfl⟩ : ∃ st blk d0 d1, args = [st, blk] ∧ rets = [d0, d1] := by
      match args, rets, hm with
      | [st, blk], [d0, d1], _ => exact ⟨st, blk, d0, d1, rfl, rfl⟩
    obtain ⟨init, hst, cells, hl, hr, hch⟩ := hm
    by_cases hk : k = 0
    · subst hk
      have hc : cells = [] := List.eq_nil_of_length_eq_zero hl
      subst hc
      obtain ⟨g, w, hg⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms ClName.rc)
        (tk := fun j => .v (ClName.run j)) (sp := fun j => .v (ClName.half j))
        (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)])
        (fun _ hj => absurd hj (by omega)) (chain_zero.mpr hch)
      let ρ : ClName → E := fun
        | .st => st | .blk => blk | .rc c => init.getD c 0
        | .run j => g j | .half j => w j | .out j => if j = 0 then d0 else d1 | _ => 0
      have hT : (recTms ClName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
      refine ⟨ρ, rfl, ?_, rfl⟩
      show Cmd.SatList rd ρ (clRef 0).body
      simp only [clRef, ↓reduceIte]
      rw [Cmd.satList_append, rec_iff, hT]
      exact ⟨hst, hg ρ hT (const_eval ρ _) rfl (fun _ => rfl) fun _ => rfl⟩
    · obtain ⟨g, w, hg⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms ClName.rc)
        (tk := fun j => .v (ClName.run j)) (sp := fun j => .v (ClName.half j))
        (P := appR (clMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const))
        (out := [.v (.out 0), .v (.out 1)])
        (splitVars_pad (by simp [clMsg]) (by simp [clMsg])) hch
      let ρ : ClName → E := fun
        | .st => st | .blk => blk | .cell i => cells.getD i 0 | .rc c => init.getD c 0
        | .run j => g j | .half j => w j | .out j => if j = 0 then d0 else d1
      have hT : (recTms ClName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
      have hcs : ((List.range (claimCells * k)).map fun i => ρ (.cell i)) = cells :=
        cells_of cells _ hl
      refine ⟨ρ, rfl, ?_, rfl⟩
      show Cmd.SatList rd ρ (if k = 0 then _ else _)
      rw [ite_eq_right hk, Cmd.satList_append, Cmd.satList_append, reads_iff, rec_iff, hcs, hT]
      refine ⟨⟨hr, hst⟩, hg ρ hT ?_ rfl (fun _ => rfl) fun _ => rfl⟩
      rw [clPad_eval, hcs]

end
end LeanVM.Guest.B1.Digest
