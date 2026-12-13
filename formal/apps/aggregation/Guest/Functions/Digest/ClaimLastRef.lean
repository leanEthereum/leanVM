/-
  Guest.Functions.Digest.ClaimLastRef

  `claim_list_last`'s reference function and its meaning.
-/

module

public import Guest.Functions.Digest.RecRef
import Mathlib.Data.List.GetD

/-!
# `claim_list_last(state, blk, k)`, from its source

`clRef k` is `claim_list_last` of `guests/lean_ethereum.py` read line by line
(`Guest.Ref.Lang`) at the count `k`: for `k = 0` the record `state` read (`recLoads`) and
the padding block continuing its state; else the `CLAIM_CELLS · k` cells read at `blk`, the record,
and their hash continuing the record's state. `clRef_sem` is its meaning `ClaimLastM`.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak
open Common.Parameters

@[expose] public section

/-- The names of `claim_list_last`. -/
inductive ClName where
  | st | blk
  /-- Cell `i` of the claims at `blk`. -/
  | cell (i : ℕ)
  /-- Cell `c` of the record `state`. -/
  | rc (c : ℕ)
  /-- Cell `j` of the blocks' states. -/
  | run (j : ℕ)
  /-- `digest[j]`. -/
  | out (j : ℕ)
  deriving DecidableEq

instance : Coded ClName where
  code
    | .st => 0
    | .blk => 1
    | .cell i => 4 * i + 2
    | .rc c => 4 * c + 3
    | .run j => 4 * j + 4
    | .out j => 4 * j + 5

/-- The `n` claim cells. -/
def clMsg (n : ℕ) : List (Tm ClName) := (List.range n).map fun i => .v (.cell i)

/-- **`claim_list_last(state, blk, k)`.** -/
def clRef (k : ℕ) : Func ClName where
  params := [.st, .blk]
  body := if k = 0 then
      recLoads .rc (.v .st) 0 ++ chainC (recTms .rc) (fun j => .v (.run j)) ((padCells [0] 0).map Tm.const) 1
        true [.v (.out 0), .v (.out 1)]
    else
      unroll 0 (claimCells * k) (fun i => [.load (.v (.cell i)) (.v .blk) i]) ++ recLoads .rc (.v .st) 0 ++
        chainC (recTms .rc) (fun j => .v (.run j)) (appR (clMsg (claimCells * k))
          ((padTail (claimCells * k)).map Tm.const)) (blocks (claimCells * k)) true
          [.v (.out 0), .v (.out 1)]
  rets := [.v (.out 0), .v (.out 1)]

/-- **`claim_list_last(state, blk, k)`'s meaning**: the state `init` of the record `state`, and the
`CLAIM_CELLS · k` cells at `blk` hashed from it, padded, into the digest's cells (for `k = 0` the
padding block alone). -/
def ClaimLastM (k : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, blk], [d0, d1] => ∃ init, RecAt rd st init ∧ ∃ cells : List E,
      cells.length = claimCells * k ∧ ReadsAt rd blk cells ∧
      ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true [d0, d1]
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

private theorem cells_of (cells : List E) (n : ℕ) (hl : cells.length = n) :
    ((List.range n).map fun i => cells.getD i 0) = cells :=
  List.ext_getElem (by simp [hl]) fun i _ h => by simp [List.getElem?_eq_getElem h]

private theorem chain_zero {init : List E} {out : List E} :
    ChainR init (padCells [0] 0) 1 true out ↔
      ChainR init (padCells [] (16 * (claimCells * 0))) (blocks (claimCells * 0)) true out :=
  Iff.rfl

private theorem reads_iff (ρ : ClName → E) (n : ℕ) :
    Cmd.SatList rd ρ (unroll 0 n (fun i => [.load (.v (.cell i)) (.v .blk) i])) ↔
      ReadsAt rd (ρ .blk) ((List.range n).map fun i => ρ (.cell i)) := by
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
      refine ⟨_, hb.1, [], rfl, readsAt_nil _ _, ?_⟩
      have := chainC_chainR hb.2
      rw [const_eval] at this
      exact chain_zero.mp this
    · rw [Cmd.satList_append, Cmd.satList_append, reads_iff, rec_iff] at hb
      obtain ⟨⟨hr, hrc⟩, hch⟩ := hb
      refine ⟨_, hrc, (List.range (claimCells * k)).map fun i => ρ (.cell i), by simp, hr, ?_⟩
      have := chainC_chainR hch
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
      obtain ⟨g, hg⟩ := chainC_of_chainR (rd := rd) (st := recTms ClName.rc) (tk := fun j => .v (ClName.run j))
        (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)]) (chain_zero.mpr hch)
      let ρ : ClName → E := fun
        | .st => st | .blk => blk | .rc c => init.getD c 0
        | .run j => g j | .out j => if j = 0 then d0 else d1 | _ => 0
      have hT : (recTms ClName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
      refine ⟨ρ, rfl, ?_, rfl⟩
      show Cmd.SatList rd ρ (clRef 0).body
      simp only [clRef, ↓reduceIte]
      rw [Cmd.satList_append, rec_iff, hT]
      exact ⟨hst, hg ρ hT (const_eval ρ _) rfl fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := chainC_of_chainR (rd := rd) (st := recTms ClName.rc) (tk := fun j => .v (ClName.run j))
        (P := appR (clMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const))
        (out := [.v (.out 0), .v (.out 1)]) hch
      let ρ : ClName → E := fun
        | .st => st | .blk => blk | .cell i => cells.getD i 0 | .rc c => init.getD c 0
        | .run j => g j | .out j => if j = 0 then d0 else d1
      have hT : (recTms ClName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
      have hcs : ((List.range (claimCells * k)).map fun i => ρ (.cell i)) = cells :=
        cells_of cells _ hl
      refine ⟨ρ, rfl, ?_, rfl⟩
      show Cmd.SatList rd ρ (if k = 0 then _ else _)
      rw [ite_eq_right hk, Cmd.satList_append, Cmd.satList_append, reads_iff, rec_iff, hcs, hT]
      refine ⟨⟨hr, hst⟩, hg ρ hT ?_ rfl fun _ => rfl⟩
      rw [clPad_eval, hcs]

end
end LeanVM.Guest.Functions.Digest
