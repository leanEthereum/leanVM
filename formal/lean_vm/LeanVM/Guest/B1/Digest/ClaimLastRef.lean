/-
  LeanVM.Guest.B1.Digest.ClaimLastRef

  `claim_list_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLastRef
import Mathlib.Data.List.GetD

/-!
# `claim_list_last(state, blk, k, fresh)`, from its source

`clRef k f` is `claim_list_last` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k` and `fresh = f`. For `k = 0` (`chain_end`) the padding
block, fresh (`f = 1`) or continuing the token of the record `state` (cell `g^FS_TOKEN`); else the
`CLAIM_CELLS · k` cells read at `blk`, then (`chain_last`) their hash, fresh or continuing the
record's token. `clRef_sem` is its meaning `ClaimLastM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak

@[expose] public section

/-- The names of `claim_list_last`. -/
inductive ClName where
  | st | blk | tok
  /-- Cell `i` of the claims at `blk`. -/
  | cell (i : ℕ)
  /-- Cell `j` of the token run. -/
  | run (j : ℕ)
  /-- `digest[j]`. -/
  | out (j : ℕ)
  deriving DecidableEq

instance : Coded ClName where
  code
    | .st => 0
    | .blk => 1
    | .tok => 2
    | .cell i => 4 * i + 3
    | .run j => 4 * j + 4
    | .out j => 4 * j + 5

/-- The `n` claim cells. -/
def clMsg (n : ℕ) : List (Tm ClName) := (List.range n).map fun i => .v (.cell i)

/-- The state the hash continues: none when fresh (`f = 1`), else the record's token. -/
def clT (f : ℕ) : Option (Tm ClName) := if f = 1 then none else some (.v .tok)

/-- The record's token read, unless fresh. -/
def clTok (f : ℕ) : List (Cmd ClName) := if f = 1 then [] else [.load (.v .tok) (.v .st) fsToken]

/-- **`claim_list_last(state, blk, k, fresh)`.** -/
def clRef (k f : ℕ) : Func ClName where
  params := [.st, .blk]
  body := if k = 0 then
      (if f = 1 then sponge (fun j => .v (.run j)) [] 0 [.v (.out 0), .v (.out 1)]
        else clTok f ++ chainC (clT f) (fun j => .v (.run j)) ((padCells [0] 0).map Tm.const) 1 true
          [.v (.out 0), .v (.out 1)])
    else
      unroll 0 (claimCells * k) (fun i => [.load (.v (.cell i)) (.v .blk) i]) ++ clTok f ++
        chainC (clT f) (fun j => .v (.run j)) (appR (clMsg (claimCells * k))
          ((padTail (claimCells * k)).map Tm.const)) (blocks (claimCells * k)) true
          [.v (.out 0), .v (.out 1)]
  rets := [.v (.out 0), .v (.out 1)]

/-- **`claim_list_last(state, blk, k, fresh)`'s meaning**: the state `t0` the hash continues
(`TokOk`), and the `CLAIM_CELLS · k` cells at `blk` hashed from it, padded, into the digest's
cells (for `k = 0` the padding block alone). -/
def ClaimLastM (k f : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, blk], [d0, d1] => ∃ t0, TokOk rd f st t0 ∧ ∃ cells : List E,
      cells.length = claimCells * k ∧ ReadsAt rd blk cells ∧
      ChainR rd t0 (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true [d0, d1]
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

private theorem hashR_nil {out : List E} :
    HashR rd [] out ↔ ChainR rd none (padCells [] (16 * (claimCells * 0))) (blocks (claimCells * 0)) true out :=
  Iff.rfl

private theorem chain_zero {t0 : Option E} {out : List E} :
    ChainR rd t0 (padCells [0] 0) 1 true out ↔
      ChainR rd t0 (padCells [] (16 * (claimCells * 0))) (blocks (claimCells * 0)) true out :=
  Iff.rfl

private theorem clTok_fwd {ρ : ClName → E} {f : ℕ} (h : Cmd.SatList rd ρ (clTok f)) :
    TokOk rd f (ρ .st) ((clT f).map (Tm.eval ρ)) := by
  unfold TokOk clT
  unfold clTok at h
  by_cases hf : f = 1
  · rw [ite_eq_left hf, ite_eq_left hf]; rfl
  · rw [ite_eq_right hf, ite_eq_right hf]
    rw [ite_eq_right hf] at h
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at h
    exact ⟨ρ .tok, rfl, h⟩

/-- The token named by a state, `0` for none. -/
private def tokOf : Option E → E
  | some t => t
  | none => 0

private theorem clTok_bwd {ρ : ClName → E} {f : ℕ} {t0 : Option E} (h : TokOk rd f (ρ .st) t0)
    (ht : ρ .tok = tokOf t0) : Cmd.SatList rd ρ (clTok f) ∧ (clT f).map (Tm.eval ρ) = t0 := by
  unfold TokOk at h
  unfold clTok clT
  by_cases hf : f = 1
  · rw [ite_eq_left hf] at h
    rw [ite_eq_left hf, ite_eq_left hf]
    exact ⟨trivial, h.symm⟩
  · rw [ite_eq_right hf] at h
    rw [ite_eq_right hf, ite_eq_right hf]
    obtain ⟨tok, rfl, hl⟩ := h
    refine ⟨⟨?_, trivial⟩, ?_⟩
    · show LoadHolds rd (ρ .st) fsToken (ρ .tok)
      rw [ht]; exact hl
    · show some (ρ .tok) = some tok
      rw [ht]; rfl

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

/-- **`claim_list_last`'s reference function is its meaning.** -/
theorem clRef_sem (k f : ℕ) (rd : Reader) (args rets : List E) :
    (clRef k f).Sem rd args rets ↔ ClaimLastM k f rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    simp only [clRef] at hb
    split at hb
    · rename_i hk
      subst hk
      refine ⟨(clT f).map (Tm.eval ρ), ?_, [], rfl, readsAt_nil _ _, ?_⟩
      · by_cases hf : f = 1
        · rw [TokOk, ite_eq_left hf, clT, ite_eq_left hf]; rfl
        · rw [ite_eq_right hf, Cmd.satList_append] at hb
          exact clTok_fwd hb.1
      by_cases hf : f = 1
      · rw [ite_eq_left hf] at hb
        have := sponge_hashR (rd := rd) (tk := fun j => .v (ClName.run j)) (msg := [])
          (out := [.v (.out 0), .v (.out 1)]) rfl hb
        rw [List.map_nil, hashR_nil] at this
        rw [clT, ite_eq_left hf]
        exact this
      · rw [ite_eq_right hf, Cmd.satList_append] at hb
        have := chainC_chainR hb.2
        rw [const_eval] at this
        exact chain_zero.mp this
    · rw [Cmd.satList_append, Cmd.satList_append, reads_iff] at hb
      obtain ⟨⟨hr, htk⟩, hch⟩ := hb
      refine ⟨(clT f).map (Tm.eval ρ), clTok_fwd htk,
        (List.range (claimCells * k)).map fun i => ρ (.cell i), by simp, hr, ?_⟩
      have := chainC_chainR hch
      rwa [clPad_eval] at this
  · intro hm
    obtain ⟨st, blk, d0, d1, rfl, rfl⟩ : ∃ st blk d0 d1, args = [st, blk] ∧ rets = [d0, d1] := by
      match args, rets, hm with
      | [st, blk], [d0, d1], _ => exact ⟨st, blk, d0, d1, rfl, rfl⟩
    obtain ⟨t0, htok, cells, hl, hr, hch⟩ := hm
    by_cases hk : k = 0
    · subst hk
      have hc : cells = [] := List.eq_nil_of_length_eq_zero hl
      subst hc
      by_cases hf : f = 1
      · have ht0 : t0 = none := by simpa [TokOk, hf] using htok
        subst ht0
        obtain ⟨g, hg⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (ClName.run j)) (msg := [])
          (out := [.v (.out 0), .v (.out 1)]) rfl (hashR_nil.mpr hch) (by simp)
        let ρ : ClName → E := fun
          | .st => st | .blk => blk | .run j => g j | .out j => if j = 0 then d0 else d1 | _ => 0
        refine ⟨ρ, rfl, ?_, rfl⟩
        have hb : (clRef 0 f).body = sponge (fun j => .v (.run j)) [] 0 [.v (.out 0), .v (.out 1)] := by
          simp [clRef, hf]
        show Cmd.SatList rd ρ (clRef 0 f).body
        rw [hb]
        exact hg ρ rfl rfl fun _ => rfl
      · obtain ⟨g, hg⟩ := chainC_of_chainR (t0 := clT f) (tk := fun j => .v (ClName.run j))
          (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)])
          (chain_zero.mpr hch) (by simp)
        let ρ : ClName → E := fun
          | .st => st | .blk => blk | .tok => tokOf t0
          | .run j => g j | .out j => if j = 0 then d0 else d1 | _ => 0
        obtain ⟨htk, hT⟩ := clTok_bwd (ρ := ρ) htok rfl
        refine ⟨ρ, rfl, ?_, rfl⟩
        have hb : (clRef 0 f).body = clTok f ++ chainC (clT f) (fun j => .v (.run j))
            ((padCells [0] 0).map Tm.const) 1 true [.v (.out 0), .v (.out 1)] := by
          simp [clRef, hf]
        show Cmd.SatList rd ρ (clRef 0 f).body
        rw [hb, Cmd.satList_append]
        exact ⟨htk, hg ρ hT (const_eval ρ _) rfl fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := chainC_of_chainR (t0 := clT f) (tk := fun j => .v (ClName.run j))
        (P := appR (clMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const))
        (out := [.v (.out 0), .v (.out 1)]) hch (by simp)
      let ρ : ClName → E := fun
        | .st => st | .blk => blk | .tok => tokOf t0 | .cell i => cells.getD i 0
        | .run j => g j | .out j => if j = 0 then d0 else d1
      obtain ⟨htk, hT⟩ := clTok_bwd (ρ := ρ) htok rfl
      have hcs : ((List.range (claimCells * k)).map fun i => ρ (.cell i)) = cells :=
        cells_of cells _ hl
      refine ⟨ρ, rfl, ?_, rfl⟩
      show Cmd.SatList rd ρ (if k = 0 then _ else _)
      rw [ite_eq_right hk, Cmd.satList_append, Cmd.satList_append, reads_iff, hcs]
      refine ⟨⟨hr, htk⟩, hg ρ hT ?_ rfl fun _ => rfl⟩
      rw [clPad_eval, hcs]

end
end LeanVM.Guest.B1.Digest
