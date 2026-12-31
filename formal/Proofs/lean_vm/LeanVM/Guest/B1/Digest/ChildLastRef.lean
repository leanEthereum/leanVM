/-
  LeanVM.Guest.B1.Digest.ChildLastRef

  `child_claim_list_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.RecRef
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_last(state, entries, marks, last_g, k)`, from its source

`cclRef k` is `child_claim_list_last` of `LeanVM/Guest/Program/` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k`. For `k = 0` it is `claim_list_last`'s: the padding block
continuing the state of the record `state` (`recLoads`). Else `child_claims` reads `k` claims:
claim `j` at the hinted offset `off j`, range checked against `last_g`, its `CLAIM_CELLS` cells read at
`entries · off j` and the cell after them written with `marks · g^j`;
then the cells are hashed continuing the record's state. `cclRef_sem` is its meaning `ChildLastM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of `child_claim_list_last`. -/
inductive CcName where
  | st | ent | marks | lastg
  /-- Claim `j`'s hinted offset, and its range check's complement and touched words. -/
  | off (j : ℕ) | ry (j : ℕ) | rt1 (j : ℕ) | rt2 (j : ℕ)
  /-- Cell `i` of the claims. -/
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

instance : Coded CcName where
  code
    | .st => 0
    | .ent => 1
    | .marks => 2
    | .lastg => 3
    | .rc c => 9 * c + 5
    | .off j => 9 * j + 6
    | .ry j => 9 * j + 7
    | .rt1 j => 9 * j + 8
    | .rt2 j => 9 * j + 9
    | .cell i => 9 * i + 10
    | .run j => 9 * j + 11
    | .out j => 9 * j + 12
    | .half j => 9 * j + 13

/-- `marks · g^j`, as the source forms it: claim `j`'s mark is claim `j - 1`'s times `g`. -/
def cclMark : ℕ → Tm CcName
  | 0 => .v .marks
  | j + 1 => .mul (cclMark j) (.const (word 2 0))

/-- `entries · off j`, claim `j`'s slot. -/
def cclEntry (j : ℕ) : Tm CcName := .mul (.v .ent) (.v (.off j))

/-- Claim `j` of `child_claims`: its offset range checked, its slot marked, its cells read. -/
def cclClaim (j : ℕ) : List (Cmd CcName) :=
  [.range (.v (.off j)) (.v (.ry j)) (.v (.rt1 j)) (.v (.rt2 j)) (.v .lastg),
    .load (cclMark j) (cclEntry j) claimCells] ++
    unroll 0 claimCells fun c => [.load (.v (.cell (claimCells * j + c))) (cclEntry j) c]

/-- The `n` claim cells. -/
def cclMsg (n : ℕ) : List (Tm CcName) := (List.range n).map fun i => .v (.cell i)

/-- **`child_claim_list_last(state, entries, marks, last_g, k)`.** -/
def cclRef (k : ℕ) : Func CcName where
  params := [.st, .ent, .marks, .lastg]
  body := if k = 0 then
      recLoads .rc (.v .st) 0 ++ absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
          ((padCells [0] 0).map Tm.const) 1 [.v (.out 0), .v (.out 1)] .two
    else
      unroll 0 k cclClaim ++ recLoads .rc (.v .st) 0 ++
        absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
          (appR (cclMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const)) (blocks (claimCells * k))
          [.v (.out 0), .v (.out 1)] .two
  rets := [.v (.out 0), .v (.out 1)]

/-- Claim `j` of a child's list, at the offset `o`: `o` passes the range check against `last_g`,
the claim's `CLAIM_CELLS` cells are the words at `entries · o`, and the cell after them holds
`marks · g^j`. -/
def ChildClaimAt (rd : Reader) (ent marks lastg : E) (j : ℕ) (o : E) (cells : List E) : Prop :=
  RangeChecked rd o lastg ∧ LoadHolds rd (ent * o) claimCells (marks * gen ^ j) ∧
    ∀ c < claimCells, LoadHolds rd (ent * o) c (cells.getD (claimCells * j + c) 0)

/-- **`child_claim_list_last(state, entries, marks, last_g, k)`'s meaning**: the state
`init` of the record `state`, `k` claims at offsets `offs` (`ChildClaimAt`) whose
`CLAIM_CELLS · k` cells are hashed from it, padded, into the digest's cells. -/
def ChildLastM (k : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, ent, marks, lastg], [d0, d1] => ∃ init, RecAt rd st init ∧ ∃ offs cells : List E,
      offs.length = k ∧ cells.length = claimCells * k ∧
      (∀ j < k, ChildClaimAt rd ent marks lastg j (offs.getD j 0) cells) ∧
      ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) .two [d0, d1]
  | _, _ => False

variable {rd : Reader}

private theorem cclPad_eval (ρ : CcName → E) (n : ℕ) :
    (appR (cclMsg n) ((padTail n).map Tm.const)).map (Tm.eval ρ) =
      padCells ((List.range n).map fun i => ρ (.cell i)) (16 * n) := by
  have := sponge_padded ρ (cclMsg n)
  have hl : (cclMsg n).length = n := by simp [cclMsg]
  have he : (cclMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
    simp [cclMsg, Tm.eval]
  rw [hl, he] at this
  simpa using this

private theorem const_eval (ρ : CcName → E) (l : List E) : (l.map Tm.const).map (Tm.eval ρ) = l := by
  simp [Function.comp_def, Tm.eval]

/-- A list of length `n` is its first `n` entries. -/
theorem cells_of (cells : List E) (n : ℕ) (hl : cells.length = n) :
    ((List.range n).map fun i => cells.getD i 0) = cells :=
  List.ext_getElem (by simp [hl]) fun i _ h => by simp [List.getElem?_eq_getElem h]

/-- The chain over no claim cells is the chain over one zero-padded block. -/
theorem chain_zero {init : List E} {out : List E} :
    ChainR init (padCells [0] 0) 1 .two out ↔
      ChainR init (padCells [] (16 * (claimCells * 0))) (blocks (claimCells * 0)) .two out :=
  Iff.rfl

theorem cclMark_eval (ρ : CcName → E) (j : ℕ) : (cclMark j).eval ρ = ρ .marks * gen ^ j := by
  induction j with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ j ih => rw [cclMark, Tm.eval, ih, pow_succ, mul_assoc, ← word_gen]; rfl

theorem cclClaim_iff (ρ : CcName → E) (j : ℕ) :
    Cmd.SatList rd ρ (cclClaim j) ↔
      (LoadHolds rd (ρ (.off j)) 0 (ρ (.rt1 j)) ∧ ρ .lastg = ρ (.off j) * ρ (.ry j) ∧
        LoadHolds rd (ρ (.ry j)) 0 (ρ (.rt2 j))) ∧
      LoadHolds rd (ρ .ent * ρ (.off j)) claimCells (ρ .marks * gen ^ j) ∧
      ∀ c < claimCells, LoadHolds rd (ρ .ent * ρ (.off j)) c
        (ρ (.cell (claimCells * j + c))) := by
  rw [cclClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, Cmd.satList_unroll]
  simp only [Cmd.Sat, Tm.eval, cclMark_eval, cclEntry,
    Cmd.satList_cons, Cmd.satList_nil, and_true]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h c hc => h c (Nat.zero_le c) hc, fun h c _ hc => h c hc⟩)

private theorem rec_iff (ρ : CcName → E) :
    Cmd.SatList rd ρ (recLoads .rc (.v .st) 0) ↔ RecAt rd (ρ .st) ((recTms .rc).map (Tm.eval ρ)) := by
  rw [recLoads_iff]; exact recAt_zero

/-- The claims a valuation's names read, as `ChildClaimAt`. -/
private theorem claims_fwd {ρ : CcName → E} {k : ℕ}
    (h : Cmd.SatList rd ρ (unroll 0 k cclClaim)) :
    ∀ j < k, ChildClaimAt rd (ρ .ent) (ρ .marks) (ρ .lastg) j
      (((List.range k).map fun j => ρ (.off j)).getD j 0)
      ((List.range (claimCells * k)).map fun i => ρ (.cell i)) := by
  intro j hj
  rw [Cmd.satList_unroll] at h
  obtain ⟨hr, hm, hc⟩ := (cclClaim_iff ρ j).mp (h j (Nat.zero_le j) hj)
  have ho : ((List.range k).map fun j => ρ (.off j)).getD j 0 = ρ (.off j) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [ho]
  refine ⟨⟨ρ (.ry j), ρ (.rt1 j), ρ (.rt2 j), hr⟩, hm, fun c hc4 => ?_⟩
  have hlt : claimCells * j + c < claimCells * k := by
    have : claimCells * (j + 1) ≤ claimCells * k := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at this; omega
  simpa [List.getD_eq_getElem?_getD, hlt] using hc c hc4

/-- **`child_claim_list_last`'s reference function gives its meaning.** -/
theorem cclRef_fwd {k : ℕ} {args rets : List E} (h : (cclRef k).Sem rd args rets) :
    ChildLastM k rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  simp only [cclRef] at hb
  split at hb
  · rename_i hk
    subst hk
    rw [Cmd.satList_append, rec_iff] at hb
    refine ⟨_, hb.1, [], [], rfl, rfl, fun j hj => absurd hj (by omega), ?_⟩
    have := absorbCmds_chainR (fun _ hj => absurd hj (by omega)) hb.2
    rw [const_eval] at this
    exact chain_zero.mp this
  · rw [Cmd.satList_append, Cmd.satList_append, rec_iff] at hb
    obtain ⟨⟨hcl, hrc⟩, hch⟩ := hb
    refine ⟨_, hrc, (List.range k).map fun j => ρ (.off j),
      (List.range (claimCells * k)).map fun i => ρ (.cell i), by simp, by simp, claims_fwd hcl, ?_⟩
    have := absorbCmds_chainR (splitVars_pad (by simp [cclMsg]) (by simp [cclMsg])) hch
    rwa [cclPad_eval] at this

/-- **`ChildLastM` at the offsets `offs` and the cells `cells`.** -/
def ChildLastAt (k : ℕ) (rd : Reader) (offs cells : List E) : List E → List E → Prop
  | [st, ent, marks, lastg], [d0, d1] => ∃ init, RecAt rd st init ∧ offs.length = k ∧
      cells.length = claimCells * k ∧ (∀ j < k, ChildClaimAt rd ent marks lastg j (offs.getD j 0) cells) ∧
      ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) .two [d0, d1]
  | _, _ => False

theorem ChildLastM.at {k : ℕ} {args rets : List E} (hm : ChildLastM k rd args rets) :
    ∃ offs cells, ChildLastAt k rd offs cells args rets := by
  match args, rets, hm with
  | [_, _, _, _], [_, _], ⟨init, hst, offs, cells, h⟩ => exact ⟨offs, cells, init, hst, h⟩

/-- **`ChildLastAt` gives `cclRef`'s commands at a valuation naming the offsets `offs`.** -/
theorem cclRef_bwdAt {k : ℕ} {offs cells args rets : List E} (hm : ChildLastAt k rd offs cells args rets) :
    ∃ ρ : CcName → E, (∀ j, ρ (.off j) = offs.getD j 0) ∧ (cclRef k).params.map ρ = args ∧
      Cmd.SatList rd ρ (cclRef k).body ∧ (cclRef k).rets.map (Tm.eval ρ) = rets := by
  obtain ⟨st, ent, marks, lastg, d0, d1, rfl, rfl⟩ : ∃ st ent marks lastg d0 d1,
      args = [st, ent, marks, lastg] ∧ rets = [d0, d1] := by
    match args, rets, hm with
    | [st, ent, marks, lastg], [d0, d1], _ => exact ⟨st, ent, marks, lastg, d0, d1, rfl, rfl⟩
  obtain ⟨init, hst, hlo, hl, hcl, hch⟩ := hm
  by_cases hk : k = 0
  · subst hk
    have hc : cells = [] := List.eq_nil_of_length_eq_zero hl
    have ho : offs = [] := List.eq_nil_of_length_eq_zero hlo
    subst hc ho
    obtain ⟨g, w, hg⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms CcName.rc)
      (tk := fun j => .v (CcName.run j)) (sp := fun j => .v (CcName.half j))
      (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)])
        (fun _ hj => absurd hj (by omega)) (chain_zero.mpr hch)
    let ρ : CcName → E := fun
      | .st => st | .ent => ent | .marks => marks | .lastg => lastg
      | .rc c => init.getD c 0 | .run j => g j | .half j => w j | .out j => if j = 0 then d0 else d1 | _ => 0
    have hT : (recTms CcName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, fun _ => rfl, rfl, ?_, rfl⟩
    show Cmd.SatList rd ρ (cclRef 0).body
    simp only [cclRef, ↓reduceIte]
    rw [Cmd.satList_append, rec_iff, hT]
    exact ⟨hst, hg ρ hT (const_eval ρ _) rfl (fun _ => rfl) fun _ => rfl⟩
  · choose y t1 t2 hy using fun j (hj : j < k) => (hcl j hj).1
    let ry : ℕ → E := fun j => if hj : j < k then y j hj else 0
    let rt1 : ℕ → E := fun j => if hj : j < k then t1 j hj else 0
    let rt2 : ℕ → E := fun j => if hj : j < k then t2 j hj else 0
    obtain ⟨g, w, hg⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms CcName.rc)
      (tk := fun j => .v (CcName.run j)) (sp := fun j => .v (CcName.half j))
      (P := appR (cclMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const))
      (out := [.v (.out 0), .v (.out 1)])
        (splitVars_pad (by simp [cclMsg]) (by simp [cclMsg])) hch
    let ρ : CcName → E := fun
      | .st => st | .ent => ent | .marks => marks | .lastg => lastg
      | .off j => offs.getD j 0 | .ry j => ry j | .rt1 j => rt1 j | .rt2 j => rt2 j
      | .cell i => cells.getD i 0 | .rc c => init.getD c 0 | .run j => g j | .half j => w j
      | .out j => if j = 0 then d0 else d1
    have hT : (recTms CcName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, fun _ => rfl, rfl, ?_, rfl⟩
    show Cmd.SatList rd ρ (if k = 0 then _ else _)
    rw [ite_eq_right hk, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll, rec_iff, hT]
    refine ⟨⟨fun j _ hj => ?_, hst⟩, hg ρ hT ?_ rfl (fun _ => rfl) fun _ => rfl⟩
    · rw [cclClaim_iff]
      obtain ⟨-, hmark, hcell⟩ := hcl j hj
      refine ⟨?_, hmark, fun c hc => hcell c hc⟩
      simp only [ρ, ry, rt1, rt2, dite_eq_left hj]
      exact hy j hj
    · rw [cclPad_eval]
      exact congrArg (padCells · _) (cells_of cells _ hl)

/-- **`child_claim_list_last`'s meaning gives its reference function's relation.** -/
theorem cclRef_bwd {k : ℕ} {args rets : List E} (hm : ChildLastM k rd args rets) :
    (cclRef k).Sem rd args rets := by
  obtain ⟨offs, cells, h⟩ := hm.at
  obtain ⟨ρ, -, hp, hs, hr⟩ := cclRef_bwdAt h
  exact ⟨ρ, hp, hs, hr⟩

/-- **`child_claim_list_last`'s reference function is its meaning.** -/
theorem cclRef_sem (k : ℕ) (rd : Reader) (args rets : List E) :
    (cclRef k).Sem rd args rets ↔ ChildLastM k rd args rets :=
  ⟨cclRef_fwd, cclRef_bwd⟩

end
end LeanVM.Guest.B1.Digest
