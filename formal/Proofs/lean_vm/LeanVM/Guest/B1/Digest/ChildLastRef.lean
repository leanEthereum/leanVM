/-
  LeanVM.Guest.B1.Digest.ChildLastRef

  `child_claim_list_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.RecRef
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_last(state, entries, region, marks, last_g, k)`, from its source

`cclRef nc k` is `child_claim_list_last` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k`. For `k = 0` it is `claim_list_last`'s: the padding block
continuing the state of the record `state` (`recLoads`). Else `child_claims` reads `k` claims:
claim `j` at the hinted offset `off j`, range checked against `last_g`, its coverage slot `region ·
off j` written with `marks · g^j` and its `nc` cells read at `entries · (off j)^nc`;
then the cells are hashed continuing the record's state. `cclRef_sem` is its meaning `ChildLastM nc`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- The names of `child_claim_list_last`. -/
inductive CcName where
  | st | ent | reg | marks | lastg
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
  deriving DecidableEq

instance : Coded CcName where
  code
    | .st => 0
    | .ent => 1
    | .reg => 2
    | .marks => 3
    | .lastg => 4
    | .rc c => 8 * c + 5
    | .off j => 8 * j + 6
    | .ry j => 8 * j + 7
    | .rt1 j => 8 * j + 8
    | .rt2 j => 8 * j + 9
    | .cell i => 8 * i + 10
    | .run j => 8 * j + 11
    | .out j => 8 * j + 12

/-- `marks · g^j`, as the source forms it: claim `j`'s mark is claim `j - 1`'s times `g`. -/
def cclMark : ℕ → Tm CcName
  | 0 => .v .marks
  | j + 1 => .mul (cclMark j) (.const (word 2 0))

/-- `entries · (off j)^nc`, claim `j`'s table entry. -/
def cclEntry (nc j : ℕ) : Tm CcName := .mul (.v .ent) ((Tm.v (.off j)).powC nc)

/-- Claim `j` of `child_claims`: its offset range checked, its coverage slot marked, its cells
read. -/
def cclClaim (nc j : ℕ) : List (Cmd CcName) :=
  [.range (.v (.off j)) (.v (.ry j)) (.v (.rt1 j)) (.v (.rt2 j)) (.v .lastg),
    .load (cclMark j) (.mul (.v .reg) (.v (.off j))) 0] ++
    (unroll 0 nc fun c => [.load (.v (.cell (nc * j + c))) (cclEntry nc j) c]) ++ padCmds CcName.cell nc j

/-- The `n` claim cells. -/
def cclMsg (n : ℕ) : List (Tm CcName) := (List.range n).map fun i => .v (.cell i)

/-- **`child_claim_list_last(state, entries, region, marks, last_g, k)`.** -/
def cclRef (nc k : ℕ) : Func CcName where
  params := [.st, .ent, .reg, .marks, .lastg]
  body := if k = 0 then
      recLoads .rc (.v .st) 0 ++ chainC (recTms .rc) (fun j => .v (.run j)) ((padCells [0] 0).map Tm.const) 1
        true [.v (.out 0), .v (.out 1)]
    else
      unroll 0 k (cclClaim nc) ++ recLoads .rc (.v .st) 0 ++
        chainC (recTms .rc) (fun j => .v (.run j)) (appR (cclMsg (nc * k))
          ((padTail (nc * k)).map Tm.const)) (blocks (nc * k)) true
          [.v (.out 0), .v (.out 1)]
  rets := [.v (.out 0), .v (.out 1)]

/-- Claim `j` of a child's list, at the offset `o`: `o` passes the range check against `last_g`,
the coverage slot `region · o` holds `marks · g^j`, and the claim's `nc` cells are the
words at `entries · o^nc`. -/
def ChildClaimAt (nc : ℕ) (rd : Reader) (ent reg marks lastg : E) (j : ℕ) (o : E) (cells : List E) : Prop :=
  RangeChecked rd o lastg ∧ LoadHolds rd (reg * o) 0 (marks * gen ^ j) ∧
    (∀ c < nc, LoadHolds rd (ent * o ^ nc) c (cells.getD (nc * j + c) 0)) ∧ PadAt nc j cells

/-- **`child_claim_list_last(state, entries, region, marks, last_g, k)`'s meaning**: the state
`init` of the record `state`, `k` claims at offsets `offs` (`ChildClaimAt`) whose
`nc · k` cells are hashed from it, padded, into the digest's cells. -/
def ChildLastM (nc k : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, ent, reg, marks, lastg], [d0, d1] => ∃ init, RecAt rd st init ∧ ∃ offs cells : List E,
      offs.length = k ∧ cells.length = nc * k ∧
      (∀ j < k, ChildClaimAt nc rd ent reg marks lastg j (offs.getD j 0) cells) ∧
      ChainR init (padCells cells (16 * (nc * k))) (blocks (nc * k)) true [d0, d1]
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
    ChainR init (padCells [0] 0) 1 true out ↔
      ChainR init (padCells [] (16 * (nc * 0))) (blocks (nc * 0)) true out := by
  rw [Nat.mul_zero]; exact Iff.rfl

theorem cclMark_eval (ρ : CcName → E) (j : ℕ) : (cclMark j).eval ρ = ρ .marks * gen ^ j := by
  induction j with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ j ih => rw [cclMark, Tm.eval, ih, pow_succ, mul_assoc, ← word_gen]; rfl

theorem cclClaim_iff (hnc : 1 ≤ nc) (ρ : CcName → E) (j : ℕ) :
    Cmd.SatList rd ρ (cclClaim nc j) ↔
      ((LoadHolds rd (ρ (.off j)) 0 (ρ (.rt1 j)) ∧ ρ .lastg = ρ (.off j) * ρ (.ry j) ∧
        LoadHolds rd (ρ (.ry j)) 0 (ρ (.rt2 j))) ∧
      LoadHolds rd (ρ .reg * ρ (.off j)) 0 (ρ .marks * gen ^ j) ∧
      ∀ c < nc, LoadHolds rd (ρ .ent * ρ (.off j) ^ nc) c
        (ρ (.cell (nc * j + c)))) ∧
      (nc = pcsCells → IsInK (ρ (.cell (nc * j + (nc - 1))))) := by
  rw [cclClaim, Cmd.satList_append, padCmds_iff, List.cons_append, List.cons_append, List.nil_append,
    Cmd.satList_cons, Cmd.satList_cons, Cmd.satList_unroll]
  simp only [Cmd.Sat, Tm.eval, cclMark_eval, cclEntry, Tm.powC_eval ρ _ hnc,
    Cmd.satList_cons, Cmd.satList_nil, and_true]
  exact and_congr (and_congr Iff.rfl
    (and_congr Iff.rfl ⟨fun h c hc => h c (Nat.zero_le c) hc, fun h c _ hc => h c hc⟩)) Iff.rfl

private theorem rec_iff (ρ : CcName → E) :
    Cmd.SatList rd ρ (recLoads .rc (.v .st) 0) ↔ RecAt rd (ρ .st) ((recTms .rc).map (Tm.eval ρ)) := by
  rw [recLoads_iff]; exact recAt_zero

/-- The claims a valuation's names read, as `ChildClaimAt`. -/
private theorem claims_fwd (hnc : 1 ≤ nc) {ρ : CcName → E} {k : ℕ}
    (h : Cmd.SatList rd ρ (unroll 0 k (cclClaim nc))) :
    ∀ j < k, ChildClaimAt nc rd (ρ .ent) (ρ .reg) (ρ .marks) (ρ .lastg) j
      (((List.range k).map fun j => ρ (.off j)).getD j 0)
      ((List.range (nc * k)).map fun i => ρ (.cell i)) := by
  intro j hj
  rw [Cmd.satList_unroll] at h
  obtain ⟨⟨hr, hm, hc⟩, hpad⟩ := (cclClaim_iff hnc ρ j).mp (h j (Nat.zero_le j) hj)
  have ho : ((List.range k).map fun j => ρ (.off j)).getD j 0 = ρ (.off j) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [ho]
  refine ⟨⟨ρ (.ry j), ρ (.rt1 j), ρ (.rt2 j), hr⟩, hm, fun c hc4 => ?_, fun e => ?_⟩
  · rw [getD_map_range _ (cell_lt hj hc4)]; exact hc c hc4
  · rw [getD_map_range _ (last_cell_lt hnc hj)]; exact hpad e

/-- **`child_claim_list_last`'s reference function gives its meaning.** -/
theorem cclRef_fwd (hnc : 1 ≤ nc) {k : ℕ} {args rets : List E} (h : (cclRef nc k).Sem rd args rets) :
    ChildLastM nc k rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  simp only [cclRef] at hb
  split at hb
  · rename_i hk
    subst hk
    rw [Cmd.satList_append, rec_iff] at hb
    refine ⟨_, hb.1, [], [], rfl, rfl, fun j hj => absurd hj (by omega), ?_⟩
    have := chainC_chainR hb.2
    rw [const_eval] at this
    exact chain_zero.mp this
  · rw [Cmd.satList_append, Cmd.satList_append, rec_iff] at hb
    obtain ⟨⟨hcl, hrc⟩, hch⟩ := hb
    refine ⟨_, hrc, (List.range k).map fun j => ρ (.off j),
      (List.range (nc * k)).map fun i => ρ (.cell i), by simp, by simp, claims_fwd hnc hcl, ?_⟩
    have := chainC_chainR hch
    rwa [cclPad_eval] at this

/-- **`ChildLastM` at the offsets `offs` and the cells `cells`.** -/
def ChildLastAt (nc k : ℕ) (rd : Reader) (offs cells : List E) : List E → List E → Prop
  | [st, ent, reg, marks, lastg], [d0, d1] => ∃ init, RecAt rd st init ∧ offs.length = k ∧
      cells.length = nc * k ∧ (∀ j < k, ChildClaimAt nc rd ent reg marks lastg j (offs.getD j 0) cells) ∧
      ChainR init (padCells cells (16 * (nc * k))) (blocks (nc * k)) true [d0, d1]
  | _, _ => False

theorem ChildLastM.at {k : ℕ} {args rets : List E} (hm : ChildLastM nc k rd args rets) :
    ∃ offs cells, ChildLastAt nc k rd offs cells args rets := by
  match args, rets, hm with
  | [_, _, _, _, _], [_, _], ⟨init, hst, offs, cells, h⟩ => exact ⟨offs, cells, init, hst, h⟩

/-- **`ChildLastAt` gives `cclRef`'s commands at a valuation naming the offsets `offs`.** -/
theorem cclRef_bwdAt (hnc : 1 ≤ nc) {k : ℕ} {offs cells args rets : List E} (hm : ChildLastAt nc k rd offs cells args rets) :
    ∃ ρ : CcName → E, (∀ j, ρ (.off j) = offs.getD j 0) ∧ (cclRef nc k).params.map ρ = args ∧
      Cmd.SatList rd ρ (cclRef nc k).body ∧ (cclRef nc k).rets.map (Tm.eval ρ) = rets := by
  obtain ⟨st, ent, reg, marks, lastg, d0, d1, rfl, rfl⟩ : ∃ st ent reg marks lastg d0 d1,
      args = [st, ent, reg, marks, lastg] ∧ rets = [d0, d1] := by
    match args, rets, hm with
    | [st, ent, reg, marks, lastg], [d0, d1], _ => exact ⟨st, ent, reg, marks, lastg, d0, d1, rfl, rfl⟩
  obtain ⟨init, hst, hlo, hl, hcl, hch⟩ := hm
  by_cases hk : k = 0
  · subst hk
    have hc : cells = [] := List.eq_nil_of_length_eq_zero hl
    have ho : offs = [] := List.eq_nil_of_length_eq_zero hlo
    subst hc ho
    obtain ⟨g, hg⟩ := chainC_of_chainR (rd := rd) (st := recTms CcName.rc) (tk := fun j => .v (CcName.run j))
      (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)]) (chain_zero.mpr hch)
    let ρ : CcName → E := fun
      | .st => st | .ent => ent | .reg => reg | .marks => marks | .lastg => lastg
      | .rc c => init.getD c 0 | .run j => g j | .out j => if j = 0 then d0 else d1 | _ => 0
    have hT : (recTms CcName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, fun _ => rfl, rfl, ?_, rfl⟩
    show Cmd.SatList rd ρ (cclRef nc 0).body
    simp only [cclRef, ↓reduceIte]
    rw [Cmd.satList_append, rec_iff, hT]
    exact ⟨hst, hg ρ hT (const_eval ρ _) rfl fun _ => rfl⟩
  · choose y t1 t2 hy using fun j (hj : j < k) => (hcl j hj).1
    let ry : ℕ → E := fun j => if hj : j < k then y j hj else 0
    let rt1 : ℕ → E := fun j => if hj : j < k then t1 j hj else 0
    let rt2 : ℕ → E := fun j => if hj : j < k then t2 j hj else 0
    obtain ⟨g, hg⟩ := chainC_of_chainR (rd := rd) (st := recTms CcName.rc) (tk := fun j => .v (CcName.run j))
      (P := appR (cclMsg (nc * k)) ((padTail (nc * k)).map Tm.const))
      (out := [.v (.out 0), .v (.out 1)]) hch
    let ρ : CcName → E := fun
      | .st => st | .ent => ent | .reg => reg | .marks => marks | .lastg => lastg
      | .off j => offs.getD j 0 | .ry j => ry j | .rt1 j => rt1 j | .rt2 j => rt2 j
      | .cell i => cells.getD i 0 | .rc c => init.getD c 0 | .run j => g j
      | .out j => if j = 0 then d0 else d1
    have hT : (recTms CcName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, fun _ => rfl, rfl, ?_, rfl⟩
    show Cmd.SatList rd ρ (if k = 0 then _ else _)
    rw [ite_eq_right hk, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll, rec_iff, hT]
    refine ⟨⟨fun j _ hj => ?_, hst⟩, hg ρ hT ?_ rfl fun _ => rfl⟩
    · rw [cclClaim_iff hnc]
      obtain ⟨-, hmark, hcell, hpad⟩ := hcl j hj
      refine ⟨⟨?_, hmark, fun c hc => hcell c hc⟩, hpad⟩
      simp only [ρ, ry, rt1, rt2, dite_eq_left hj]
      exact hy j hj
    · rw [cclPad_eval]
      exact congrArg (padCells · _) (cells_of cells _ hl)

/-- **`child_claim_list_last`'s meaning gives its reference function's relation.** -/
theorem cclRef_bwd (hnc : 1 ≤ nc) {k : ℕ} {args rets : List E} (hm : ChildLastM nc k rd args rets) :
    (cclRef nc k).Sem rd args rets := by
  obtain ⟨offs, cells, h⟩ := hm.at
  obtain ⟨ρ, -, hp, hs, hr⟩ := cclRef_bwdAt hnc h
  exact ⟨ρ, hp, hs, hr⟩

/-- **`child_claim_list_last`'s reference function is its meaning.** -/
theorem cclRef_sem (hnc : 1 ≤ nc) (k : ℕ) (rd : Reader) (args rets : List E) :
    (cclRef nc k).Sem rd args rets ↔ ChildLastM nc k rd args rets :=
  ⟨cclRef_fwd hnc, cclRef_bwd hnc⟩

end
end LeanVM.Guest.B1.Digest
