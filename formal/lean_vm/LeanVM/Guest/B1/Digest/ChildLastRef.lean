/-
  LeanVM.Guest.B1.Digest.ChildLastRef

  `child_claim_list_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLastRef
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_last(state, entries, region, marks, last_g, k, fresh)`, from its source

`cclRef k f` is `child_claim_list_last` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k` and `fresh = f`. For `k = 0` it is `claim_list_last`'s:
the padding block, fresh or continuing the token of the record `state`. Else `child_claims` reads `k`
claims: claim `j` at the hinted offset `off j`, range checked against `last_g`, its coverage slot
`region · off j` written with `marks · g^j` and its `CLAIM_CELLS` cells read at `entries ·
(off j)^CLAIM_CELLS`; then `chain_last` hashes the cells, fresh or continuing the record's token.
`cclRef_sem` is its meaning `ChildLastM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of `child_claim_list_last`. -/
inductive CcName where
  | st | ent | reg | marks | lastg | tok
  /-- Claim `j`'s hinted offset, and its range check's complement and touched words. -/
  | off (j : ℕ) | ry (j : ℕ) | rt1 (j : ℕ) | rt2 (j : ℕ)
  /-- Cell `i` of the claims. -/
  | cell (i : ℕ)
  /-- Cell `j` of the token run. -/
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
    | .tok => 5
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

/-- `entries · (off j)^CLAIM_CELLS`, claim `j`'s table entry. -/
def cclEntry (j : ℕ) : Tm CcName := .mul (.v .ent) ((Tm.v (.off j)).powC claimCells)

/-- Claim `j` of `child_claims`: its offset range checked, its coverage slot marked, its cells
read. -/
def cclClaim (j : ℕ) : List (Cmd CcName) :=
  [.range (.v (.off j)) (.v (.ry j)) (.v (.rt1 j)) (.v (.rt2 j)) (.v .lastg),
    .load (cclMark j) (.mul (.v .reg) (.v (.off j))) 0] ++
    unroll 0 claimCells fun c => [.load (.v (.cell (claimCells * j + c))) (cclEntry j) c]

/-- The `n` claim cells. -/
def cclMsg (n : ℕ) : List (Tm CcName) := (List.range n).map fun i => .v (.cell i)

/-- The state the hash continues: none when fresh (`f = 1`), else the record's token. -/
def cclT (f : ℕ) : Option (Tm CcName) := if f = 1 then none else some (.v .tok)

/-- The record's token read, unless fresh. -/
def cclTok (f : ℕ) : List (Cmd CcName) := if f = 1 then [] else [.load (.v .tok) (.v .st) fsToken]

/-- **`child_claim_list_last(state, entries, region, marks, last_g, k, fresh)`.** -/
def cclRef (k f : ℕ) : Func CcName where
  params := [.st, .ent, .reg, .marks, .lastg]
  body := if k = 0 then
      (if f = 1 then sponge (fun j => .v (.run j)) [] 0 [.v (.out 0), .v (.out 1)]
        else cclTok f ++ chainC (cclT f) (fun j => .v (.run j)) ((padCells [0] 0).map Tm.const) 1 true
          [.v (.out 0), .v (.out 1)])
    else
      unroll 0 k cclClaim ++ cclTok f ++
        chainC (cclT f) (fun j => .v (.run j)) (appR (cclMsg (claimCells * k))
          ((padTail (claimCells * k)).map Tm.const)) (blocks (claimCells * k)) true
          [.v (.out 0), .v (.out 1)]
  rets := [.v (.out 0), .v (.out 1)]

/-- Claim `j` of a child's list, at the offset `o`: `o` passes the range check against `last_g`,
the coverage slot `region · o` holds `marks · g^j`, and the claim's `CLAIM_CELLS` cells are the
words at `entries · o^CLAIM_CELLS`. -/
def ChildClaimAt (rd : Reader) (ent reg marks lastg : E) (j : ℕ) (o : E) (cells : List E) : Prop :=
  RangeChecked rd o lastg ∧ LoadHolds rd (reg * o) 0 (marks * gen ^ j) ∧
    ∀ c < claimCells, LoadHolds rd (ent * o ^ claimCells) c (cells.getD (claimCells * j + c) 0)

/-- **`child_claim_list_last(state, entries, region, marks, last_g, k, fresh)`'s meaning**: the state
`t0` the hash continues (`TokOk`), `k` claims at offsets `offs` (`ChildClaimAt`) whose
`CLAIM_CELLS · k` cells are hashed from it, padded, into the digest's cells. -/
def ChildLastM (k f : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, ent, reg, marks, lastg], [d0, d1] => ∃ t0, TokOk rd f st t0 ∧ ∃ offs cells : List E,
      offs.length = k ∧ cells.length = claimCells * k ∧
      (∀ j < k, ChildClaimAt rd ent reg marks lastg j (offs.getD j 0) cells) ∧
      ChainR rd t0 (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true [d0, d1]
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

private theorem cells_of (cells : List E) (n : ℕ) (hl : cells.length = n) :
    ((List.range n).map fun i => cells.getD i 0) = cells :=
  List.ext_getElem (by simp [hl]) fun i _ h => by simp [List.getElem?_eq_getElem h]

private theorem chain_zero {t0 : Option E} {out : List E} :
    ChainR rd t0 (padCells [0] 0) 1 true out ↔
      ChainR rd t0 (padCells [] (16 * (claimCells * 0))) (blocks (claimCells * 0)) true out :=
  Iff.rfl

theorem cclMark_eval (ρ : CcName → E) (j : ℕ) : (cclMark j).eval ρ = ρ .marks * gen ^ j := by
  induction j with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ j ih => rw [cclMark, Tm.eval, ih, pow_succ, mul_assoc, ← word_gen]; rfl

theorem cclClaim_iff (ρ : CcName → E) (j : ℕ) :
    Cmd.SatList rd ρ (cclClaim j) ↔
      (LoadHolds rd (ρ (.off j)) 0 (ρ (.rt1 j)) ∧ ρ .lastg = ρ (.off j) * ρ (.ry j) ∧
        LoadHolds rd (ρ (.ry j)) 0 (ρ (.rt2 j))) ∧
      LoadHolds rd (ρ .reg * ρ (.off j)) 0 (ρ .marks * gen ^ j) ∧
      ∀ c < claimCells, LoadHolds rd (ρ .ent * ρ (.off j) ^ claimCells) c
        (ρ (.cell (claimCells * j + c))) := by
  rw [cclClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, Cmd.satList_unroll]
  simp only [Cmd.Sat, Tm.eval, cclMark_eval, cclEntry, Tm.powC_eval ρ _ (show 1 ≤ claimCells by decide),
    Cmd.satList_cons, Cmd.satList_nil, and_true]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h c hc => h c (Nat.zero_le c) hc, fun h c _ hc => h c hc⟩)

private theorem cclTok_fwd {ρ : CcName → E} {f : ℕ} (h : Cmd.SatList rd ρ (cclTok f)) :
    TokOk rd f (ρ .st) ((cclT f).map (Tm.eval ρ)) := by
  unfold TokOk cclT
  unfold cclTok at h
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

private theorem cclTok_bwd {ρ : CcName → E} {f : ℕ} {t0 : Option E} (h : TokOk rd f (ρ .st) t0)
    (ht : ρ .tok = tokOf t0) : Cmd.SatList rd ρ (cclTok f) ∧ (cclT f).map (Tm.eval ρ) = t0 := by
  unfold TokOk at h
  unfold cclTok cclT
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

/-- The claims a valuation's names read, as `ChildClaimAt`. -/
private theorem claims_fwd {ρ : CcName → E} {k : ℕ}
    (h : Cmd.SatList rd ρ (unroll 0 k cclClaim)) :
    ∀ j < k, ChildClaimAt rd (ρ .ent) (ρ .reg) (ρ .marks) (ρ .lastg) j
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
theorem cclRef_fwd {k f : ℕ} {args rets : List E} (h : (cclRef k f).Sem rd args rets) :
    ChildLastM k f rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  simp only [cclRef] at hb
  split at hb
  · rename_i hk
    subst hk
    refine ⟨(cclT f).map (Tm.eval ρ), ?_, [], [], rfl, rfl, fun j hj => absurd hj (by omega), ?_⟩
    · by_cases hf : f = 1
      · rw [TokOk, ite_eq_left hf, cclT, ite_eq_left hf]; rfl
      · rw [ite_eq_right hf, Cmd.satList_append] at hb
        exact cclTok_fwd hb.1
    by_cases hf : f = 1
    · rw [ite_eq_left hf] at hb
      have := sponge_hashR (rd := rd) (tk := fun j => .v (CcName.run j)) (msg := [])
        (out := [.v (.out 0), .v (.out 1)]) rfl hb
      rw [List.map_nil] at this
      rw [cclT, ite_eq_left hf]
      exact this
    · rw [ite_eq_right hf, Cmd.satList_append] at hb
      have := chainC_chainR hb.2
      rw [const_eval] at this
      exact chain_zero.mp this
  · rw [Cmd.satList_append, Cmd.satList_append] at hb
    obtain ⟨⟨hcl, htk⟩, hch⟩ := hb
    refine ⟨(cclT f).map (Tm.eval ρ), cclTok_fwd htk, (List.range k).map fun j => ρ (.off j),
      (List.range (claimCells * k)).map fun i => ρ (.cell i), by simp, by simp, claims_fwd hcl, ?_⟩
    have := chainC_chainR hch
    rwa [cclPad_eval] at this

/-- **`ChildLastM` at the offsets `offs` and the cells `cells`.** -/
def ChildLastAt (k f : ℕ) (rd : Reader) (offs cells : List E) : List E → List E → Prop
  | [st, ent, reg, marks, lastg], [d0, d1] => ∃ t0, TokOk rd f st t0 ∧ offs.length = k ∧
      cells.length = claimCells * k ∧ (∀ j < k, ChildClaimAt rd ent reg marks lastg j (offs.getD j 0) cells) ∧
      ChainR rd t0 (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true [d0, d1]
  | _, _ => False

theorem ChildLastM.at {k f : ℕ} {args rets : List E} (hm : ChildLastM k f rd args rets) :
    ∃ offs cells, ChildLastAt k f rd offs cells args rets := by
  match args, rets, hm with
  | [_, _, _, _, _], [_, _], ⟨t0, htok, offs, cells, h⟩ => exact ⟨offs, cells, t0, htok, h⟩

/-- **`ChildLastAt` gives `cclRef`'s commands at a valuation naming the offsets `offs`.** -/
theorem cclRef_bwdAt {k f : ℕ} {offs cells args rets : List E} (hm : ChildLastAt k f rd offs cells args rets) :
    ∃ ρ : CcName → E, (∀ j, ρ (.off j) = offs.getD j 0) ∧ (cclRef k f).params.map ρ = args ∧
      Cmd.SatList rd ρ (cclRef k f).body ∧ (cclRef k f).rets.map (Tm.eval ρ) = rets := by
  obtain ⟨st, ent, reg, marks, lastg, d0, d1, rfl, rfl⟩ : ∃ st ent reg marks lastg d0 d1,
      args = [st, ent, reg, marks, lastg] ∧ rets = [d0, d1] := by
    match args, rets, hm with
    | [st, ent, reg, marks, lastg], [d0, d1], _ => exact ⟨st, ent, reg, marks, lastg, d0, d1, rfl, rfl⟩
  obtain ⟨t0, htok, hlo, hl, hcl, hch⟩ := hm
  by_cases hk : k = 0
  · subst hk
    have hc : cells = [] := List.eq_nil_of_length_eq_zero hl
    have ho : offs = [] := List.eq_nil_of_length_eq_zero hlo
    subst hc ho
    by_cases hf : f = 1
    · have ht0 : t0 = none := by simpa [TokOk, hf] using htok
      subst ht0
      obtain ⟨g, hg⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (CcName.run j)) (msg := [])
        (out := [.v (.out 0), .v (.out 1)]) rfl hch (by simp)
      let ρ : CcName → E := fun
        | .st => st | .ent => ent | .reg => reg | .marks => marks | .lastg => lastg
        | .run j => g j | .out j => if j = 0 then d0 else d1 | _ => 0
      refine ⟨ρ, fun _ => rfl, rfl, ?_, rfl⟩
      have hb : (cclRef 0 f).body = sponge (fun j => .v (.run j)) [] 0 [.v (.out 0), .v (.out 1)] := by
        simp [cclRef, hf]
      rw [hb]
      exact hg ρ rfl rfl fun _ => rfl
    · obtain ⟨g, hg⟩ := chainC_of_chainR (t0 := cclT f) (tk := fun j => .v (CcName.run j))
        (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)])
        (chain_zero.mpr hch) (by simp)
      let ρ : CcName → E := fun
        | .st => st | .ent => ent | .reg => reg | .marks => marks | .lastg => lastg | .tok => tokOf t0
        | .run j => g j | .out j => if j = 0 then d0 else d1 | _ => 0
      obtain ⟨htk, hT⟩ := cclTok_bwd (ρ := ρ) htok rfl
      refine ⟨ρ, fun _ => rfl, rfl, ?_, rfl⟩
      have hb : (cclRef 0 f).body = cclTok f ++ chainC (cclT f) (fun j => .v (.run j))
          ((padCells [0] 0).map Tm.const) 1 true [.v (.out 0), .v (.out 1)] := by
        simp [cclRef, hf]
      rw [hb, Cmd.satList_append]
      exact ⟨htk, hg ρ hT (const_eval ρ _) rfl fun _ => rfl⟩
  · choose y t1 t2 hy using fun j (hj : j < k) => (hcl j hj).1
    let ry : ℕ → E := fun j => if hj : j < k then y j hj else 0
    let rt1 : ℕ → E := fun j => if hj : j < k then t1 j hj else 0
    let rt2 : ℕ → E := fun j => if hj : j < k then t2 j hj else 0
    obtain ⟨g, hg⟩ := chainC_of_chainR (t0 := cclT f) (tk := fun j => .v (CcName.run j))
      (P := appR (cclMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const))
      (out := [.v (.out 0), .v (.out 1)]) hch (by simp)
    let ρ : CcName → E := fun
      | .st => st | .ent => ent | .reg => reg | .marks => marks | .lastg => lastg | .tok => tokOf t0
      | .off j => offs.getD j 0 | .ry j => ry j | .rt1 j => rt1 j | .rt2 j => rt2 j
      | .cell i => cells.getD i 0 | .run j => g j | .out j => if j = 0 then d0 else d1
    obtain ⟨htk, hT⟩ := cclTok_bwd (ρ := ρ) htok rfl
    refine ⟨ρ, fun _ => rfl, rfl, ?_, rfl⟩
    show Cmd.SatList rd ρ (if k = 0 then _ else _)
    rw [ite_eq_right hk, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll]
    refine ⟨⟨fun j _ hj => ?_, htk⟩, hg ρ hT ?_ rfl fun _ => rfl⟩
    · rw [cclClaim_iff]
      obtain ⟨-, hmark, hcell⟩ := hcl j hj
      refine ⟨?_, hmark, fun c hc => hcell c hc⟩
      simp only [ρ, ry, rt1, rt2, dite_eq_left hj]
      exact hy j hj
    · rw [cclPad_eval]
      exact congrArg (padCells · _) (cells_of cells _ hl)

/-- **`child_claim_list_last`'s meaning gives its reference function's relation.** -/
theorem cclRef_bwd {k f : ℕ} {args rets : List E} (hm : ChildLastM k f rd args rets) :
    (cclRef k f).Sem rd args rets := by
  obtain ⟨offs, cells, h⟩ := hm.at
  obtain ⟨ρ, -, hp, hs, hr⟩ := cclRef_bwdAt h
  exact ⟨ρ, hp, hs, hr⟩

/-- **`child_claim_list_last`'s reference function is its meaning.** -/
theorem cclRef_sem (k f : ℕ) (rd : Reader) (args rets : List E) :
    (cclRef k f).Sem rd args rets ↔ ChildLastM k f rd args rets :=
  ⟨cclRef_fwd, cclRef_bwd⟩

end
end LeanVM.Guest.B1.Digest
