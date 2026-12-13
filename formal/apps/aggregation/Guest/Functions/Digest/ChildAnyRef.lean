/-
  Guest.Functions.Digest.ChildAnyRef

  `child_claim_list_any`'s reference function and its meaning.
-/

module

public import Guest.Functions.Digest.CaLoop
public import Guest.Functions.Digest.ChildLast
public import Guest.Functions.Digest.Interface
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_any(entries, region, base, limit_g, bigs, groups, rest)`, from its source

`anyRef` is `child_claim_list_any` of `guests/lean_ethereum.py` read line by line
(`Guest.Ref.Lang`): `last_g = limit_g / g`; the record chain `chain`, a heap buffer (a hint),
its first record written zero (`zero_state`); `mid = chain · bigs^KECCAK_STATE`, `last = mid ·
groups^KECCAK_STATE`, the marks after the big frames `base · bigs^CLAIM_BIG` and after the groups
`· groups^CLAIM_GROUP`. The big frames' loop from `1` on `chain` marking from `base`, the groups' loop
from `1` on `mid`, and the last claims (`child_claim_list_last__L{k}`) from `last`; `bigs` and
`groups` are read through (`assert_gpow`). `anyRef_fwd`, `anyRef_bwd`: its meaning `ChildAnyM`.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters (gen)
open Common.Parameters

@[expose] public section

/-- The names of `child_claim_list_any`. -/
inductive AnName where
  | e | reg | base | lim | b | g | r | lastg | chain | tb | tg | d0 | d1
  deriving DecidableEq

instance : Coded AnName where
  code
    | .e => 0
    | .reg => 1
    | .base => 2
    | .lim => 3
    | .b => 4
    | .g => 5
    | .r => 6
    | .lastg => 7
    | .chain => 8
    | .tb => 9
    | .tg => 10
    | .d0 => 11
    | .d1 => 12

/-- `mid = chain · bigs^KECCAK_STATE`. -/
def anMid : Tm AnName := .mul (.v .chain) ((Tm.v .b).powC keccakState)

/-- The marks after the big frames, `base · bigs^CLAIM_BIG`. -/
def anMidB : Tm AnName := .mul (.v .base) ((Tm.v .b).powC claimBig)

/-- `last = mid · groups^KECCAK_STATE`. -/
def anLast : Tm AnName := .mul anMid ((Tm.v .g).powC keccakState)

/-- The marks after the groups, `mid_base · groups^CLAIM_GROUP`. -/
def anLastB : Tm AnName := .mul anMidB ((Tm.v .g).powC claimGroup)

/-- `1`, `g`. -/
def anOne : Tm AnName := .const (word 1 0)
/-- See `anOne`. -/
def anGen : Tm AnName := .const (word 2 0)

/-- Arm `k` of the dispatch on `rest`: the call of `child_claim_list_last__L{k}`. -/
def anArm (k : ℕ) : List (Cmd AnName) :=
  [.call (cclNames.getD k 0) (ChildLastM k) [anLast, .v .e, .v .reg, anLastB, .v .lastg] [.v .d0, .v .d1]]

/-- A loop's call from `x` over `n` frames, marks from `mk`, records from `c`. -/
def anLoop (f : FnId) (x n mk c : Tm AnName) : Cmd AnName :=
  .ifNz (.add x n) [] [.call f (fun rd => coreProgram.Rel rd f) [x, n, .v .e, .v .reg, mk, .v .lastg, c] []]

/-- **`child_claim_list_any(entries, region, base, limit_g, bigs, groups, rest)`.** -/
def anyRef : Func AnName where
  params := [.e, .reg, .base, .lim, .b, .g, .r]
  body := .eq (.v .lim) (.mul (.v .lastg) anGen) :: zeroLoads (.v .chain) ++
    [anLoop fn_idx% «child_claim_list_any_loop0» anOne (.v .b) (.v .base) (.v .chain),
      anLoop fn_idx% «child_claim_list_any_loop1» anOne (.v .g) anMidB anMid,
      .match_ (.v .r) ((List.range claimGroup).map anArm),
      .load (.v .tb) (.v .b) 0, .load (.v .tg) (.v .g) 0]
  rets := [.v .d0, .v .d1]

/-- A loop's call with the claims of `entries`, `region`, `last_g`: unless `x + n = 0`, its relation. -/
def AnyCallM (rd : Reader) (f : FnId) (x n ent reg mk lastg c : E) : Prop :=
  IsInK (x + n) ∧ (x + n ≠ 0 → coreProgram.Rel rd f [x, n, ent, reg, mk, lastg, c] [])

/-- The last claims: `rest = g^k`, `k < CLAIM_GROUP`, and `ChildLastM k`. -/
def AnyTailM (rd : Reader) (last ent reg mk lastg r d0 d1 : E) : Prop :=
  ∃ k < claimGroup, r = ofK (addressOfIndex k) ∧ ChildLastM k rd [last, ent, reg, mk, lastg] [d0, d1]

/-- **`child_claim_list_any(entries, region, base, limit_g, bigs, groups, rest)`'s meaning at the
record chain `chain`**: `limit_g = last_g · g`; `chain` holds the zero state; the big frames' loop
from `1` marking from `base`, the groups' loop from `1` on `mid` marking from `base · bigs^CLAIM_BIG`,
the last claims from `last`; `bigs` and `groups` addresses of the memory. -/
def ChildAnyAt (rd : Reader) (lastg chain : E) : List E → List E → Prop
  | [e, reg, base, lim, b, g, r], [d0, d1] => lim = lastg * gen ∧ RecAt rd chain zeroRec ∧
      AnyCallM rd fn_idx% «child_claim_list_any_loop0» 1 b e reg base lastg chain ∧
      AnyCallM rd fn_idx% «child_claim_list_any_loop1» 1 g e reg (base * b ^ claimBig) lastg
        (chain * b ^ keccakState) ∧
      AnyTailM rd (chain * b ^ keccakState * g ^ keccakState) e reg (base * b ^ claimBig * g ^ claimGroup)
        lastg r d0 d1 ∧
      (∃ t, LoadHolds rd b 0 t) ∧ ∃ t, LoadHolds rd g 0 t
  | _, _ => False

/-- **`child_claim_list_any`'s meaning**: `ChildAnyAt` at some `last_g` and record chain. -/
def ChildAnyM (rd : Reader) (args rets : List E) : Prop := ∃ lastg chain, ChildAnyAt rd lastg chain args rets

variable {rd : Reader}

private theorem pw (ρ : AnName → E) (x : AnName) (k : ℕ) (hk : 1 ≤ k) :
    ((Tm.v x).powC k).eval ρ = ρ x ^ k := Tm.powC_eval ρ _ hk

theorem an_evals (ρ : AnName → E) :
    anMid.eval ρ = ρ .chain * ρ .b ^ keccakState ∧ anMidB.eval ρ = ρ .base * ρ .b ^ claimBig ∧
      anLast.eval ρ = ρ .chain * ρ .b ^ keccakState * ρ .g ^ keccakState ∧
      anLastB.eval ρ = ρ .base * ρ .b ^ claimBig * ρ .g ^ claimGroup ∧
      anOne.eval ρ = 1 ∧ anGen.eval ρ = gen := by
  refine ⟨?_, ?_, ?_, ?_, word_one, word_gen⟩
  · rw [anMid, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [anMidB, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [anLast, Tm.eval, anMid, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl
  · rw [anLastB, Tm.eval, anMidB, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl

private theorem anLoop_iff (ρ : AnName → E) (f : FnId) (x n mk c : Tm AnName) :
    Cmd.Sat rd ρ (anLoop f x n mk c) ↔
      AnyCallM rd f (x.eval ρ) (n.eval ρ) (ρ .e) (ρ .reg) (mk.eval ρ) (ρ .lastg) (c.eval ρ) := by
  simp only [anLoop, Cmd.Sat, Cmd.SatList, and_true, Tm.eval, List.map_cons, List.map_nil, AnyCallM]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ => trivial, h.2⟩⟩

private theorem anDisp_iff (ρ : AnName → E) :
    Cmd.Sat rd ρ (.match_ (.v .r) ((List.range claimGroup).map anArm)) ↔
      AnyTailM rd (anLast.eval ρ) (ρ .e) (ρ .reg) (anLastB.eval ρ) (ρ .lastg) (ρ .r) (ρ .d0) (ρ .d1) := by
  simp only [Cmd.Sat, Tm.eval, Cmd.satArms_iff, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, anArm, Cmd.satList_cons, Cmd.satList_nil, and_true, List.map_cons, List.map_nil,
    AnyTailM]
  exact ⟨fun ⟨k, hk, hw, ha⟩ => ⟨k, hk, by simpa using hw, ha⟩,
    fun ⟨k, hk, hw, ha⟩ => ⟨k, hk, by simpa using hw, ha⟩⟩

/-- **`anyRef`'s commands are `ChildAnyAt`** at the valuation's `last_g` and record chain. -/
theorem anyRef_body_iff (ρ : AnName → E) :
    Cmd.SatList rd ρ anyRef.body ↔ ChildAnyAt rd (ρ .lastg) (ρ .chain)
      [ρ .e, ρ .reg, ρ .base, ρ .lim, ρ .b, ρ .g, ρ .r] [ρ .d0, ρ .d1] ∧
      LoadHolds rd (ρ .b) 0 (ρ .tb) ∧ LoadHolds rd (ρ .g) 0 (ρ .tg) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := an_evals ρ
  have hb : anyRef.body = .eq (.v .lim) (.mul (.v .lastg) anGen) :: (zeroLoads (.v .chain) ++
      [anLoop fn_idx% «child_claim_list_any_loop0» anOne (.v .b) (.v .base) (.v .chain),
        anLoop fn_idx% «child_claim_list_any_loop1» anOne (.v .g) anMidB anMid,
        .match_ (.v .r) ((List.range claimGroup).map anArm),
        .load (.v .tb) (.v .b) 0, .load (.v .tg) (.v .g) 0]) := rfl
  rw [hb, Cmd.satList_cons, Cmd.satList_append, zeroLoads_iff]
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, anLoop_iff, anDisp_iff, e1, e2, e3, e4, e5]
  simp only [Cmd.Sat, Tm.eval, e6, ChildAnyAt]
  constructor
  · rintro ⟨hl, hz, h0, h1, ht, htb, htg⟩
    exact ⟨⟨hl, hz, h0, h1, ht, ⟨_, htb⟩, ⟨_, htg⟩⟩, htb, htg⟩
  · rintro ⟨⟨hl, hz, h0, h1, ht, -, -⟩, htb, htg⟩
    exact ⟨hl, hz, h0, h1, ht, htb, htg⟩

/-- **`anyRef`'s relation gives its meaning.** -/
theorem anyRef_fwd {args rets : List E} (h : anyRef.Sem rd args rets) : ChildAnyM rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  exact ⟨ρ .lastg, ρ .chain, ((anyRef_body_iff ρ).mp hb).1⟩

/-- **`ChildAnyM` gives `anyRef`'s relation.** -/
theorem anyRef_bwd {args rets : List E} (h : ChildAnyM rd args rets) : anyRef.Sem rd args rets := by
  obtain ⟨lastg, chain, h⟩ := h
  match args, rets, h with
  | [e, reg, base, lim, b, g, r], [d0, d1], h =>
    obtain ⟨-, -, -, -, -, ⟨tb, htb⟩, ⟨tg, htg⟩⟩ := id h
    let ρ : AnName → E := fun
      | .e => e | .reg => reg | .base => base | .lim => lim | .b => b | .g => g | .r => r
      | .lastg => lastg | .chain => chain | .tb => tb | .tg => tg | .d0 => d0 | .d1 => d1
    exact ⟨ρ, rfl, (anyRef_body_iff ρ).mpr ⟨h, htb, htg⟩, rfl⟩

end
end LeanVM.Guest.Functions.Digest
