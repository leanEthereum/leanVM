/-
  Guest.Functions.Digest.ClaimChainRef

  `claim_list_chain`'s reference function and its meaning.
-/

module

public import Guest.Functions.Digest.ChainLoop
public import Guest.Functions.Digest.ClaimTail
import Mathlib.Data.List.GetD

/-!
# `claim_list_chain(entries, n_g, bigs, groups, rest)`, from its source

`chRef` is `claim_list_chain` of `guests/lean_ethereum.py` read line by line
(`Guest.Ref.Lang`). Its record chain `chain` is a heap buffer (a hint), its first record
written zero (`zero_state`, `zeroLoads`); `mid = chain · bigs^KECCAK_STATE`, `last = mid ·
groups^KECCAK_STATE`, and the claims after the big frames and after the groups are at `entries ·
bigs^(CLAIM_CELLS CLAIM_BIG)` and `· groups^(CLAIM_CELLS CLAIM_GROUP)`. The big frames' loop from
`1` on `chain`, the groups' loop from `1` on `mid`, and `claim_list_tail` from `last`. Last, `bigs`,
`groups`, `rest` and `n_g` are read through (`assert_gpow`) and `bigs^CLAIM_BIG · groups^CLAIM_GROUP ·
rest = n_g`. `chRef_sem` is its meaning `ClaimChainM`.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters (gen)
open Common.Parameters

@[expose] public section

/-- The names of `claim_list_chain`. -/
inductive ChName where
  | e | ng | b | g | r | chain | tb | tg | tr | tn | d0 | d1
  deriving DecidableEq

instance : Coded ChName where
  code
    | .e => 0
    | .ng => 1
    | .b => 2
    | .g => 3
    | .r => 4
    | .chain => 5
    | .tb => 6
    | .tg => 7
    | .tr => 8
    | .tn => 9
    | .d0 => 10
    | .d1 => 11

/-- `mid = chain · bigs^KECCAK_STATE`. -/
def chMid : Tm ChName := .mul (.v .chain) ((Tm.v .b).powC keccakState)

/-- The claims after the big frames, `entries · bigs^(CLAIM_CELLS CLAIM_BIG)`. -/
def chMidE : Tm ChName := .mul (.v .e) ((Tm.v .b).powC (claimCells * claimBig))

/-- `last = mid · groups^KECCAK_STATE`. -/
def chLast : Tm ChName := .mul chMid ((Tm.v .g).powC keccakState)

/-- The claims after the groups, `mid_entries · groups^(CLAIM_CELLS CLAIM_GROUP)`. -/
def chLastE : Tm ChName := .mul chMidE ((Tm.v .g).powC (claimCells * claimGroup))

/-- `1`. -/
def chOne : Tm ChName := .const (word 1 0)

/-- A loop's call from `x` over `n` frames, claims from `ent`, records from `c`, unless `x + n = 0`
(no frame). -/
def chLoop (f : FnId) (x n ent c : Tm ChName) : Cmd ChName :=
  .ifNz (.add x n) [] [.call f (fun rd => coreProgram.Rel rd f) [x, n, ent, c] []]

/-- **`claim_list_chain(entries, n_g, bigs, groups, rest)`.** -/
def chRef : Func ChName where
  params := [.e, .ng, .b, .g, .r]
  body := zeroLoads (.v .chain) ++
    [chLoop fn_idx% «claim_list_chain_loop0» chOne (.v .b) (.v .e) (.v .chain),
      chLoop fn_idx% «claim_list_chain_loop1» chOne (.v .g) chMidE chMid,
      .call fn_idx% «claim_list_tail» ClaimTailM [chLast, chLastE, .v .r] [.v .d0, .v .d1],
      .load (.v .tb) (.v .b) 0, .load (.v .tg) (.v .g) 0, .load (.v .tr) (.v .r) 0,
      .eq (.mul (.mul ((Tm.v .b).powC claimBig) ((Tm.v .g).powC claimGroup)) (.v .r)) (.v .ng),
      .load (.v .tn) (.v .ng) 0]
  rets := [.v .d0, .v .d1]

/-- A loop's call: unless `x + n = 0`, the loop's relation. -/
def LoopCallM (rd : Reader) (f : FnId) (x n ent c : E) : Prop :=
  IsInK (x + n) ∧ (x + n ≠ 0 → coreProgram.Rel rd f [x, n, ent, c] [])

/-- **`claim_list_chain(entries, n_g, bigs, groups, rest)`'s meaning**: a record chain `chain`
holding the zero state, the big frames' loop from `1` on it, the groups' loop from `1` on `mid =
chain · bigs^KECCAK_STATE`, the tail (`ClaimTailM`) from `last = mid · groups^KECCAK_STATE`;
`bigs`, `groups`, `rest`, `n_g` addresses of the memory and `bigs^CLAIM_BIG · groups^CLAIM_GROUP ·
rest = n_g`. -/
def ClaimChainAt (rd : Reader) (chain : E) : List E → List E → Prop
  | [e, ng, b, g, r], [d0, d1] => RecAt rd chain zeroRec ∧
      LoopCallM rd fn_idx% «claim_list_chain_loop0» 1 b e chain ∧
      LoopCallM rd fn_idx% «claim_list_chain_loop1» 1 g (e * b ^ (claimCells * claimBig))
        (chain * b ^ keccakState) ∧
      ClaimTailM rd [chain * b ^ keccakState * g ^ keccakState,
        e * b ^ (claimCells * claimBig) * g ^ (claimCells * claimGroup), r] [d0, d1] ∧
      (∃ t, LoadHolds rd b 0 t) ∧ (∃ t, LoadHolds rd g 0 t) ∧ (∃ t, LoadHolds rd r 0 t) ∧
      b ^ claimBig * g ^ claimGroup * r = ng ∧ ∃ t, LoadHolds rd ng 0 t
  | _, _ => False

/-- `ClaimChainAt` at some record chain. -/
def ClaimChainM (rd : Reader) (args rets : List E) : Prop := ∃ chain, ClaimChainAt rd chain args rets

variable {rd : Reader}

private theorem pw (ρ : ChName → E) (x : ChName) (k : ℕ) (hk : 1 ≤ k) :
    ((Tm.v x).powC k).eval ρ = ρ x ^ k := Tm.powC_eval ρ _ hk

/-- The terms of `chRef` at a valuation. -/
theorem ch_evals (ρ : ChName → E) :
    chMid.eval ρ = ρ .chain * ρ .b ^ keccakState ∧
      chMidE.eval ρ = ρ .e * ρ .b ^ (claimCells * claimBig) ∧
      chLast.eval ρ = ρ .chain * ρ .b ^ keccakState * ρ .g ^ keccakState ∧
      chLastE.eval ρ = ρ .e * ρ .b ^ (claimCells * claimBig) * ρ .g ^ (claimCells * claimGroup) ∧
      chOne.eval ρ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, word_one⟩
  · rw [chMid, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [chMidE, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [chLast, Tm.eval, chMid, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl
  · rw [chLastE, Tm.eval, chMidE, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl

private theorem chLoop_iff (ρ : ChName → E) (f : FnId) (x n ent c : Tm ChName) :
    Cmd.Sat rd ρ (chLoop f x n ent c) ↔ LoopCallM rd f (x.eval ρ) (n.eval ρ) (ent.eval ρ) (c.eval ρ) := by
  simp only [chLoop, Cmd.Sat, Cmd.SatList, and_true, Tm.eval, List.map_cons, List.map_nil, LoopCallM]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ => trivial, h.2⟩⟩

/-- **`chRef`'s commands are `ClaimChainAt`** at the valuation's record chain. -/
theorem chRef_body_iff (ρ : ChName → E) :
    Cmd.SatList rd ρ chRef.body ↔ ClaimChainAt rd (ρ .chain) [ρ .e, ρ .ng, ρ .b, ρ .g, ρ .r]
      [ρ .d0, ρ .d1] ∧ LoadHolds rd (ρ .b) 0 (ρ .tb) ∧ LoadHolds rd (ρ .g) 0 (ρ .tg) ∧
        LoadHolds rd (ρ .r) 0 (ρ .tr) ∧ LoadHolds rd (ρ .ng) 0 (ρ .tn) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := ch_evals ρ
  simp only [chRef, Cmd.satList_append, zeroLoads_iff, Cmd.satList_cons, Cmd.satList_nil, and_true,
    chLoop_iff, e1, e2, e5]
  simp only [Cmd.Sat, Tm.eval, List.map_cons, List.map_nil, e3, e4, pw ρ .b claimBig (by decide),
    pw ρ .g claimGroup (by decide), ClaimChainAt]
  constructor
  · rintro ⟨hz, h0, h1, ht, htb, htg, htr, heq, htn⟩
    exact ⟨⟨hz, h0, h1, ht, ⟨_, htb⟩, ⟨_, htg⟩, ⟨_, htr⟩, heq, _, htn⟩, htb, htg, htr, htn⟩
  · rintro ⟨⟨hz, h0, h1, ht, -, -, -, heq, -⟩, htb, htg, htr, htn⟩
    exact ⟨hz, h0, h1, ht, htb, htg, htr, heq, htn⟩

/-- **`chRef`'s relation gives its meaning.** -/
theorem chRef_fwd {args rets : List E} (h : chRef.Sem rd args rets) : ClaimChainM rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  exact ⟨ρ .chain, ((chRef_body_iff ρ).mp hb).1⟩

/-- **`ClaimChainM` gives `chRef`'s relation.** -/
theorem chRef_bwd {args rets : List E} (h : ClaimChainM rd args rets) : chRef.Sem rd args rets := by
  obtain ⟨chain, h⟩ := h
  match args, rets, h with
  | [e, ng, b, g, r], [d0, d1], h =>
    obtain ⟨-, -, -, -, ⟨tb, htb⟩, ⟨tg, htg⟩, ⟨tr, htr⟩, -, tn, htn⟩ := id h
    let ρ : ChName → E := fun
      | .e => e | .ng => ng | .b => b | .g => g | .r => r | .chain => chain
      | .tb => tb | .tg => tg | .tr => tr | .tn => tn | .d0 => d0 | .d1 => d1
    exact ⟨ρ, rfl, (chRef_body_iff ρ).mpr ⟨h, htb, htg, htr, htn⟩, rfl⟩

end
end LeanVM.Guest.Functions.Digest
