/-
  LeanVM.Guest.B1.Digest.ClaimChainRef

  `claim_list_chain`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.ChainLoop
public import LeanVM.Guest.B1.Digest.ClaimTail
import Mathlib.Data.List.GetD

/-!
# `claim_list_chain(entries, n_g, bigs, groups, rest)`, from its source

`(chRef W)` is `claim_list_chain` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`). Its record chain `chain` is a heap buffer (a hint), its first record
written zero (`zero_state`, `zeroLoads`); `mid = chain · bigs^KECCAK_STATE`, `last = mid ·
groups^KECCAK_STATE`, and the claims after the big frames and after the groups are at `entries ·
bigs^(CLAIM_CELLS CLAIM_BIG)` and `· groups^(CLAIM_CELLS CLAIM_GROUP)`. The big frames' loop from
`1` on `chain`, the groups' loop from `1` on `mid`, and `claim_list_tail` from `last`. Last, `bigs`,
`groups`, `rest` and `n_g` are read through (`assert_gpow`) and `bigs^CLAIM_BIG · groups^CLAIM_GROUP ·
rest = n_g`. `chRef_sem` is its meaning `ClaimChainM W`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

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
def chMidE (nc : ℕ) : Tm ChName := .mul (.v .e) ((Tm.v .b).powC (nc * claimBig))

/-- `last = mid · groups^KECCAK_STATE`. -/
def chLast : Tm ChName := .mul chMid ((Tm.v .g).powC keccakState)

/-- The claims after the groups, `mid_entries · groups^(CLAIM_CELLS CLAIM_GROUP)`. -/
def chLastE (nc : ℕ) : Tm ChName := .mul (chMidE nc) ((Tm.v .g).powC (nc * claimGroup))

/-- `1`. -/
def chOne : Tm ChName := .const (word 1 0)

/-- A loop's call from `x` over `n` frames, claims from `ent`, records from `c`, unless `x + n = 0`
(no frame). -/
def chLoop (f : FnId) (x n ent c : Tm ChName) : Cmd ChName :=
  .ifNz (.add x n) [] [.call f (fun rd => coreProgram.Rel rd f) [x, n, ent, c] []]

/-- **`claim_list_chain(entries, n_g, bigs, groups, rest)`.** -/
def chRef (W : ListFns) : Func ChName where
  params := [.e, .ng, .b, .g, .r]
  body := zeroLoads (.v .chain) ++
    [chLoop W.chainLoop0 chOne (.v .b) (.v .e) (.v .chain),
      chLoop W.chainLoop1 chOne (.v .g) (chMidE W.cells) chMid,
      .call W.tail (ClaimTailM W.cells) [chLast, chLastE W.cells, .v .r] [.v .d0, .v .d1],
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
def ClaimChainAt (W : ListFns) (rd : Reader) (chain : E) : List E → List E → Prop
  | [e, ng, b, g, r], [d0, d1] => RecAt rd chain zeroRec ∧
      LoopCallM rd W.chainLoop0 1 b e chain ∧
      LoopCallM rd W.chainLoop1 1 g (e * b ^ (W.cells * claimBig))
        (chain * b ^ keccakState) ∧
      ClaimTailM W.cells rd [chain * b ^ keccakState * g ^ keccakState,
        e * b ^ (W.cells * claimBig) * g ^ (W.cells * claimGroup), r] [d0, d1] ∧
      (∃ t, LoadHolds rd b 0 t) ∧ (∃ t, LoadHolds rd g 0 t) ∧ (∃ t, LoadHolds rd r 0 t) ∧
      b ^ claimBig * g ^ claimGroup * r = ng ∧ ∃ t, LoadHolds rd ng 0 t
  | _, _ => False

/-- `ClaimChainAt` at some record chain. -/
def ClaimChainM (W : ListFns) (rd : Reader) (args rets : List E) : Prop :=
  ∃ chain, ClaimChainAt W rd chain args rets

variable {rd : Reader}

private theorem pw (ρ : ChName → E) (x : ChName) (k : ℕ) (hk : 1 ≤ k) :
    ((Tm.v x).powC k).eval ρ = ρ x ^ k := Tm.powC_eval ρ _ hk

/-- The terms of `chRef` at a valuation. -/
theorem ch_evals (hnc : 1 ≤ nc) (ρ : ChName → E) :
    chMid.eval ρ = ρ .chain * ρ .b ^ keccakState ∧
      (chMidE nc).eval ρ = ρ .e * ρ .b ^ (nc * claimBig) ∧
      chLast.eval ρ = ρ .chain * ρ .b ^ keccakState * ρ .g ^ keccakState ∧
      (chLastE nc).eval ρ = ρ .e * ρ .b ^ (nc * claimBig) * ρ .g ^ (nc * claimGroup) ∧
      chOne.eval ρ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, word_one⟩
  · rw [chMid, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [chMidE, Tm.eval, pw ρ .b _ (Nat.mul_pos hnc (by decide))]; rfl
  · rw [chLast, Tm.eval, chMid, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl
  · rw [chLastE, Tm.eval, chMidE, Tm.eval, pw ρ .b _ (Nat.mul_pos hnc (by decide)),
      pw ρ .g _ (Nat.mul_pos hnc (by decide))]; rfl

private theorem chLoop_iff (ρ : ChName → E) (f : FnId) (x n ent c : Tm ChName) :
    Cmd.Sat rd ρ (chLoop f x n ent c) ↔ LoopCallM rd f (x.eval ρ) (n.eval ρ) (ent.eval ρ) (c.eval ρ) := by
  simp only [chLoop, Cmd.Sat, Cmd.SatList, and_true, Tm.eval, List.map_cons, List.map_nil, LoopCallM]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ => trivial, h.2⟩⟩

/-- **`chRef`'s commands are `ClaimChainAt`** at the valuation's record chain. -/
theorem chRef_body_iff (hW : W ∈ listFnsAll) (ρ : ChName → E) :
    Cmd.SatList rd ρ (chRef W).body ↔ ClaimChainAt W rd (ρ .chain) [ρ .e, ρ .ng, ρ .b, ρ .g, ρ .r]
      [ρ .d0, ρ .d1] ∧ LoadHolds rd (ρ .b) 0 (ρ .tb) ∧ LoadHolds rd (ρ .g) 0 (ρ .tg) ∧
        LoadHolds rd (ρ .r) 0 (ρ .tr) ∧ LoadHolds rd (ρ .ng) 0 (ρ .tn) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := ch_evals (ListFns.cells_pos W hW) ρ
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
theorem chRef_fwd (hW : W ∈ listFnsAll) {args rets : List E} (h : (chRef W).Sem rd args rets) :
    ClaimChainM W rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  exact ⟨ρ .chain, ((chRef_body_iff hW ρ).mp hb).1⟩

end
end LeanVM.Guest.B1.Digest
