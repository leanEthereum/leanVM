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

`chRef` is `claim_list_chain` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`). Its record chain `chain` is a heap buffer (a hint); `mid = chain ·
bigs^KECCAK_STATE`, `last = mid · groups^KECCAK_STATE`, and the claims after the big frames and
after the groups are at `entries · bigs^(CLAIM_CELLS CLAIM_BIG)` and `· groups^(CLAIM_CELLS
CLAIM_GROUP)`. With `bigs ≠ 1`, the first big frame hashed fresh, its token in the record after
`chain` (`chFrame`), then the big frames' loop from `g` on `chain`, the groups' loop from `1` on
`mid`, and `claim_list_tail__L0` from `last`. With `bigs = 1` and `groups ≠ 1`, the first group
frame, the groups' loop from `g` on `chain`, and `claim_list_tail__L0`. With both `1`,
`claim_list_tail__L1` (fresh). Last, `bigs`, `groups`, `rest` and `n_g` are read through
(`assert_gpow`) and `bigs^CLAIM_BIG · groups^CLAIM_GROUP · rest = n_g`. `chRef_sem` is its meaning
`ClaimChainM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of `claim_list_chain`. Branch `br`: `0` fresh, `1` after the first group, `2` after
the big frames. -/
inductive ChName where
  | e | ng | b | g | r | chain | tb | tg | tr | tn | d0 | d1
  | res (br j : ℕ)
  | cell (br i : ℕ) | run (br j : ℕ) | out (br j : ℕ)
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
    | .res br j => 16 * j + 12 + br
    | .cell br i => 16 * i + 16 + br
    | .run br j => 16 * j + 20 + br
    | .out br j => 16 * j + 24 + br

/-- `mid = chain · bigs^KECCAK_STATE`. -/
def chMid : Tm ChName := .mul (.v .chain) ((Tm.v .b).powC keccakState)

/-- The claims after the big frames, `entries · bigs^(CLAIM_CELLS CLAIM_BIG)`. -/
def chMidE : Tm ChName := .mul (.v .e) ((Tm.v .b).powC (claimCells * claimBig))

/-- `last = mid · groups^KECCAK_STATE`. -/
def chLast : Tm ChName := .mul chMid ((Tm.v .g).powC keccakState)

/-- The claims after the groups, `mid_entries · groups^(CLAIM_CELLS CLAIM_GROUP)`. -/
def chLastE : Tm ChName := .mul chMidE ((Tm.v .g).powC (claimCells * claimGroup))

/-- `1`, `g`. -/
def chOne : Tm ChName := .const (word 1 0)
/-- See `chOne`. -/
def chGen : Tm ChName := .const (word 2 0)

/-- The first frame's `n` claim cells. -/
def chMsg (br n : ℕ) : List (Tm ChName) := (List.range n).map fun i => .v (.cell br i)

/-- **The first frame** (`claim_frame(entries, G, chain · g^KECCAK_STATE, chain, 1)`): its cells
read at `entries`, their `nb` whole blocks hashed fresh, the token stored in the record after
`chain`. -/
def chFrame (br G nb : ℕ) : List (Cmd ChName) :=
  unroll 0 (claimCells * G) (fun i => [.load (.v (.cell br i)) (.v .e) i]) ++
    chainC none (fun j => .v (.run br j)) (chMsg br (claimCells * G)) nb false
      [.v (.out br 0), .v (.out br 1), .v (.out br 2)] ++
    [.load (.v (.out br 2)) (.v .chain) (keccakState + fsToken)]

/-- The tail in branch `br` at `fresh = f`, its digest returned. -/
def chTail (br f : ℕ) : List (Cmd ChName) :=
  [.call (if f = 1 then fn_idx% «claim_list_tail__L1» else fn_idx% «claim_list_tail__L0») (ClaimTailM f)
      [chLast, chLastE, .v .r] [.v (.res br 0), .v (.res br 1)],
    .eq (.v .d0) (.v (.res br 0)), .eq (.v .d1) (.v (.res br 1))]

/-- A loop's call from `x` over `n` records from `c`, claims from `ent`, unless `x · ... = n` at
once. -/
def chLoop (f : FnId) (x n c ent : Tm ChName) : Cmd ChName :=
  .ifNz (.add x n) [] [.call f (fun rd => coreProgram.Rel rd f) [x, n, c, ent] []]

/-- **`claim_list_chain(entries, n_g, bigs, groups, rest)`.** -/
def chRef : Func ChName where
  params := [.e, .ng, .b, .g, .r]
  body := [.ifNz (.add (.v .b) chOne)
      [.ifNz (.add (.v .g) chOne) (chTail 0 1)
        (chFrame 1 claimGroup 4 ++
          [chLoop fn_idx% «claim_list_chain_loop0» chGen (.v .g) (.v .chain) (.v .e)] ++ chTail 1 0)]
      (chFrame 2 claimBig 32 ++
        [chLoop fn_idx% «claim_list_chain_loop1» chGen (.v .b) (.v .chain) (.v .e),
          chLoop fn_idx% «claim_list_chain_loop2» chOne (.v .g) chMid chMidE] ++ chTail 2 0),
    .load (.v .tb) (.v .b) 0, .load (.v .tg) (.v .g) 0, .load (.v .tr) (.v .r) 0,
    .eq (.mul (.mul ((Tm.v .b).powC claimBig) ((Tm.v .g).powC claimGroup)) (.v .r)) (.v .ng),
    .load (.v .tn) (.v .ng) 0]
  rets := [.v .d0, .v .d1]

/-- A loop's call: unless `x + n = 0`, the loop's relation. -/
def LoopCallM (rd : Reader) (f : FnId) (x n c ent : E) : Prop :=
  IsInK (x + n) ∧ (x + n ≠ 0 → coreProgram.Rel rd f [x, n, c, ent] [])

/-- **`claim_list_chain(entries, n_g, bigs, groups, rest)`'s meaning**: a record chain `chain`; at
`bigs ≠ 1` the first big frame fresh into `chain`, the big frames' loop from `g` and the groups'
loop from `1` on `mid = chain · bigs^KECCAK_STATE`, the tail (`ClaimTailM 0`) from `last = mid ·
groups^KECCAK_STATE`; at `bigs = 1`, `groups ≠ 1`, the first group frame, the groups' loop from
`g`, the tail from `last`; at both `1`, the fresh tail (`ClaimTailM 1`); `bigs`, `groups`, `rest`,
`n_g` addresses of the memory and `bigs^CLAIM_BIG · groups^CLAIM_GROUP · rest = n_g`. -/
def ClaimChainAt (rd : Reader) (chain : E) : List E → List E → Prop
  | [e, ng, b, g, r], [d0, d1] => IsInK (b + 1) ∧
      (b + 1 = 0 → IsInK (g + 1) ∧
        (g + 1 = 0 → ClaimTailM 1 rd [chain * b ^ keccakState * g ^ keccakState,
          e * b ^ (claimCells * claimBig) * g ^ (claimCells * claimGroup), r] [d0, d1]) ∧
        (g + 1 ≠ 0 → FrameChainM claimGroup 4 rd chain e none ∧
          LoopCallM rd fn_idx% «claim_list_chain_loop0» gen g chain e ∧
          ClaimTailM 0 rd [chain * b ^ keccakState * g ^ keccakState,
            e * b ^ (claimCells * claimBig) * g ^ (claimCells * claimGroup), r] [d0, d1])) ∧
      (b + 1 ≠ 0 → FrameChainM claimBig 32 rd chain e none ∧
        LoopCallM rd fn_idx% «claim_list_chain_loop1» gen b chain e ∧
        LoopCallM rd fn_idx% «claim_list_chain_loop2» 1 g (chain * b ^ keccakState)
          (e * b ^ (claimCells * claimBig)) ∧
        ClaimTailM 0 rd [chain * b ^ keccakState * g ^ keccakState,
          e * b ^ (claimCells * claimBig) * g ^ (claimCells * claimGroup), r] [d0, d1]) ∧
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
      chOne.eval ρ = 1 ∧ chGen.eval ρ = gen := by
  refine ⟨?_, ?_, ?_, ?_, word_one, word_gen⟩
  · rw [chMid, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [chMidE, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [chLast, Tm.eval, chMid, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl
  · rw [chLastE, Tm.eval, chMidE, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl

private theorem chMsg_eval (ρ : ChName → E) (br n : ℕ) :
    (chMsg br n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell br i) := by
  simp [chMsg, Tm.eval]

/-- A first frame calls no function. -/
theorem chFrame_callsOk {C : CallRel} (br G nb : ℕ) : Cmd.CallsOk C rd (chFrame br G nb) := by
  simp only [chFrame, chainC, Cmd.callsOk_append, Cmd.callsOk_unroll]
  exact ⟨⟨fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩, trivial, trivial⟩

/-- **A first frame's commands are its meaning.** -/
theorem chFrame_fwd {ρ : ChName → E} {br G nb : ℕ} (h : Cmd.SatList rd ρ (chFrame br G nb)) :
    FrameChainM G nb rd (ρ .chain) (ρ .e) none := by
  rw [chFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll] at h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at h
  obtain ⟨⟨hr, hc⟩, hs⟩ := h
  refine ⟨(List.range (claimCells * G)).map fun i => ρ (.cell br i), by simp, fun i hi => ?_,
    ρ (.out br 0), ρ (.out br 1), ρ (.out br 2), ?_, hs⟩
  · have := hr i (Nat.zero_le _) (by simpa using hi)
    simpa using this
  · have := chainC_chainR hc
    rwa [chMsg_eval] at this

private theorem chTail_fwd {ρ : ChName → E} {br f : ℕ} (h : Cmd.SatList rd ρ (chTail br f)) :
    ClaimTailM f rd [chLast.eval ρ, chLastE.eval ρ, ρ .r] [ρ .d0, ρ .d1] := by
  simp only [chTail, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, List.map_cons,
    List.map_nil] at h
  obtain ⟨hc, h0, h1⟩ := h
  rw [h0, h1]; exact hc

private theorem chLoop_fwd {ρ : ChName → E} {f : FnId} {x n c ent : Tm ChName}
    (h : Cmd.SatList rd ρ [chLoop f x n c ent]) :
    LoopCallM rd f (x.eval ρ) (n.eval ρ) (c.eval ρ) (ent.eval ρ) := by
  simp only [chLoop, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, List.map_cons,
    List.map_nil] at h
  exact ⟨h.1, h.2.2⟩

/-- **`chRef`'s relation gives its meaning.** -/
theorem chRef_fwd {args rets : List E} (h : chRef.Sem rd args rets) : ClaimChainM rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ch_evals ρ
  simp only [chRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval,
    pw ρ .b claimBig (by decide), pw ρ .g claimGroup (by decide)] at hb
  obtain ⟨⟨hKb, hb1, hbn⟩, htb, htg, htr, heq, htn⟩ := hb
  refine ⟨ρ .chain, hKb, fun hb0 => ?_, fun hb0 => ?_, ⟨_, htb⟩, ⟨_, htg⟩, ⟨_, htr⟩, heq, _, htn⟩
  · obtain ⟨hKg, hg1, hgn⟩ := hb1 hb0
    rw [e5] at hKg hg1 hgn
    refine ⟨hKg, fun hg0 => ?_, fun hg0 => ?_⟩
    · have := chTail_fwd (hg1 hg0)
      rwa [e3, e4] at this
    · have h := hgn hg0
      rw [Cmd.satList_append, Cmd.satList_append] at h
      obtain ⟨⟨hf, hl⟩, ht⟩ := h
      have hl' := chLoop_fwd hl
      have ht' := chTail_fwd ht
      rw [e6] at hl'
      rw [e3, e4] at ht'
      exact ⟨chFrame_fwd hf, hl', ht'⟩
  · have h := hbn hb0
    rw [Cmd.satList_append, Cmd.satList_append] at h
    obtain ⟨⟨hf, hl⟩, ht⟩ := h
    rw [show ∀ a b : Cmd ChName, [a, b] = [a] ++ [b] from fun _ _ => rfl, Cmd.satList_append] at hl
    have hl1 := chLoop_fwd hl.1
    have hl2 := chLoop_fwd hl.2
    have ht' := chTail_fwd ht
    rw [e6] at hl1
    rw [e5, e1, e2] at hl2
    rw [e3, e4] at ht'
    exact ⟨chFrame_fwd hf, hl1, hl2, ht'⟩

/-! ## Backward -/

/-- A first frame's commands from its meaning, for words of its cells, token run and outputs. -/
private theorem chFrame_bwd {G nb : ℕ} {chain e : E} (h : FrameChainM G nb rd chain e none) (br : ℕ) :
    ∃ (cells : List E) (run : ℕ → E) (out : List E), ∀ ρ : ChName → E, ρ .chain = chain →
      ρ .e = e → (∀ i, ρ (.cell br i) = cells.getD i 0) → (∀ j, ρ (.run br j) = run j) →
      (∀ j, ρ (.out br j) = out.getD j 0) → Cmd.SatList rd ρ (chFrame br G nb) := by
  obtain ⟨cells, hl, hrd, o0, o1, t, hch, hst⟩ := h
  obtain ⟨f, hf⟩ := chainC_of_chainR (t0 := (none : Option (Tm ChName))) (tk := fun j => .v (.run br j))
    (P := chMsg br (claimCells * G)) (out := [.v (.out br 0), .v (.out br 1), .v (.out br 2)]) hch
    (by simp)
  refine ⟨cells, f, [o0, o1, t], fun ρ hc he hcell hrun hout => ?_⟩
  rw [chFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨fun i _ hi => ?_, hf ρ rfl ?_ ?_ fun j => hrun j⟩, ?_⟩
  · have := hrd i (by omega)
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, he, hcell]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < cells.length by omega)]
      using this
  · rw [chMsg_eval]
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [hcell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · simp [Tm.eval, hout]
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, hc, hout]
    simpa using hst

private theorem chTail_bwd {ρ : ChName → E} {br f : ℕ}
    (h : ClaimTailM f rd [chLast.eval ρ, chLastE.eval ρ, ρ .r] [ρ (.res br 0), ρ (.res br 1)])
    (h0 : ρ .d0 = ρ (.res br 0)) (h1 : ρ .d1 = ρ (.res br 1)) : Cmd.SatList rd ρ (chTail br f) := by
  simp only [chTail, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, List.map_cons,
    List.map_nil]
  exact ⟨h, h0, h1⟩

private theorem chLoop_bwd {ρ : ChName → E} {f : FnId} {x n c ent : Tm ChName}
    (h : LoopCallM rd f (x.eval ρ) (n.eval ρ) (c.eval ρ) (ent.eval ρ)) :
    Cmd.SatList rd ρ [chLoop f x n c ent] := by
  simp only [chLoop, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, List.map_cons,
    List.map_nil]
  exact ⟨h.1, fun _ => trivial, h.2⟩

/-- A valuation of `chRef`'s names: the arguments, the record chain, the read words, the digest,
one first frame's cells, token run and outputs (every branch's names reading them). -/
def chRho (e ng b g r chain tb tg tr tn d0 d1 : E) (cells : List E) (run : ℕ → E) (out : List E) :
    ChName → E
  | .e => e | .ng => ng | .b => b | .g => g | .r => r | .chain => chain
  | .tb => tb | .tg => tg | .tr => tr | .tn => tn | .d0 => d0 | .d1 => d1
  | .res _ j => [d0, d1].getD j 0
  | .cell _ i => cells.getD i 0 | .run _ j => run j | .out _ j => out.getD j 0

/-- **`ClaimChainAt` gives `chRef`'s commands** at `chRho`, its record chain `chain`. -/
theorem chRef_bwdAt {chain e ng b g r d0 d1 : E} (h : ClaimChainAt rd chain [e, ng, b, g, r] [d0, d1]) :
    ∃ tb tg tr tn cells run out,
      Cmd.SatList rd (chRho e ng b g r chain tb tg tr tn d0 d1 cells run out) chRef.body := by
  obtain ⟨hKb, hb1, hbn, ⟨tb, htb⟩, ⟨tg, htg⟩, ⟨tr, htr⟩, heq, tn, htn⟩ := h
  have key : ∀ cells run out, (b + 1 = 0 → Cmd.SatList rd
      (chRho e ng b g r chain tb tg tr tn d0 d1 cells run out)
      [.ifNz (.add (.v .g) chOne) (chTail 0 1)
        (chFrame 1 claimGroup 4 ++
          [chLoop fn_idx% «claim_list_chain_loop0» chGen (.v .g) (.v .chain) (.v .e)] ++ chTail 1 0)]) →
      (b + 1 ≠ 0 → Cmd.SatList rd (chRho e ng b g r chain tb tg tr tn d0 d1 cells run out)
        (chFrame 2 claimBig 32 ++
          [chLoop fn_idx% «claim_list_chain_loop1» chGen (.v .b) (.v .chain) (.v .e),
            chLoop fn_idx% «claim_list_chain_loop2» chOne (.v .g) chMid chMidE] ++ chTail 2 0)) →
      ∃ tb tg tr tn cells run out,
        Cmd.SatList rd (chRho e ng b g r chain tb tg tr tn d0 d1 cells run out) chRef.body := by
    intro cells run out hz hn
    obtain ⟨-, -, -, -, e5, -⟩ := ch_evals (chRho e ng b g r chain tb tg tr tn d0 d1 cells run out)
    refine ⟨tb, tg, tr, tn, cells, run, out, ⟨?_, fun h0 => hz ?_, fun h0 => hn ?_⟩, htb, htg, htr, ?_, htn,
      trivial⟩
    · show IsInK (b + Tm.eval _ chOne); rw [e5]; exact hKb
    · change b + Tm.eval _ chOne = 0 at h0; rwa [e5] at h0
    · change b + Tm.eval _ chOne ≠ 0 at h0; rwa [e5] at h0
    · show Tm.eval _ ((Tm.v ChName.b).powC claimBig) * Tm.eval _ ((Tm.v ChName.g).powC claimGroup) * r = ng
      rw [pw _ .b claimBig (by decide), pw _ .g claimGroup (by decide)]; exact heq
  by_cases hb : b + 1 = 0
  · obtain ⟨hKg, hg1, hgn⟩ := hb1 hb
    by_cases hg : g + 1 = 0
    · obtain ⟨-, -, e3, e4, e5, -⟩ := ch_evals (chRho e ng b g r chain tb tg tr tn d0 d1 [] (fun _ => 0) [])
      refine key [] (fun _ => 0) [] (fun _ => ⟨⟨?_, fun _ => chTail_bwd ?_ rfl rfl, fun h => ?_⟩, trivial⟩)
        (fun h => absurd hb h)
      · show IsInK (g + Tm.eval _ chOne); rw [e5]; exact hKg
      · rw [e3, e4]; exact hg1 hg
      · change g + Tm.eval _ chOne ≠ 0 at h; rw [e5] at h; exact absurd hg h
    · obtain ⟨hfr, hlp, ht⟩ := hgn hg
      obtain ⟨cells, run, out, hF⟩ := chFrame_bwd hfr 1
      obtain ⟨-, -, e3, e4, e5, e6⟩ := ch_evals (chRho e ng b g r chain tb tg tr tn d0 d1 cells run out)
      refine key cells run out (fun _ => ⟨⟨?_, fun h => ?_, fun _ => ?_⟩, trivial⟩) (fun h => absurd hb h)
      · show IsInK (g + Tm.eval _ chOne); rw [e5]; exact hKg
      · change g + Tm.eval _ chOne = 0 at h; rw [e5] at h; exact absurd h hg
      · rw [Cmd.satList_append, Cmd.satList_append]
        refine ⟨⟨hF _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), chLoop_bwd ?_⟩,
          chTail_bwd ?_ rfl rfl⟩
        · rw [e6]; exact hlp
        · rw [e3, e4]; exact ht
  · obtain ⟨hfr, hl1, hl2, ht⟩ := hbn hb
    obtain ⟨cells, run, out, hF⟩ := chFrame_bwd hfr 2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ch_evals (chRho e ng b g r chain tb tg tr tn d0 d1 cells run out)
    refine key cells run out (fun h => absurd h hb) (fun _ => ?_)
    rw [Cmd.satList_append, Cmd.satList_append,
      show ∀ x y : Cmd ChName, [x, y] = [x] ++ [y] from fun _ _ => rfl, Cmd.satList_append]
    refine ⟨⟨hF _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), chLoop_bwd ?_, chLoop_bwd ?_⟩,
      chTail_bwd ?_ rfl rfl⟩
    · rw [e6]; exact hl1
    · rw [e5, e1, e2]; exact hl2
    · rw [e3, e4]; exact ht

/-- **`ClaimChainM` gives `chRef`'s relation.** -/
theorem chRef_bwd {args rets : List E} (h : ClaimChainM rd args rets) : chRef.Sem rd args rets := by
  obtain ⟨chain, h⟩ := h
  match args, rets, h with
  | [_, _, _, _, _], [_, _], h =>
    obtain ⟨_, _, _, _, _, _, _, hs⟩ := chRef_bwdAt h
    exact ⟨_, rfl, hs, rfl⟩

end
end LeanVM.Guest.B1.Digest
