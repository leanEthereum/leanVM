/-
  LeanVM.Guest.B1.Digest.ChainLoopRef

  The loops of `claim_list_chain`: their reference function and the meaning of one frame.
-/

module

public import LeanVM.Guest.B1.Digest.ChainRef
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Ref.Link
import Mathlib.Data.List.GetD

/-!
# A claim list's frame loop, from its source

`claim_list_chain` hashes a list's frames after its first in `mul_range` loops of `G` claims a
frame (`CLAIM_BIG`, or `CLAIM_GROUP`), `CLAIM_CELLS · G` cells in `nb` whole blocks. Frame `x`
reads the frame's cells at `entries · x^(CLAIM_CELLS G)` and the token of the record `st = chain ·
x^KECCAK_STATE` (cell `g^FS_TOKEN`); `chain_blocks` hashes the cells continuing it, the token they
end on into the next record; the loop then calls itself at `x · g` while `x · g ≠ n`.

`lpRef G nb self R` is that body read line by line (`LeanVM.Guest.Ref.Lang`), its self-call `self`;
`LoopFrameM` is the meaning of a frame, and `lpRef_semC` the body's relation with its call read
under any call relation, from which `loop_iff` gives the loop's.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of a claim-list loop's body. -/
inductive LpName where
  | x | n | chain | ent | tok
  /-- Cell `i` of the frame's claims. -/
  | cell (i : ℕ)
  /-- Cell `j` of the token run. -/
  | run (j : ℕ)
  /-- Cell `j` the last block writes. -/
  | out (j : ℕ)
  deriving DecidableEq

instance : Coded LpName where
  code
    | .x => 0
    | .n => 1
    | .chain => 2
    | .ent => 3
    | .tok => 4
    | .cell i => 4 * i + 5
    | .run j => 4 * j + 6
    | .out j => 4 * j + 7

/-- The record `chain · x^KECCAK_STATE`. -/
def lpSt : Tm LpName := .mul (.v .chain) ((Tm.v .x).powC keccakState)

/-- The frame's claims, `entries · x^(CLAIM_CELLS G)`. -/
def lpBlk (G : ℕ) : Tm LpName := .mul (.v .ent) ((Tm.v .x).powC (claimCells * G))

/-- The `n` claim cells. -/
def lpMsg (n : ℕ) : List (Tm LpName) := (List.range n).map fun i => .v (.cell i)

/-- A frame (`claim_frame`): its cells read, the record's token, their `nb` whole blocks continuing
it, the new token stored in the next record. -/
def lpFrame (G nb : ℕ) : List (Cmd LpName) :=
  unroll 0 (claimCells * G) (fun i => [.load (.v (.cell i)) (lpBlk G) i]) ++
    [.load (.v .tok) lpSt fsToken] ++
    chainC (some (.v .tok)) (fun j => .v (.run j)) (lpMsg (claimCells * G)) nb false
      [.v (.out 0), .v (.out 1), .v (.out 2)] ++
    [.load (.v (.out 2)) lpSt (keccakState + fsToken)]

/-- The next counter, `x · g`. -/
def lpNext : Tm LpName := .mul (.v .x) (.const (word 2 0))

/-- **A claim-list loop's body**, `G` claims in `nb` blocks a frame, calling itself (`self`,
relation `R`). -/
def lpRef (G nb : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func LpName where
  params := [.x, .n, .chain, .ent]
  body := lpFrame G nb ++
    [.ifNz (.add lpNext (.v .n)) [] [.call self R [lpNext, .v .n, .v .chain, .v .ent] []]]
  rets := []

/-- **A frame's hash**: `CLAIM_CELLS · G` cells at `blk`, their `nb` whole blocks continuing `t0`
(`none`: fresh), the token they end on in the record after `st`. -/
def FrameChainM (G nb : ℕ) (rd : Reader) (st blk : E) (t0 : Option E) : Prop :=
  ∃ cells : List E, cells.length = claimCells * G ∧ ReadsAt rd blk cells ∧
    ∃ o0 o1 t, ChainR rd t0 cells nb false [o0, o1, t] ∧ LoadHolds rd st (keccakState + fsToken) t

/-- **Frame `x` of a claim-list loop**: the record `chain · x^KECCAK_STATE`'s token `tok`, and the
frame's hash continuing it. -/
def LoopFrameM (G nb : ℕ) (rd : Reader) (chain ent x : E) : Prop :=
  ∃ tok, LoadHolds rd (chain * x ^ keccakState) fsToken tok ∧
    FrameChainM G nb rd (chain * x ^ keccakState) (ent * x ^ (claimCells * G)) (some tok)

variable {rd : Reader} {C : CallRel}

theorem lpSt_eval (ρ : LpName → E) : lpSt.eval ρ = ρ .chain * ρ .x ^ keccakState := by
  rw [lpSt, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

theorem lpBlk_eval (ρ : LpName → E) {G : ℕ} (hG : 1 ≤ G) :
    (lpBlk G).eval ρ = ρ .ent * ρ .x ^ (claimCells * G) := by
  rw [lpBlk, Tm.eval, Tm.powC_eval ρ _ (by simp only [claimCells]; omega)]; rfl

theorem lpNext_eval (ρ : LpName → E) : lpNext.eval ρ = ρ .x * gen := by
  rw [lpNext, Tm.eval, Tm.eval, Tm.eval, word_gen]

private theorem lpMsg_eval (ρ : LpName → E) (n : ℕ) :
    (lpMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
  simp [lpMsg, Tm.eval]

/-- A frame calls no function. -/
theorem lpFrame_callsOk (G nb : ℕ) : Cmd.CallsOk C rd (lpFrame G nb) := by
  simp only [lpFrame, chainC, Cmd.callsOk_append, Cmd.callsOk_unroll]
  exact ⟨⟨⟨fun _ _ _ => ⟨trivial, trivial⟩, trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩,
    trivial, trivial⟩

/-- A frame's commands: its cells read, the token, their chain, the new token stored. -/
private theorem lpFrame_fwd {ρ : LpName → E} {G nb : ℕ} (hG : 1 ≤ G)
    (h : Cmd.SatList rd ρ (lpFrame G nb)) : LoopFrameM G nb rd (ρ .chain) (ρ .ent) (ρ .x) := by
  rw [lpFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll] at h
  obtain ⟨⟨⟨hr, htk⟩, hc⟩, hs⟩ := h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, lpSt_eval] at htk hs
  refine ⟨ρ .tok, htk, (List.range (claimCells * G)).map fun i => ρ (.cell i), by simp,
    fun i hi => ?_, ρ (.out 0), ρ (.out 1), ρ (.out 2), ?_, hs⟩
  · have := hr i (Nat.zero_le _) (by simpa using hi)
    simpa [Cmd.SatList, Cmd.Sat, Tm.eval, lpBlk_eval ρ hG] using this
  · have := chainC_chainR hc
    rwa [lpMsg_eval] at this

/-- A frame's meaning gives its commands, for a valuation of its names chosen from it. -/
private theorem lpFrame_bwd {G nb : ℕ} (hG : 1 ≤ G) {chain ent x : E}
    (h : LoopFrameM G nb rd chain ent x) (n : E) :
    ∃ ρ : LpName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .ent = ent ∧
      Cmd.SatList rd ρ (lpFrame G nb) := by
  obtain ⟨tok, htok, cells, hl, hrd, o0, o1, t, hch, hst⟩ := h
  obtain ⟨f, hf⟩ := chainC_of_chainR (t0 := some (.v LpName.tok)) (tk := fun j => .v (.run j))
    (P := lpMsg (claimCells * G)) (out := [.v (.out 0), .v (.out 1), .v (.out 2)]) hch (by simp)
  let ρ : LpName → E := fun
    | .x => x | .n => n | .chain => chain | .ent => ent | .tok => tok
    | .cell i => cells.getD i 0 | .run j => f j | .out j => [o0, o1, t].getD j 0
  refine ⟨ρ, rfl, rfl, rfl, rfl, ?_⟩
  rw [lpFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨⟨fun i _ hi => ?_, ?_⟩, hf ρ rfl ?_ rfl fun _ => rfl⟩, ?_⟩
  · have := hrd i (by omega)
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat]
    rw [lpBlk_eval ρ hG]
    simpa [Tm.eval, ρ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < cells.length by omega)] using this
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, lpSt_eval]
    exact htok
  · rw [lpMsg_eval]
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, lpSt_eval]
    exact hst

/-- **A claim-list loop's body, its self-call under `C`**: frame `x`, then the call at `x · g`
unless `x · g = n`. -/
theorem lpRef_semC (G nb : ℕ) (hG : 1 ≤ G) (self : FnId) (R : Reader → List E → List E → Prop)
    (x n c e : E) :
    (lpRef G nb self R).SemC C rd [x, n, c, e] [] ↔
      LoopFrameM G nb rd c e x ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, c, e] []) := by
  constructor
  · rintro ⟨ρ, hp, hb, -⟩
    simp only [lpRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    rw [lpRef, Cmd.satListC_append, Cmd.satListC_iff _ (lpFrame_callsOk G nb)] at hb
    obtain ⟨hf, hc⟩ := hb
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC] at hc
    obtain ⟨hK, -, hcall⟩ := hc
    have hnx : Tm.eval ρ lpNext = ρ .x * gen := lpNext_eval ρ
    refine ⟨lpFrame_fwd hG hf, ?_, fun h => ?_⟩
    · rw [← hnx]; exact hK
    · rw [← hnx] at h
      have := hcall h
      rw [← hnx]; exact this
  · rintro ⟨hf, hK, hcall⟩
    obtain ⟨ρ, h1, h2, h3, h4, hs⟩ := lpFrame_bwd hG hf n
    have hnx : Tm.eval ρ lpNext = x * gen := by rw [lpNext_eval, h1]
    refine ⟨ρ, by simp [lpRef, h1, h2, h3, h4], ?_, rfl⟩
    rw [lpRef, Cmd.satListC_append, Cmd.satListC_iff _ (lpFrame_callsOk G nb)]
    refine ⟨hs, ?_⟩
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC]
    refine ⟨?_, fun _ => trivial, fun h => ?_⟩
    · show IsInK (Tm.eval ρ lpNext + ρ .n); rw [hnx, h2]; exact hK
    · show C self [Tm.eval ρ lpNext, ρ .n, ρ .chain, ρ .ent] []
      rw [hnx, h2, h3, h4]
      exact hcall (by rw [← hnx, ← h2]; exact h)

end
end LeanVM.Guest.B1.Digest
