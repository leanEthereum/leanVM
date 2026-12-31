/-
  LeanVM.Guest.B1.Digest.ChainLoopRef

  The loops of `claim_list_chain`: their reference function and the meaning of one frame.
-/

module

public import LeanVM.Guest.B1.Digest.RecRef
public import LeanVM.Guest.Ref.Link
import Mathlib.Data.List.GetD

/-!
# A claim list's frame loop, from its source

`claim_list_chain` hashes a list's frames in `mul_range` loops of `G` claims a frame
(`CLAIM_BIG`, or `CLAIM_GROUP`), `CLAIM_CELLS · G` cells in `nb` whole blocks (`claim_frame`).
Frame `x` reads the frame's claims' cells in the slots from `entries · x^(SLOT_CELLS G)` and the state of the record
`st = chain · x^KECCAK_STATE` (`recLoads`), hashes the cells continuing it, and stores the state
they end on into the next record; the loop then calls itself at `x · g` while `x · g ≠ n`.

`lpRef G nb self R` is that body read line by line (`LeanVM.Guest.Ref.Lang`), its self-call `self`;
`LoopFrameM` is the meaning of a frame, and `lpRef_semC` the body's relation with its call read
under any call relation, from which `loop_iff` gives the loop's.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of a claim-list loop's body. -/
inductive LpName where
  | x | n | chain | ent
  /-- Cell `i` of the frame's claims. -/
  | cell (i : ℕ)
  /-- Cell `c` of the record `st`. -/
  | rc (c : ℕ)
  /-- Cell `j` of the blocks' states. -/
  | run (j : ℕ)
  /-- Cell `j` the last block writes. -/
  | out (j : ℕ)
  /-- The halves of the cells two blocks share: cell `j` of them `half (2 j)` and `half (2 j + 1)`. -/
  | half (j : ℕ)
  deriving DecidableEq

instance : Coded LpName where
  code
    | .x => 0
    | .n => 1
    | .chain => 2
    | .ent => 3
    | .cell i => 5 * i + 4
    | .rc c => 5 * c + 5
    | .run j => 5 * j + 6
    | .out j => 5 * j + 7
    | .half j => 5 * j + 8

/-- The record `chain · x^KECCAK_STATE`. -/
def lpSt : Tm LpName := .mul (.v .chain) ((Tm.v .x).powC keccakState)

/-- The frame's slots, `entries · x^(SLOT_CELLS G)`. -/
def lpBlk (G : ℕ) : Tm LpName := .mul (.v .ent) ((Tm.v .x).powC (slotCells * G))

/-- The `n` claim cells. -/
def lpMsg (n : ℕ) : List (Tm LpName) := (List.range n).map fun i => .v (.cell i)

/-- A frame (`claim_frame`): its cells read, the record's state, their `nb` whole blocks continuing
it, the new state stored in the next record. -/
def lpFrame (G nb : ℕ) : List (Cmd LpName) :=
  unroll 0 (claimCells * G) (fun i => [.load (.v (.cell i)) (lpBlk G) (slotAt i)]) ++
    recLoads .rc lpSt 0 ++
    absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
      (lpMsg (claimCells * G)) nb (recTms .out) (.state .even) ++
    recLoads .out lpSt keccakState

/-- The next counter, `x · g`. -/
def lpNext : Tm LpName := .mul (.v .x) (.const (word 2 0))

/-- **A claim-list loop's body**, `G` claims in `nb` blocks a frame, calling itself (`self`,
relation `R`). -/
def lpRef (G nb : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func LpName where
  params := [.x, .n, .ent, .chain]
  body := lpFrame G nb ++
    [.ifNz (.add lpNext (.v .n)) [] [.call self R [lpNext, .v .n, .v .ent, .v .chain] []]]
  rets := []

/-- **A frame's hash**: `CLAIM_CELLS · G` cells of claims in the slots from `blk`, their `nb` whole blocks continuing the
state `init`, the state they end on in the record after `st`. -/
def FrameChainM (G nb : ℕ) (rd : Reader) (st blk : E) (init : List E) : Prop :=
  ∃ cells : List E, cells.length = claimCells * G ∧ SlotsAt rd blk cells ∧
    ∃ out, ChainR init cells nb (.state .even) out ∧ RecAt rd (st * gen ^ keccakState) out

/-- **Frame `x` of a claim-list loop**: the record `chain · x^KECCAK_STATE`'s state `init`, and the
frame's hash continuing it. -/
def LoopFrameM (G nb : ℕ) (rd : Reader) (chain ent x : E) : Prop :=
  ∃ init, RecAt rd (chain * x ^ keccakState) init ∧
    FrameChainM G nb rd (chain * x ^ keccakState) (ent * x ^ (slotCells * G)) init

variable {rd : Reader} {C : CallRel}

theorem lpSt_eval (ρ : LpName → E) : lpSt.eval ρ = ρ .chain * ρ .x ^ keccakState := by
  rw [lpSt, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

theorem lpBlk_eval (ρ : LpName → E) {G : ℕ} (hG : 1 ≤ G) :
    (lpBlk G).eval ρ = ρ .ent * ρ .x ^ (slotCells * G) := by
  rw [lpBlk, Tm.eval, Tm.powC_eval ρ _ (by simp only [slotCells]; omega)]; rfl

theorem lpNext_eval (ρ : LpName → E) : lpNext.eval ρ = ρ .x * gen := by
  rw [lpNext, Tm.eval, Tm.eval, Tm.eval, word_gen]

private theorem lpMsg_eval (ρ : LpName → E) (n : ℕ) :
    (lpMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
  simp [lpMsg, Tm.eval]

/-- A frame calls no function. -/
theorem lpFrame_callsOk (G nb : ℕ) : Cmd.CallsOk C rd (lpFrame G nb) := by
  simp only [lpFrame, recLoads, Cmd.callsOk_append, Cmd.callsOk_unroll, absorbCmds_callsOk]
  exact ⟨⟨⟨fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩, trivial⟩,
    fun _ _ _ => ⟨trivial, trivial⟩⟩

/-- A frame's commands: its cells read, the record's state, their chain, the new state stored. -/
private theorem lpFrame_fwd {ρ : LpName → E} {G nb : ℕ} (hG : 1 ≤ G)
    (hB : 17 * nb ≤ 2 * (claimCells * G))
    (h : Cmd.SatList rd ρ (lpFrame G nb)) : LoopFrameM G nb rd (ρ .chain) (ρ .ent) (ρ .x) := by
  rw [lpFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll,
    recLoads_iff, recLoads_iff, lpSt_eval, recAt_zero] at h
  obtain ⟨⟨⟨hr, hst⟩, hc⟩, hs⟩ := h
  refine ⟨_, hst, (List.range (claimCells * G)).map fun i => ρ (.cell i), by simp,
    fun i hi => ?_, _, ?_, hs⟩
  · have := hr i (Nat.zero_le _) (by simpa using hi)
    simpa [Cmd.SatList, Cmd.Sat, Tm.eval, lpBlk_eval ρ hG] using this
  · have := absorbCmds_chainR (splitVars_of (by simpa [lpMsg] using hB) (by simp [lpMsg])) hc
    rwa [lpMsg_eval] at this

/-- A frame's meaning gives its commands, for a valuation of its names chosen from it. -/
private theorem lpFrame_bwd {G nb : ℕ} (hG : 1 ≤ G) (hB : 17 * nb ≤ 2 * (claimCells * G)) {chain ent x : E}
    (h : LoopFrameM G nb rd chain ent x) (n : E) :
    ∃ ρ : LpName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .ent = ent ∧
      Cmd.SatList rd ρ (lpFrame G nb) := by
  obtain ⟨init, hinit, cells, hl, hrd, out, hch, hst⟩ := h
  obtain ⟨f, w, hf⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms LpName.rc)
    (tk := fun j => .v (.run j)) (sp := fun j => .v (LpName.half j))
    (P := lpMsg (claimCells * G)) (out := recTms LpName.out)
    (splitVars_of (by simpa [lpMsg] using hB) (by simp [lpMsg])) hch
  let ρ : LpName → E := fun
    | .x => x | .n => n | .chain => chain | .ent => ent
    | .cell i => cells.getD i 0 | .rc c => init.getD c 0 | .run j => f j | .half j => w j | .out j => out.getD j 0
  have hi : (recTms LpName.rc).map (Tm.eval ρ) = init := recTms_of hinit.1 fun _ => rfl
  have ho : (recTms LpName.out).map (Tm.eval ρ) = out := recTms_of hst.1 fun _ => rfl
  refine ⟨ρ, rfl, rfl, rfl, rfl, ?_⟩
  rw [lpFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll,
    recLoads_iff, recLoads_iff, lpSt_eval, recAt_zero, hi, ho]
  refine ⟨⟨⟨fun i _ hi => ?_, hinit⟩, hf ρ hi ?_ ho (fun _ => rfl) fun _ => rfl⟩, hst⟩
  · have := hrd i (by omega)
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat]
    rw [lpBlk_eval ρ hG]
    simpa [Tm.eval, ρ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < cells.length by omega)] using this
  · rw [lpMsg_eval]
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **A claim-list loop's body, its self-call under `C`**: frame `x`, then the call at `x · g`
unless `x · g = n`. -/
theorem lpRef_semC (G nb : ℕ) (hG : 1 ≤ G) (hB : 17 * nb ≤ 2 * (claimCells * G))
    (self : FnId) (R : Reader → List E → List E → Prop)
    (x n e c : E) :
    (lpRef G nb self R).SemC C rd [x, n, e, c] [] ↔
      LoopFrameM G nb rd c e x ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, e, c] []) := by
  constructor
  · rintro ⟨ρ, hp, hb, -⟩
    simp only [lpRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    rw [lpRef, Cmd.satListC_append, Cmd.satListC_iff _ (lpFrame_callsOk G nb)] at hb
    obtain ⟨hf, hc⟩ := hb
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC] at hc
    obtain ⟨hK, -, hcall⟩ := hc
    have hnx : Tm.eval ρ lpNext = ρ .x * gen := lpNext_eval ρ
    refine ⟨lpFrame_fwd hG hB hf, ?_, fun h => ?_⟩
    · rw [← hnx]; exact hK
    · rw [← hnx] at h
      have := hcall h
      rw [← hnx]; exact this
  · rintro ⟨hf, hK, hcall⟩
    obtain ⟨ρ, h1, h2, h3, h4, hs⟩ := lpFrame_bwd hG hB hf n
    have hnx : Tm.eval ρ lpNext = x * gen := by rw [lpNext_eval, h1]
    refine ⟨ρ, by simp [lpRef, h1, h2, h3, h4], ?_, rfl⟩
    rw [lpRef, Cmd.satListC_append, Cmd.satListC_iff _ (lpFrame_callsOk G nb)]
    refine ⟨hs, ?_⟩
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC]
    refine ⟨?_, fun _ => trivial, fun h => ?_⟩
    · show IsInK (Tm.eval ρ lpNext + ρ .n); rw [hnx, h2]; exact hK
    · show C self [Tm.eval ρ lpNext, ρ .n, ρ .ent, ρ .chain] []
      rw [hnx, h2, h3, h4]
      exact hcall (by rw [← hnx, ← h2]; exact h)

end
end LeanVM.Guest.B1.Digest
