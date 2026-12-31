/-
  LeanVM.Guest.B1.Digest.CaLoopRef

  The loops of `child_claim_list_any`: their reference function and the meaning of one frame.
-/

module

public import LeanVM.Guest.B1.Digest.ChainLoopRef
public import LeanVM.Guest.B1.Digest.ChildLastRef
import Mathlib.Data.List.GetD

/-!
# A child's claim list's frame loop, from its source

`child_claim_list_any` rebuilds a child's list in the frames of `claim_list_chain` (`any_frame`):
frame `x` reads `G` claims (`child_claims`: each at a hinted offset range checked against `last_g`,
its `CLAIM_CELLS` cells read at `entries · o`, the cell after them marked with `base · x^G · g^j`), then hashes their cells continuing the state of the record `chain ·
x^KECCAK_STATE` (`recLoads`), the new state into the next record.

`caRef G nb self R` is that body; `CaFrameM` the meaning of a frame; `caRef_semC` the body's
relation with its self-call under any call relation.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of `child_claim_list_any`'s loop bodies. -/
inductive CaName where
  | x | n | chain | ent | base | lastg
  /-- Claim `j`'s hinted offset, and its range check's complement and touched words. -/
  | off (j : ℕ) | ry (j : ℕ) | rt1 (j : ℕ) | rt2 (j : ℕ)
  /-- Cell `i` of the frame's claims. -/
  | cell (i : ℕ)
  /-- Cell `c` of the record. -/
  | rc (c : ℕ)
  /-- Cell `j` of the blocks' states. -/
  | run (j : ℕ)
  /-- Cell `j` the last block writes. -/
  | out (j : ℕ)
  /-- The halves of the cells two blocks share: cell `j` of them `half (2 j)` and `half (2 j + 1)`. -/
  | half (j : ℕ)
  deriving DecidableEq

instance : Coded CaName where
  code
    | .x => 0
    | .n => 1
    | .chain => 2
    | .ent => 3
    | .base => 4
    | .lastg => 5
    | .rc c => 9 * c + 7
    | .off j => 9 * j + 8
    | .ry j => 9 * j + 9
    | .rt1 j => 9 * j + 10
    | .rt2 j => 9 * j + 11
    | .cell i => 9 * i + 12
    | .run j => 9 * j + 13
    | .out j => 9 * j + 14
    | .half j => 9 * j + 15

/-- The record `chain · x^KECCAK_STATE`. -/
def caSt : Tm CaName := .mul (.v .chain) ((Tm.v .x).powC keccakState)

/-- Claim `j`'s mark, `base · x^G · g^j`, as the source forms it. -/
def caMark (G : ℕ) : ℕ → Tm CaName
  | 0 => .mul (.v .base) ((Tm.v .x).powC G)
  | j + 1 => .mul (caMark G j) (.const (word 2 0))

/-- `entries · off j`, claim `j`'s slot. -/
def caEntry (j : ℕ) : Tm CaName := .mul (.v .ent) (.v (.off j))

/-- Claim `j` of `child_claims`: its offset range checked, its slot marked, its cells read. -/
def caClaim (G j : ℕ) : List (Cmd CaName) :=
  [.range (.v (.off j)) (.v (.ry j)) (.v (.rt1 j)) (.v (.rt2 j)) (.v .lastg),
    .load (caMark G j) (caEntry j) claimCells] ++
    unroll 0 claimCells fun c => [.load (.v (.cell (claimCells * j + c))) (caEntry j) c]

/-- The `n` claim cells. -/
def caMsg (n : ℕ) : List (Tm CaName) := (List.range n).map fun i => .v (.cell i)

/-- A frame: its claims, the record's state, their `nb` whole blocks continuing it, the new state
stored in the next record. -/
def caFrame (G nb : ℕ) : List (Cmd CaName) :=
  unroll 0 G (caClaim G) ++ recLoads .rc caSt 0 ++
    absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
      (caMsg (claimCells * G)) nb (recTms .out) (.state .even) ++
    recLoads .out caSt keccakState

/-- The next counter, `x · g`. -/
def caNext : Tm CaName := .mul (.v .x) (.const (word 2 0))

/-- **A `child_claim_list_any` loop's body**, `G` claims in `nb` blocks a frame, calling itself
(`self`). -/
def caRef (G nb : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func CaName where
  params := [.x, .n, .ent, .base, .lastg, .chain]
  body := caFrame G nb ++
    [.ifNz (.add caNext (.v .n)) [] [.call self R
      [caNext, .v .n, .v .ent, .v .base, .v .lastg, .v .chain] []]]
  rets := []

/-- **Frame `x` of a `child_claim_list_any` loop**: `G` claims at offsets `offs` (`ChildClaimAt`,
marks from `base · x^G`), their cells hashed in `nb` whole blocks continuing the state of the record
`chain · x^KECCAK_STATE`, the state they end on in the next record. -/
def CaFrameM (G nb : ℕ) (rd : Reader) (chain ent base lastg x : E) : Prop :=
  ∃ offs cells : List E, offs.length = G ∧ cells.length = claimCells * G ∧
    (∀ j < G, ChildClaimAt rd ent (base * x ^ G) lastg j (offs.getD j 0) cells) ∧
    ∃ init, RecAt rd (chain * x ^ keccakState) init ∧
      ∃ out, ChainR init cells nb (.state .even) out ∧ RecAt rd (chain * x ^ keccakState * gen ^ keccakState) out

/-- `CaFrameM` at the offsets `offs` and the cells `cells`. -/
abbrev CaFrameAt (G nb : ℕ) (rd : Reader) (chain ent base lastg x : E) (offs cells : List E) : Prop :=
  offs.length = G ∧ cells.length = claimCells * G ∧
    (∀ j < G, ChildClaimAt rd ent (base * x ^ G) lastg j (offs.getD j 0) cells) ∧
    ∃ init, RecAt rd (chain * x ^ keccakState) init ∧
      ∃ out, ChainR init cells nb (.state .even) out ∧ RecAt rd (chain * x ^ keccakState * gen ^ keccakState) out

variable {rd : Reader} {C : CallRel}

theorem caSt_eval (ρ : CaName → E) : caSt.eval ρ = ρ .chain * ρ .x ^ keccakState := by
  rw [caSt, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

theorem caNext_eval (ρ : CaName → E) : caNext.eval ρ = ρ .x * gen := by
  rw [caNext, Tm.eval, Tm.eval, Tm.eval, word_gen]

private theorem caMark_eval (ρ : CaName → E) {G : ℕ} (hG : 1 ≤ G) (j : ℕ) :
    (caMark G j).eval ρ = ρ .base * ρ .x ^ G * gen ^ j := by
  induction j with
  | zero => rw [pow_zero, mul_one, caMark, Tm.eval, Tm.powC_eval ρ _ hG]; rfl
  | succ j ih => rw [caMark, Tm.eval, ih, pow_succ, mul_assoc, ← word_gen]; rfl

private theorem caMsg_eval (ρ : CaName → E) (n : ℕ) :
    (caMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
  simp [caMsg, Tm.eval]

private theorem caClaim_iff (ρ : CaName → E) {G : ℕ} (hG : 1 ≤ G) (j : ℕ) :
    Cmd.SatList rd ρ (caClaim G j) ↔
      (LoadHolds rd (ρ (.off j)) 0 (ρ (.rt1 j)) ∧ ρ .lastg = ρ (.off j) * ρ (.ry j) ∧
        LoadHolds rd (ρ (.ry j)) 0 (ρ (.rt2 j))) ∧
      LoadHolds rd (ρ .ent * ρ (.off j)) claimCells (ρ .base * ρ .x ^ G * gen ^ j) ∧
      ∀ c < claimCells, LoadHolds rd (ρ .ent * ρ (.off j)) c
        (ρ (.cell (claimCells * j + c))) := by
  rw [caClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, Cmd.satList_unroll]
  simp only [Cmd.Sat, Tm.eval, caMark_eval ρ hG, caEntry,
    Cmd.satList_cons, Cmd.satList_nil, and_true]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h c hc => h c (Nat.zero_le c) hc, fun h c _ hc => h c hc⟩)

/-- A frame calls no function. -/
theorem caFrame_callsOk (G nb : ℕ) : Cmd.CallsOk C rd (caFrame G nb) := by
  simp only [caFrame, recLoads, Cmd.callsOk_append, Cmd.callsOk_unroll, absorbCmds_callsOk]
  refine ⟨⟨⟨fun j _ _ => ?_, fun _ _ _ => ⟨trivial, trivial⟩⟩,
    trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩
  simp only [caClaim, Cmd.callsOk_append, Cmd.callsOk_unroll]
  exact ⟨⟨trivial, trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩

private theorem caFrame_fwd {ρ : CaName → E} {G nb : ℕ} (hG : 1 ≤ G)
    (hB : 17 * nb ≤ 2 * (claimCells * G))
    (h : Cmd.SatList rd ρ (caFrame G nb)) :
    CaFrameM G nb rd (ρ .chain) (ρ .ent) (ρ .base) (ρ .lastg) (ρ .x) := by
  rw [caFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_unroll, recLoads_iff, recLoads_iff, caSt_eval, recAt_zero] at h
  obtain ⟨⟨⟨hcl, hst⟩, hch⟩, hs⟩ := h
  refine ⟨(List.range G).map fun j => ρ (.off j), (List.range (claimCells * G)).map fun i => ρ (.cell i),
    by simp, by simp, fun j hj => ?_, _, hst, _, ?_, hs⟩
  · obtain ⟨hr, hm, hc⟩ := (caClaim_iff ρ hG j).mp (hcl j (Nat.zero_le j) hj)
    have ho : ((List.range G).map fun j => ρ (.off j)).getD j 0 = ρ (.off j) := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [ho]
    refine ⟨⟨ρ (.ry j), ρ (.rt1 j), ρ (.rt2 j), hr⟩, hm, fun c hc4 => ?_⟩
    have hlt : claimCells * j + c < claimCells * G := by
      have : claimCells * (j + 1) ≤ claimCells * G := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at this; omega
    simpa [List.getD_eq_getElem?_getD, hlt] using hc c hc4
  · have := absorbCmds_chainR (splitVars_of (by simpa [caMsg] using hB) (by simp [caMsg])) hch
    rwa [caMsg_eval] at this

/-- **A frame's commands from `CaFrameAt`**, at a valuation naming the offsets `offs`. -/
theorem caFrame_bwdAt {G nb : ℕ} (hG : 1 ≤ G) (hB : 17 * nb ≤ 2 * (claimCells * G))
    {chain ent base lastg x : E} {offs cells : List E}
    (h : CaFrameAt G nb rd chain ent base lastg x offs cells) (n : E) :
    ∃ ρ : CaName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .ent = ent ∧
      ρ .base = base ∧ ρ .lastg = lastg ∧ (∀ j, ρ (.off j) = offs.getD j 0) ∧
      Cmd.SatList rd ρ (caFrame G nb) := by
  obtain ⟨hlo, hl, hcl, init, hinit, out, hch, hst⟩ := h
  choose y t1 t2 hy using fun j (hj : j < G) => (hcl j hj).1
  let ry : ℕ → E := fun j => if hj : j < G then y j hj else 0
  let rt1 : ℕ → E := fun j => if hj : j < G then t1 j hj else 0
  let rt2 : ℕ → E := fun j => if hj : j < G then t2 j hj else 0
  obtain ⟨f, w, hf⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms CaName.rc)
    (tk := fun j => .v (.run j)) (sp := fun j => .v (CaName.half j))
    (P := caMsg (claimCells * G)) (out := recTms CaName.out)
    (splitVars_of (by simpa [caMsg] using hB) (by simp [caMsg])) hch
  let ρ : CaName → E := fun
    | .x => x | .n => n | .chain => chain | .ent => ent | .base => base
    | .lastg => lastg | .rc c => init.getD c 0 | .off j => offs.getD j 0 | .ry j => ry j | .rt1 j => rt1 j
    | .rt2 j => rt2 j | .cell i => cells.getD i 0 | .run j => f j | .half j => w j | .out j => out.getD j 0
  have hi : (recTms CaName.rc).map (Tm.eval ρ) = init := recTms_of hinit.1 fun _ => rfl
  have ho : (recTms CaName.out).map (Tm.eval ρ) = out := recTms_of hst.1 fun _ => rfl
  refine ⟨ρ, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  rw [caFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_unroll, recLoads_iff, recLoads_iff, caSt_eval, recAt_zero, hi, ho]
  refine ⟨⟨⟨fun j _ hj => ?_, hinit⟩, hf ρ hi ?_ ho (fun _ => rfl) fun _ => rfl⟩, hst⟩
  · rw [caClaim_iff ρ hG]
    obtain ⟨-, hmark, hcell⟩ := hcl j hj
    refine ⟨?_, hmark, fun c hc => hcell c hc⟩
    simp only [ρ, ry, rt1, rt2, dite_eq_left hj]
    exact hy j hj
  · rw [caMsg_eval]
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private theorem caFrame_bwd {G nb : ℕ} (hG : 1 ≤ G) (hB : 17 * nb ≤ 2 * (claimCells * G))
    {chain ent base lastg x : E}
    (h : CaFrameM G nb rd chain ent base lastg x) (n : E) :
    ∃ ρ : CaName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .ent = ent ∧
      ρ .base = base ∧ ρ .lastg = lastg ∧ Cmd.SatList rd ρ (caFrame G nb) := by
  obtain ⟨offs, cells, h⟩ := h
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, -, hs⟩ := caFrame_bwdAt hG hB h n
  exact ⟨ρ, h1, h2, h3, h4, h5, h6, hs⟩

/-- **A `child_claim_list_any` loop's body, its self-call under `C`**: frame `x`, then the call at
`x · g` unless `x · g = n`. -/
theorem caRef_semC (G nb : ℕ) (hG : 1 ≤ G) (hB : 17 * nb ≤ 2 * (claimCells * G))
    (self : FnId) (R : Reader → List E → List E → Prop)
    (x n e b l c : E) :
    (caRef G nb self R).SemC C rd [x, n, e, b, l, c] [] ↔
      CaFrameM G nb rd c e b l x ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, e, b, l, c] []) := by
  constructor
  · rintro ⟨ρ, hp, hb, -⟩
    simp only [caRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hp
    rw [caRef, Cmd.satListC_append, Cmd.satListC_iff _ (caFrame_callsOk G nb)] at hb
    obtain ⟨hf, hc⟩ := hb
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC] at hc
    obtain ⟨hK, -, hcall⟩ := hc
    have hnx : Tm.eval ρ caNext = ρ .x * gen := caNext_eval ρ
    refine ⟨caFrame_fwd hG hB hf, ?_, fun h => ?_⟩
    · rw [← hnx]; exact hK
    · rw [← hnx] at h
      have := hcall h
      rw [← hnx]; exact this
  · rintro ⟨hf, hK, hcall⟩
    obtain ⟨ρ, h1, h2, h3, h4, h5, h6, hs⟩ := caFrame_bwd hG hB hf n
    have hnx : Tm.eval ρ caNext = x * gen := by rw [caNext_eval, h1]
    refine ⟨ρ, by simp [caRef, h1, h2, h3, h4, h5, h6], ?_, rfl⟩
    rw [caRef, Cmd.satListC_append, Cmd.satListC_iff _ (caFrame_callsOk G nb)]
    refine ⟨hs, ?_⟩
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC]
    refine ⟨?_, fun _ => trivial, fun h => ?_⟩
    · show IsInK (Tm.eval ρ caNext + ρ .n); rw [hnx, h2]; exact hK
    · show C self [Tm.eval ρ caNext, ρ .n, ρ .ent, ρ .base, ρ .lastg, ρ .chain] []
      rw [hnx, h2, h3, h4, h5, h6]
      exact hcall (by rw [← hnx, ← h2]; exact h)

end
end LeanVM.Guest.B1.Digest
