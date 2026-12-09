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

`child_claim_list_any` rebuilds a child's list in the frames of `claim_list_chain`: frame `x` after
the first reads `G` claims (`child_claims`: each at a hinted offset range checked against `last_g`,
its coverage slot marked with `base · x^G · g^j`, its `CLAIM_CELLS` cells read at `entries ·
o^CLAIM_CELLS`), then hashes their cells as `chain_blocks` does, continuing the token of the record
`chain · x^KECCAK_STATE`, the new token into the next record.

`caRef G nb self R` is that body; `CaFrameM` the meaning of a frame; `caRef_semC` the body's
relation with its self-call under any call relation.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of `child_claim_list_any`'s loop bodies. -/
inductive CaName where
  | x | n | chain | ent | reg | base | lastg | tok
  /-- Claim `j`'s hinted offset, and its range check's complement and touched words. -/
  | off (j : ℕ) | ry (j : ℕ) | rt1 (j : ℕ) | rt2 (j : ℕ)
  /-- Cell `i` of the frame's claims. -/
  | cell (i : ℕ)
  /-- Cell `j` of the token run. -/
  | run (j : ℕ)
  /-- Cell `j` the last block writes. -/
  | out (j : ℕ)
  deriving DecidableEq

instance : Coded CaName where
  code
    | .x => 0
    | .n => 1
    | .chain => 2
    | .ent => 3
    | .reg => 4
    | .base => 5
    | .lastg => 6
    | .tok => 7
    | .off j => 8 * j + 8
    | .ry j => 8 * j + 9
    | .rt1 j => 8 * j + 10
    | .rt2 j => 8 * j + 11
    | .cell i => 8 * i + 12
    | .run j => 8 * j + 13
    | .out j => 8 * j + 14

/-- The record `chain · x^KECCAK_STATE`. -/
def caSt : Tm CaName := .mul (.v .chain) ((Tm.v .x).powC keccakState)

/-- Claim `j`'s mark, `base · x^G · g^j`, as the source forms it. -/
def caMark (G : ℕ) : ℕ → Tm CaName
  | 0 => .mul (.v .base) ((Tm.v .x).powC G)
  | j + 1 => .mul (caMark G j) (.const (word 2 0))

/-- `entries · (off j)^CLAIM_CELLS`, claim `j`'s table entry. -/
def caEntry (j : ℕ) : Tm CaName := .mul (.v .ent) ((Tm.v (.off j)).powC claimCells)

/-- Claim `j` of `child_claims`: its offset range checked, its coverage slot marked, its cells
read. -/
def caClaim (G j : ℕ) : List (Cmd CaName) :=
  [.range (.v (.off j)) (.v (.ry j)) (.v (.rt1 j)) (.v (.rt2 j)) (.v .lastg),
    .load (caMark G j) (.mul (.v .reg) (.v (.off j))) 0] ++
    unroll 0 claimCells fun c => [.load (.v (.cell (claimCells * j + c))) (caEntry j) c]

/-- The `n` claim cells. -/
def caMsg (n : ℕ) : List (Tm CaName) := (List.range n).map fun i => .v (.cell i)

/-- A frame: its claims, the record's token, their `nb` whole blocks continuing it, the new token
stored in the next record. -/
def caFrame (G nb : ℕ) : List (Cmd CaName) :=
  unroll 0 G (caClaim G) ++ [.load (.v .tok) caSt fsToken] ++
    chainC (some (.v .tok)) (fun j => .v (.run j)) (caMsg (claimCells * G)) nb false
      [.v (.out 0), .v (.out 1), .v (.out 2)] ++
    [.load (.v (.out 2)) caSt (keccakState + fsToken)]

/-- The next counter, `x · g`. -/
def caNext : Tm CaName := .mul (.v .x) (.const (word 2 0))

/-- **A `child_claim_list_any` loop's body**, `G` claims in `nb` blocks a frame, calling itself
(`self`). -/
def caRef (G nb : ℕ) (self : FnId) (R : Reader → List E → List E → Prop) : Func CaName where
  params := [.x, .n, .chain, .ent, .reg, .base, .lastg]
  body := caFrame G nb ++
    [.ifNz (.add caNext (.v .n)) [] [.call self R
      [caNext, .v .n, .v .chain, .v .ent, .v .reg, .v .base, .v .lastg] []]]
  rets := []

/-- **Frame `x` of a `child_claim_list_any` loop**: `G` claims at offsets `offs` (`ChildClaimAt`,
marks from `base · x^G`), their cells hashed in `nb` whole blocks continuing the token of the record
`chain · x^KECCAK_STATE`, the token they end on in the next record. -/
def CaFrameM (G nb : ℕ) (rd : Reader) (chain ent reg base lastg x : E) : Prop :=
  ∃ offs cells : List E, offs.length = G ∧ cells.length = claimCells * G ∧
    (∀ j < G, ChildClaimAt rd ent reg (base * x ^ G) lastg j (offs.getD j 0) cells) ∧
    ∃ tok, LoadHolds rd (chain * x ^ keccakState) fsToken tok ∧
      ∃ o0 o1 t, ChainR rd (some tok) cells nb false [o0, o1, t] ∧
        LoadHolds rd (chain * x ^ keccakState) (keccakState + fsToken) t

/-- `CaFrameM` at the offsets `offs` and the cells `cells`. -/
abbrev CaFrameAt (G nb : ℕ) (rd : Reader) (chain ent reg base lastg x : E) (offs cells : List E) : Prop :=
  offs.length = G ∧ cells.length = claimCells * G ∧
    (∀ j < G, ChildClaimAt rd ent reg (base * x ^ G) lastg j (offs.getD j 0) cells) ∧
    ∃ tok, LoadHolds rd (chain * x ^ keccakState) fsToken tok ∧
      ∃ o0 o1 t, ChainR rd (some tok) cells nb false [o0, o1, t] ∧
        LoadHolds rd (chain * x ^ keccakState) (keccakState + fsToken) t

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
      LoadHolds rd (ρ .reg * ρ (.off j)) 0 (ρ .base * ρ .x ^ G * gen ^ j) ∧
      ∀ c < claimCells, LoadHolds rd (ρ .ent * ρ (.off j) ^ claimCells) c
        (ρ (.cell (claimCells * j + c))) := by
  rw [caClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, Cmd.satList_unroll]
  simp only [Cmd.Sat, Tm.eval, caMark_eval ρ hG, caEntry, Tm.powC_eval ρ _ (show 1 ≤ claimCells by decide),
    Cmd.satList_cons, Cmd.satList_nil, and_true]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h c hc => h c (Nat.zero_le c) hc, fun h c _ hc => h c hc⟩)

/-- A frame calls no function. -/
theorem caFrame_callsOk (G nb : ℕ) : Cmd.CallsOk C rd (caFrame G nb) := by
  simp only [caFrame, chainC, Cmd.callsOk_append, Cmd.callsOk_unroll]
  refine ⟨⟨⟨fun j _ _ => ?_, trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩, trivial, trivial⟩
  simp only [caClaim, Cmd.callsOk_append, Cmd.callsOk_unroll]
  exact ⟨⟨trivial, trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩

private theorem caFrame_fwd {ρ : CaName → E} {G nb : ℕ} (hG : 1 ≤ G)
    (h : Cmd.SatList rd ρ (caFrame G nb)) :
    CaFrameM G nb rd (ρ .chain) (ρ .ent) (ρ .reg) (ρ .base) (ρ .lastg) (ρ .x) := by
  rw [caFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll] at h
  obtain ⟨⟨⟨hcl, htk⟩, hch⟩, hs⟩ := h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, caSt_eval] at htk hs
  refine ⟨(List.range G).map fun j => ρ (.off j), (List.range (claimCells * G)).map fun i => ρ (.cell i),
    by simp, by simp, fun j hj => ?_, ρ .tok, htk, ρ (.out 0), ρ (.out 1), ρ (.out 2), ?_, hs⟩
  · obtain ⟨hr, hm, hc⟩ := (caClaim_iff ρ hG j).mp (hcl j (Nat.zero_le j) hj)
    have ho : ((List.range G).map fun j => ρ (.off j)).getD j 0 = ρ (.off j) := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [ho]
    refine ⟨⟨ρ (.ry j), ρ (.rt1 j), ρ (.rt2 j), hr⟩, hm, fun c hc4 => ?_⟩
    have hlt : claimCells * j + c < claimCells * G := by
      have : claimCells * (j + 1) ≤ claimCells * G := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at this; omega
    simpa [List.getD_eq_getElem?_getD, hlt] using hc c hc4
  · have := chainC_chainR hch
    rwa [caMsg_eval] at this

/-- **A frame's commands from `CaFrameAt`**, at a valuation naming the offsets `offs`. -/
theorem caFrame_bwdAt {G nb : ℕ} (hG : 1 ≤ G) {chain ent reg base lastg x : E} {offs cells : List E}
    (h : CaFrameAt G nb rd chain ent reg base lastg x offs cells) (n : E) :
    ∃ ρ : CaName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .ent = ent ∧ ρ .reg = reg ∧
      ρ .base = base ∧ ρ .lastg = lastg ∧ (∀ j, ρ (.off j) = offs.getD j 0) ∧
      Cmd.SatList rd ρ (caFrame G nb) := by
  obtain ⟨hlo, hl, hcl, tok, htok, o0, o1, t, hch, hst⟩ := h
  choose y t1 t2 hy using fun j (hj : j < G) => (hcl j hj).1
  let ry : ℕ → E := fun j => if hj : j < G then y j hj else 0
  let rt1 : ℕ → E := fun j => if hj : j < G then t1 j hj else 0
  let rt2 : ℕ → E := fun j => if hj : j < G then t2 j hj else 0
  obtain ⟨f, hf⟩ := chainC_of_chainR (t0 := some (.v CaName.tok)) (tk := fun j => .v (.run j))
    (P := caMsg (claimCells * G)) (out := [.v (.out 0), .v (.out 1), .v (.out 2)]) hch (by simp)
  let ρ : CaName → E := fun
    | .x => x | .n => n | .chain => chain | .ent => ent | .reg => reg | .base => base
    | .lastg => lastg | .tok => tok | .off j => offs.getD j 0 | .ry j => ry j | .rt1 j => rt1 j
    | .rt2 j => rt2 j | .cell i => cells.getD i 0 | .run j => f j | .out j => [o0, o1, t].getD j 0
  refine ⟨ρ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  rw [caFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨⟨fun j _ hj => ?_, ?_⟩, hf ρ rfl ?_ rfl fun _ => rfl⟩, ?_⟩
  · rw [caClaim_iff ρ hG]
    obtain ⟨-, hmark, hcell⟩ := hcl j hj
    refine ⟨?_, hmark, fun c hc => hcell c hc⟩
    simp only [ρ, ry, rt1, rt2, dite_eq_left hj]
    exact hy j hj
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, caSt_eval]
    exact htok
  · rw [caMsg_eval]
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, caSt_eval]
    exact hst

private theorem caFrame_bwd {G nb : ℕ} (hG : 1 ≤ G) {chain ent reg base lastg x : E}
    (h : CaFrameM G nb rd chain ent reg base lastg x) (n : E) :
    ∃ ρ : CaName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .ent = ent ∧ ρ .reg = reg ∧
      ρ .base = base ∧ ρ .lastg = lastg ∧ Cmd.SatList rd ρ (caFrame G nb) := by
  obtain ⟨offs, cells, h⟩ := h
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, -, hs⟩ := caFrame_bwdAt hG h n
  exact ⟨ρ, h1, h2, h3, h4, h5, h6, h7, hs⟩

/-- **A `child_claim_list_any` loop's body, its self-call under `C`**: frame `x`, then the call at
`x · g` unless `x · g = n`. -/
theorem caRef_semC (G nb : ℕ) (hG : 1 ≤ G) (self : FnId) (R : Reader → List E → List E → Prop)
    (x n c e r b l : E) :
    (caRef G nb self R).SemC C rd [x, n, c, e, r, b, l] [] ↔
      CaFrameM G nb rd c e r b l x ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, c, e, r, b, l] []) := by
  constructor
  · rintro ⟨ρ, hp, hb, -⟩
    simp only [caRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hp
    rw [caRef, Cmd.satListC_append, Cmd.satListC_iff _ (caFrame_callsOk G nb)] at hb
    obtain ⟨hf, hc⟩ := hb
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC] at hc
    obtain ⟨hK, -, hcall⟩ := hc
    have hnx : Tm.eval ρ caNext = ρ .x * gen := caNext_eval ρ
    refine ⟨caFrame_fwd hG hf, ?_, fun h => ?_⟩
    · rw [← hnx]; exact hK
    · rw [← hnx] at h
      have := hcall h
      rw [← hnx]; exact this
  · rintro ⟨hf, hK, hcall⟩
    obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, hs⟩ := caFrame_bwd hG hf n
    have hnx : Tm.eval ρ caNext = x * gen := by rw [caNext_eval, h1]
    refine ⟨ρ, by simp [caRef, h1, h2, h3, h4, h5, h6, h7], ?_, rfl⟩
    rw [caRef, Cmd.satListC_append, Cmd.satListC_iff _ (caFrame_callsOk G nb)]
    refine ⟨hs, ?_⟩
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC]
    refine ⟨?_, fun _ => trivial, fun h => ?_⟩
    · show IsInK (Tm.eval ρ caNext + ρ .n); rw [hnx, h2]; exact hK
    · show C self [Tm.eval ρ caNext, ρ .n, ρ .chain, ρ .ent, ρ .reg, ρ .base, ρ .lastg] []
      rw [hnx, h2, h3, h4, h5, h6, h7]
      exact hcall (by rw [← hnx, ← h2]; exact h)

end
end LeanVM.Guest.B1.Digest
