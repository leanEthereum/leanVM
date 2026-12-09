/-
  LeanVM.Guest.B1.Digest.MonoLoopRef

  The frame loops of `child_claim_list_mono`: their reference function and the meaning of one frame.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLastRef
import Mathlib.Data.List.GetD

/-!
# A gap walk's frame loop, from its source

`child_claim_list_mono` walks a list's frames after its first in `mul_range` loops of `G` claims a
frame (`CLAIM_BIG`, or `CLAIM_GROUP`). Frame `x` reads the record `rec = chain · x^MONO_REC`: its
coverage slot `cov0` and table entry `ent0` (cells `g^KECCAK_STATE`, `g^(KECCAK_STATE + 1)`); walks
`G` claims by hinted gaps (`child_claims_mono`, as `cmlClaim`); writes the walk's next slot and
entry, `covW G · g^G` and `entW G · g^(CLAIM_CELLS G)` (the constants `cG`, `cE`), into the next
record; hashes the `CLAIM_CELLS · G` cells in `nb` whole blocks continuing the record's token (cell
`g^FS_TOKEN`), the token they end on into the next record; then calls itself at `x · g` while
`x · g ≠ n`.

`mlpRef G nb cG cE self R` is that body read line by line (`LeanVM.Guest.Ref.Lang`), its self-call
`self`; `MonoFrameM` is the meaning of a frame, and `mlpRef_semC` the body's relation with its call
read under any call relation, from which `loop_iff` gives the loop's.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of a gap walk's frame loop. -/
inductive MlName where
  | x | n | chain | mark | cov0 | ent0 | tok
  /-- Claim `j`'s hinted gap, and the word read through it. -/
  | gap (j : ℕ) | gt (j : ℕ)
  /-- Cell `i` of the frame's claims. -/
  | cell (i : ℕ)
  /-- Cell `j` of the token run. -/
  | run (j : ℕ)
  /-- Cell `j` the last block writes. -/
  | out (j : ℕ)
  deriving DecidableEq

instance : Coded MlName where
  code
    | .x => 0
    | .n => 1
    | .chain => 2
    | .mark => 3
    | .cov0 => 4
    | .ent0 => 5
    | .tok => 6
    | .gap j => 8 * j + 7
    | .gt j => 8 * j + 8
    | .cell i => 8 * i + 9
    | .run j => 8 * j + 10
    | .out j => 8 * j + 11

/-- The record `chain · x^MONO_REC`. -/
def mlRec : Tm MlName := .mul (.v .chain) ((Tm.v .x).powC monoRec)

/-- The walk's coverage slot after `j` claims. -/
def mlCov : ℕ → Tm MlName
  | 0 => .v .cov0
  | j + 1 => .mul (mlCov j) (.v (.gap j))

/-- The walk's table entry after `j` claims. -/
def mlEnt : ℕ → Tm MlName
  | 0 => .v .ent0
  | j + 1 => .mul (mlEnt j) (.mul (.v (.gap j)) (.v (.gap j)))

/-- Claim `j` of `child_claims_mono`: its gap read through, its coverage slot marked, its cells
read. -/
def mlClaim (j : ℕ) : List (Cmd MlName) :=
  [.load (.v (.gt j)) (.v (.gap j)) 0, .load (.v .mark) (mlCov (j + 1)) j] ++
    (List.range claimCells).map fun c =>
      .load (.v (.cell (claimCells * j + c))) (mlEnt (j + 1)) (claimCells * j + c)

/-- The `n` claim cells. -/
def mlMsg (n : ℕ) : List (Tm MlName) := (List.range n).map fun i => .v (.cell i)

/-- The next counter, `x · g`. -/
def mlNext : Tm MlName := .mul (.v .x) (.const (word 2 0))

/-- A frame: the record read, the walk, the next record's slot and entry, the hash, its token. -/
def mlFrame (G nb : ℕ) (cG cE : E) : List (Cmd MlName) :=
  [.load (.v .cov0) mlRec keccakState, .load (.v .ent0) mlRec (keccakState + 1)] ++
    unroll 0 G mlClaim ++
    [.load (.mul (mlCov G) (.const cG)) mlRec (monoRec + keccakState),
      .load (.mul (mlEnt G) (.const cE)) mlRec (monoRec + keccakState + 1),
      .load (.v .tok) mlRec fsToken] ++
    chainC (some (.v .tok)) (fun j => .v (.run j)) (mlMsg (claimCells * G)) nb false
      [.v (.out 0), .v (.out 1), .v (.out 2)] ++
    [.load (.v (.out 2)) mlRec (monoRec + fsToken)]

/-- **A gap walk's frame loop's body**, `G` claims a frame, calling itself (`self`, relation `R`). -/
def mlpRef (G nb : ℕ) (cG cE : E) (self : FnId) (R : Reader → List E → List E → Prop) : Func MlName where
  params := [.x, .n, .chain, .mark]
  body := mlFrame G nb cG cE ++
    [.ifNz (.add mlNext (.v .n)) [] [.call self R [mlNext, .v .n, .v .chain, .v .mark] []]]
  rets := []

/-- **Frame `x` of a gap walk's loop**: the record `rec = chain · x^MONO_REC` holds the walk's slot
`cov0` and entry `ent0` and the token `tok`; `G` claims of gaps `gaps` (`MonoClaimAt`); the next
record the walk's end `covW G · cG`, `entW G · cE`, and the token of the `nb` whole blocks of the
claims' cells continuing `tok`. -/
def MonoFrameM (G nb : ℕ) (cG cE : E) (rd : Reader) (chain mark x : E) : Prop :=
  ∃ cov0 ent0 tok, LoadHolds rd (chain * x ^ monoRec) keccakState cov0 ∧
    LoadHolds rd (chain * x ^ monoRec) (keccakState + 1) ent0 ∧
    ∃ gaps cells : List E, gaps.length = G ∧ cells.length = claimCells * G ∧
      (∀ j < G, MonoClaimAt rd cov0 ent0 mark gaps j cells) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState) (covW cov0 gaps G * cG) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState + 1) (entW ent0 gaps G * cE) ∧
      LoadHolds rd (chain * x ^ monoRec) fsToken tok ∧
      ∃ o0 o1 t, ChainR rd (some tok) cells nb false [o0, o1, t] ∧
        LoadHolds rd (chain * x ^ monoRec) (monoRec + fsToken) t

variable {rd : Reader} {C : CallRel}

theorem mlRec_eval (ρ : MlName → E) : mlRec.eval ρ = ρ .chain * ρ .x ^ monoRec := by
  rw [mlRec, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

theorem mlNext_eval (ρ : MlName → E) : mlNext.eval ρ = ρ .x * gen := by
  rw [mlNext, Tm.eval, Tm.eval, Tm.eval, word_gen]

private theorem mlMsg_eval (ρ : MlName → E) (n : ℕ) :
    (mlMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
  simp [mlMsg, Tm.eval]

private theorem cells_of (cells : List E) (n : ℕ) (hl : cells.length = n) :
    ((List.range n).map fun i => cells.getD i 0) = cells :=
  List.ext_getElem (by simp [hl]) fun i _ h => by simp [List.getElem?_eq_getElem h]

theorem mlCov_eval (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (mlCov j).eval ρ = covW (ρ .cov0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mlCov, Tm.eval, covW, ih, hg]

theorem mlEnt_eval (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (mlEnt j).eval ρ = entW (ρ .ent0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mlEnt, Tm.eval, entW, ih, hg]

private theorem satList_map {α : Type} {ρ : MlName → E} (f : α → Cmd MlName) :
    ∀ l : List α, Cmd.SatList rd ρ (l.map f) ↔ ∀ x ∈ l, (f x).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | x :: l => by simp [Cmd.SatList, satList_map f l]

private theorem mlClaim_iff (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : Cmd.SatList rd ρ (mlClaim j) ↔
      LoadHolds rd (gaps.getD j 0) 0 (ρ (.gt j)) ∧
      LoadHolds rd (covW (ρ .cov0) gaps (j + 1)) j (ρ .mark) ∧
      ∀ c < claimCells, LoadHolds rd (entW (ρ .ent0) gaps (j + 1)) (claimCells * j + c)
        (ρ (.cell (claimCells * j + c))) := by
  rw [mlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, satList_map]
  simp only [Cmd.Sat, Tm.eval, mlCov_eval ρ gaps hg, mlEnt_eval ρ gaps hg, hg, List.mem_range]

/-- A frame calls no function. -/
theorem mlFrame_callsOk (G nb : ℕ) (cG cE : E) : Cmd.CallsOk C rd (mlFrame G nb cG cE) := by
  simp only [mlFrame, chainC, Cmd.callsOk_append, Cmd.callsOk_unroll]
  refine ⟨⟨⟨⟨⟨trivial, trivial, trivial⟩, fun j _ _ => ?_⟩, trivial, trivial, trivial, trivial⟩,
    fun _ _ _ => ⟨trivial, trivial⟩⟩, trivial, trivial⟩
  simp only [mlClaim, Cmd.callsOk_append]
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  induction (List.range claimCells) with
  | nil => trivial
  | cons a l ih => exact ⟨trivial, ih⟩

/-- A frame's gaps at a valuation of its names. -/
def mlGaps (ρ : MlName → E) (G : ℕ) : List E := (List.range G).map fun j => ρ (.gap j)

/-- **A frame's commands are its meaning**, forward, at the valuation's slot, entry, gaps and token. -/
theorem mlFrame_fwdAt {G nb : ℕ} {cG cE : E} {ρ : MlName → E}
    (h : Cmd.SatList rd ρ (mlFrame G nb cG cE)) :
    LoadHolds rd (ρ .chain * ρ .x ^ monoRec) keccakState (ρ .cov0) ∧
      LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (keccakState + 1) (ρ .ent0) ∧
      ∃ cells : List E, (mlGaps ρ G).length = G ∧ cells.length = claimCells * G ∧
        (∀ j < G, MonoClaimAt rd (ρ .cov0) (ρ .ent0) (ρ .mark) (mlGaps ρ G) j cells) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + keccakState) (covW (ρ .cov0) (mlGaps ρ G) G * cG) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + keccakState + 1)
          (entW (ρ .ent0) (mlGaps ρ G) G * cE) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) fsToken (ρ .tok) ∧
        ∃ o0 o1 t, ChainR rd (some (ρ .tok)) cells nb false [o0, o1, t] ∧
          LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + fsToken) t := by
  rw [mlFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_unroll] at h
  obtain ⟨⟨⟨⟨hA, hcl⟩, hB⟩, hch⟩, hC⟩ := h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, mlRec_eval, Tm.eval] at hA hB hC
  obtain ⟨hc0, he0⟩ := hA
  obtain ⟨hcG, heE, htok⟩ := hB
  let G' : List E := mlGaps ρ G
  have hG : ∀ j, j < G → ρ (.gap j) = G'.getD j 0 := fun j hj => by
    simp [G', mlGaps, List.getD_eq_getElem?_getD, hj]
  have hcov : ∀ j, j ≤ G → (mlCov j).eval ρ = covW (ρ .cov0) G' j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [mlCov, Tm.eval, covW, ih (by omega), hG j (by omega)]
  have hent : ∀ j, j ≤ G → (mlEnt j).eval ρ = entW (ρ .ent0) G' j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [mlEnt, Tm.eval, entW, ih (by omega), hG j (by omega)]
  refine ⟨hc0, he0,
    (List.range (claimCells * G)).map fun i => ρ (.cell i), by simp [mlGaps], by simp,
    fun j hj => ?_, by rw [← hcov G le_rfl]; exact hcG, by rw [← hent G le_rfl]; exact heE, htok,
    ρ (.out 0), ρ (.out 1), ρ (.out 2), ?_, hC⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [mlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, satList_map] at h
    simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨ρ (.gt j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
    · rw [← hcov (j + 1) hj]; exact h2
    · have := h3 c hc
      rw [hent (j + 1) hj] at this
      have hlt : claimCells * j + c < claimCells * G := by
        have : claimCells * (j + 1) ≤ claimCells * G := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      simpa [List.getD_eq_getElem?_getD, hlt] using this
  · have := chainC_chainR hch
    rwa [mlMsg_eval] at this

/-- **A frame's commands are its meaning**, forward. -/
private theorem mlFrame_fwd {G nb : ℕ} {cG cE : E} {ρ : MlName → E}
    (h : Cmd.SatList rd ρ (mlFrame G nb cG cE)) :
    MonoFrameM G nb cG cE rd (ρ .chain) (ρ .mark) (ρ .x) := by
  obtain ⟨h1, h2, cells, hr⟩ := mlFrame_fwdAt h
  exact ⟨_, _, _, h1, h2, _, cells, hr⟩

/-- **Frame `x` at its record's slot `cov0`, entry `ent0`, token `tok` and the gaps `gaps`**: `MonoFrameM`'s. -/
def MonoFrameAt (G nb : ℕ) (cG cE : E) (rd : Reader) (chain mark x cov0 ent0 tok : E) (gaps : List E) : Prop :=
  LoadHolds rd (chain * x ^ monoRec) keccakState cov0 ∧
    LoadHolds rd (chain * x ^ monoRec) (keccakState + 1) ent0 ∧
    ∃ cells : List E, gaps.length = G ∧ cells.length = claimCells * G ∧
      (∀ j < G, MonoClaimAt rd cov0 ent0 mark gaps j cells) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState) (covW cov0 gaps G * cG) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState + 1) (entW ent0 gaps G * cE) ∧
      LoadHolds rd (chain * x ^ monoRec) fsToken tok ∧
      ∃ o0 o1 t, ChainR rd (some tok) cells nb false [o0, o1, t] ∧
        LoadHolds rd (chain * x ^ monoRec) (monoRec + fsToken) t

theorem MonoFrameAt.frameM {G nb : ℕ} {cG cE chain mark x cov0 ent0 tok : E} {gaps : List E}
    (h : MonoFrameAt G nb cG cE rd chain mark x cov0 ent0 tok gaps) : MonoFrameM G nb cG cE rd chain mark x :=
  let ⟨h1, h2, cells, hr⟩ := h
  ⟨cov0, ent0, tok, h1, h2, gaps, cells, hr⟩

/-- **A frame's meaning gives its commands**, at a valuation naming its slot, entry, token and gaps. -/
theorem mlFrame_bwdAt {G nb : ℕ} {cG cE : E} {chain mark x cov0 ent0 tok : E} {gaps : List E}
    (h : MonoFrameAt G nb cG cE rd chain mark x cov0 ent0 tok gaps) (n : E) :
    ∃ ρ : MlName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .mark = mark ∧ ρ .cov0 = cov0 ∧
      ρ .ent0 = ent0 ∧ ρ .tok = tok ∧ (∀ j, ρ (.gap j) = gaps.getD j 0) ∧
      Cmd.SatList rd ρ (mlFrame G nb cG cE) := by
  obtain ⟨hc0, he0, cells, hlg, hl, hcl, hcG, heE, htok, o0, o1, t, hch, hst⟩ := h
  choose gt hgt using fun j (hj : j < G) => (hcl j hj).1
  let gtw : ℕ → E := fun j => if hj : j < G then gt j hj else 0
  obtain ⟨g, hg⟩ := chainC_of_chainR (t0 := some (.v MlName.tok)) (tk := fun j => .v (MlName.run j))
    (P := mlMsg (claimCells * G)) (out := [.v (.out 0), .v (.out 1), .v (.out 2)]) hch (by simp)
  let ρ : MlName → E := fun
    | .x => x | .n => n | .chain => chain | .mark => mark | .cov0 => cov0 | .ent0 => ent0
    | .tok => tok | .gap j => gaps.getD j 0 | .gt j => gtw j | .cell i => cells.getD i 0
    | .run j => g j | .out j => [o0, o1, t].getD j 0
  refine ⟨ρ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  have hrec : mlRec.eval ρ = chain * x ^ monoRec := mlRec_eval ρ
  rw [mlFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_unroll]
  refine ⟨⟨⟨⟨?_, fun j _ hj => ?_⟩, ?_⟩, hg ρ rfl ?_ rfl fun _ => rfl⟩, ?_⟩
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, hrec, Tm.eval]
    exact ⟨hc0, he0⟩
  · rw [mlClaim_iff ρ gaps (fun _ => rfl)]
    obtain ⟨-, h2, h3⟩ := hcl j hj
    exact ⟨by simp only [ρ, gtw, dite_eq_left hj]; exact hgt j hj, h2, fun c hc => h3 c hc⟩
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, hrec, Tm.eval,
      mlCov_eval ρ gaps (fun _ => rfl), mlEnt_eval ρ gaps (fun _ => rfl)]
    exact ⟨hcG, heE, htok⟩
  · rw [mlMsg_eval]
    exact cells_of cells _ hl
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, hrec, Tm.eval]
    exact hst

/-- **A frame's meaning gives its commands**, for a valuation of its names chosen from it. -/
private theorem mlFrame_bwd {G nb : ℕ} {cG cE : E} {chain mark x : E}
    (h : MonoFrameM G nb cG cE rd chain mark x) (n : E) :
    ∃ ρ : MlName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .mark = mark ∧
      Cmd.SatList rd ρ (mlFrame G nb cG cE) := by
  obtain ⟨cov0, ent0, tok, hc0, he0, gaps, cells, hr⟩ := h
  obtain ⟨ρ, h1, h2, h3, h4, -, -, -, -, hs⟩ := mlFrame_bwdAt (gaps := gaps) ⟨hc0, he0, cells, hr⟩ n
  exact ⟨ρ, h1, h2, h3, h4, hs⟩

/-- **A gap walk's loop body, its self-call under `C`**: frame `x`, then the call at `x · g` unless
`x · g = n`. -/
theorem mlpRef_semC (G nb : ℕ) (cG cE : E) (self : FnId) (R : Reader → List E → List E → Prop)
    (x n c m : E) :
    (mlpRef G nb cG cE self R).SemC C rd [x, n, c, m] [] ↔
      MonoFrameM G nb cG cE rd c m x ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, c, m] []) := by
  constructor
  · rintro ⟨ρ, hp, hb, -⟩
    simp only [mlpRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    rw [mlpRef, Cmd.satListC_append, Cmd.satListC_iff _ (mlFrame_callsOk G nb cG cE)] at hb
    obtain ⟨hf, hc⟩ := hb
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC] at hc
    obtain ⟨hK, -, hcall⟩ := hc
    have hnx : Tm.eval ρ mlNext = ρ .x * gen := mlNext_eval ρ
    refine ⟨mlFrame_fwd hf, ?_, fun h => ?_⟩
    · rw [← hnx]; exact hK
    · rw [← hnx] at h
      have := hcall h
      rw [← hnx]; exact this
  · rintro ⟨hf, hK, hcall⟩
    obtain ⟨ρ, h1, h2, h3, h4, hs⟩ := mlFrame_bwd hf n
    have hnx : Tm.eval ρ mlNext = x * gen := by rw [mlNext_eval, h1]
    refine ⟨ρ, by simp [mlpRef, h1, h2, h3, h4], ?_, rfl⟩
    rw [mlpRef, Cmd.satListC_append, Cmd.satListC_iff _ (mlFrame_callsOk G nb cG cE)]
    refine ⟨hs, ?_⟩
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC]
    refine ⟨?_, fun _ => trivial, fun h => ?_⟩
    · show IsInK (Tm.eval ρ mlNext + ρ .n); rw [hnx, h2]; exact hK
    · show C self [Tm.eval ρ mlNext, ρ .n, ρ .chain, ρ .mark] []
      rw [hnx, h2, h3, h4]
      exact hcall (by rw [← hnx, ← h2]; exact h)

end
end LeanVM.Guest.B1.Digest
