/-
  LeanVM.Guest.B1.Digest.MonoLoopRef

  The frame loops of `child_claim_list_mono`: their reference function and the meaning of one frame.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLastRef
public import LeanVM.Guest.B1.Digest.RecRef
import Mathlib.Data.List.GetD

/-!
# A gap walk's frame loop, from its source

`child_claim_list_mono` walks a list's frames in `mul_range` loops of `G` claims a frame
(`mono_frame`) (`CLAIM_BIG`, or `CLAIM_GROUP`). Frame `x` reads the record `rec = chain · x^MONO_REC`: its
slot `slot0` (cell `g^KECCAK_STATE`); walks `G` claims by hinted gaps (`child_claims_mono`, as `mlClaim`);
writes the walk's next slot, `slotW G · g^(SLOT_CELLS G)` (the constant `cS`), into the next
record; hashes the `CLAIM_CELLS · G` cells in `nb` whole blocks continuing the record's state
(`recLoads`), the state they end on into the next record; then calls itself at `x · g` while
`x · g ≠ n`.

`mlpRef G nb cS self R` is that body read line by line (`LeanVM.Guest.Ref.Lang`), its self-call
`self`; `MonoFrameM` is the meaning of a frame, and `mlpRef_semC` the body's relation with its call
read under any call relation, from which `loop_iff` gives the loop's.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of a gap walk's frame loop. -/
inductive MlName where
  | x | n | chain | mark | slot0
  /-- Claim `j`'s hinted gap, and the word read through it. -/
  | gap (j : ℕ) | gt (j : ℕ)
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

instance : Coded MlName where
  code
    | .x => 0
    | .n => 1
    | .chain => 2
    | .mark => 3
    | .slot0 => 4
    | .rc c => 8 * c + 6
    | .gap j => 8 * j + 7
    | .gt j => 8 * j + 8
    | .cell i => 8 * i + 9
    | .run j => 8 * j + 10
    | .out j => 8 * j + 11
    | .half j => 8 * j + 12

/-- The record `chain · x^MONO_REC`. -/
def mlRec : Tm MlName := .mul (.v .chain) ((Tm.v .x).powC monoRec)

/-- The walk's slot after `j` claims, less the `j` slots before it. -/
def mlSlot : ℕ → Tm MlName
  | 0 => .v .slot0
  | j + 1 => .mul (mlSlot j) (.v (.gap j))

/-- Claim `j` of `child_claims_mono`: its gap read through, its slot marked, its cells read. -/
def mlClaim (j : ℕ) : List (Cmd MlName) :=
  [.load (.v (.gt j)) (.v (.gap j)) 0, .load (.v .mark) (mlSlot (j + 1)) (slotCells * j + claimCells)] ++
    (List.range claimCells).map fun c =>
      .load (.v (.cell (claimCells * j + c))) (mlSlot (j + 1)) (slotCells * j + c)

/-- The `n` claim cells. -/
def mlMsg (n : ℕ) : List (Tm MlName) := (List.range n).map fun i => .v (.cell i)

/-- The next counter, `x · g`. -/
def mlNext : Tm MlName := .mul (.v .x) (.const (word 2 0))

/-- A frame: the record's slot, the walk, the next record's slot, the record's state, the hash, its state stored in the next record. -/
def mlFrame (G nb : ℕ) (cS : E) : List (Cmd MlName) :=
  [.load (.v .slot0) mlRec keccakState] ++
    unroll 0 G mlClaim ++
    [.load (.mul (mlSlot G) (.const cS)) mlRec (monoRec + keccakState)] ++
    recLoads .rc mlRec 0 ++
    absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
      (mlMsg (claimCells * G)) nb (recTms .out) (.state .even) ++
    recLoads .out mlRec monoRec

/-- **A gap walk's frame loop's body**, `G` claims a frame, calling itself (`self`, relation `R`). -/
def mlpRef (G nb : ℕ) (cS : E) (self : FnId) (R : Reader → List E → List E → Prop) : Func MlName where
  params := [.x, .n, .chain, .mark]
  body := mlFrame G nb cS ++
    [.ifNz (.add mlNext (.v .n)) [] [.call self R [mlNext, .v .n, .v .chain, .v .mark] []]]
  rets := []

/-- **Frame `x` of a gap walk's loop**: the record `rec = chain · x^MONO_REC` holds the walk's slot
`slot0` and the state `init`; `G` claims of gaps `gaps` (`MonoClaimAt`); the next
record the walk's end `slotW G · cS`, and the state the `nb` whole blocks of the
claims' cells continuing `init` write. -/
def MonoFrameM (G nb : ℕ) (cS : E) (rd : Reader) (chain mark x : E) : Prop :=
  ∃ slot0 init, LoadHolds rd (chain * x ^ monoRec) keccakState slot0 ∧
    ∃ gaps cells : List E, gaps.length = G ∧ cells.length = claimCells * G ∧
      (∀ j < G, MonoClaimAt rd slot0 mark gaps j cells) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState) (slotW slot0 gaps G * cS) ∧
      RecAt rd (chain * x ^ monoRec) init ∧
      ∃ out, ChainR init cells nb (.state .even) out ∧ RecAt rd (chain * x ^ monoRec * gen ^ monoRec) out

variable {rd : Reader} {C : CallRel}

theorem mlRec_eval (ρ : MlName → E) : mlRec.eval ρ = ρ .chain * ρ .x ^ monoRec := by
  rw [mlRec, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

theorem mlNext_eval (ρ : MlName → E) : mlNext.eval ρ = ρ .x * gen := by
  rw [mlNext, Tm.eval, Tm.eval, Tm.eval, word_gen]

private theorem mlMsg_eval (ρ : MlName → E) (n : ℕ) :
    (mlMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
  simp [mlMsg, Tm.eval]

theorem mlSlot_eval (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (mlSlot j).eval ρ = slotW (ρ .slot0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mlSlot, Tm.eval, slotW, ih, hg]

private theorem satList_map {α : Type} {ρ : MlName → E} (f : α → Cmd MlName) :
    ∀ l : List α, Cmd.SatList rd ρ (l.map f) ↔ ∀ x ∈ l, (f x).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | x :: l => by simp [Cmd.SatList, satList_map f l]

private theorem mlClaim_iff (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : Cmd.SatList rd ρ (mlClaim j) ↔
      LoadHolds rd (gaps.getD j 0) 0 (ρ (.gt j)) ∧
      LoadHolds rd (slotW (ρ .slot0) gaps (j + 1)) (slotCells * j + claimCells) (ρ .mark) ∧
      ∀ c < claimCells, LoadHolds rd (slotW (ρ .slot0) gaps (j + 1)) (slotCells * j + c)
        (ρ (.cell (claimCells * j + c))) := by
  rw [mlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, satList_map]
  simp only [Cmd.Sat, Tm.eval, mlSlot_eval ρ gaps hg, hg, List.mem_range]

/-- A frame calls no function. -/
theorem mlFrame_callsOk (G nb : ℕ) (cS : E) : Cmd.CallsOk C rd (mlFrame G nb cS) := by
  simp only [mlFrame, recLoads, Cmd.callsOk_append, Cmd.callsOk_unroll, absorbCmds_callsOk]
  refine ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, fun j _ _ => ?_⟩, trivial, trivial⟩,
    fun _ _ _ => ⟨trivial, trivial⟩⟩, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩
  simp only [mlClaim, Cmd.callsOk_append]
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  induction (List.range claimCells) with
  | nil => trivial
  | cons a l ih => exact ⟨trivial, ih⟩

/-- A frame's gaps at a valuation of its names. -/
def mlGaps (ρ : MlName → E) (G : ℕ) : List E := (List.range G).map fun j => ρ (.gap j)

/-- **A frame's commands are its meaning**, forward, at the valuation's slot, gaps and state. -/
theorem mlFrame_fwdAt {G nb : ℕ} {cS : E} {ρ : MlName → E}
    (hB : 17 * nb ≤ 2 * (claimCells * G))
    (h : Cmd.SatList rd ρ (mlFrame G nb cS)) :
    LoadHolds rd (ρ .chain * ρ .x ^ monoRec) keccakState (ρ .slot0) ∧
      ∃ cells : List E, (mlGaps ρ G).length = G ∧ cells.length = claimCells * G ∧
        (∀ j < G, MonoClaimAt rd (ρ .slot0) (ρ .mark) (mlGaps ρ G) j cells) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + keccakState)
          (slotW (ρ .slot0) (mlGaps ρ G) G * cS) ∧
        RecAt rd (ρ .chain * ρ .x ^ monoRec) ((recTms .rc).map (Tm.eval ρ)) ∧
        ∃ out, ChainR ((recTms .rc).map (Tm.eval ρ)) cells nb (.state .even) out ∧
          RecAt rd (ρ .chain * ρ .x ^ monoRec * gen ^ monoRec) out := by
  rw [mlFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_append, Cmd.satList_unroll, recLoads_iff, recLoads_iff,
    mlRec_eval, recAt_zero] at h
  obtain ⟨⟨⟨⟨⟨hA, hcl⟩, hE⟩, hst⟩, hch⟩, hC⟩ := h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, mlRec_eval, Tm.eval] at hA hE
  let G' : List E := mlGaps ρ G
  have hG : ∀ j, j < G → ρ (.gap j) = G'.getD j 0 := fun j hj => by
    simp [G', mlGaps, List.getD_eq_getElem?_getD, hj]
  have hslot : ∀ j, j ≤ G → (mlSlot j).eval ρ = slotW (ρ .slot0) G' j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [mlSlot, Tm.eval, slotW, ih (by omega), hG j (by omega)]
  refine ⟨hA,
    (List.range (claimCells * G)).map fun i => ρ (.cell i), by simp [mlGaps], by simp,
    fun j hj => ?_, by rw [← hslot G le_rfl]; exact hE, hst,
    _, ?_, hC⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [mlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, satList_map] at h
    simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨ρ (.gt j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
    · rw [← hslot (j + 1) hj]; exact h2
    · have := h3 c hc
      rw [hslot (j + 1) hj] at this
      have hlt : claimCells * j + c < claimCells * G := by
        have : claimCells * (j + 1) ≤ claimCells * G := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      simpa [List.getD_eq_getElem?_getD, hlt] using this
  · have := absorbCmds_chainR (splitVars_of (by simpa [mlMsg] using hB) (by simp [mlMsg])) hch
    rwa [mlMsg_eval] at this

/-- **A frame's commands are its meaning**, forward. -/
private theorem mlFrame_fwd {G nb : ℕ} {cS : E} {ρ : MlName → E}
    (hB : 17 * nb ≤ 2 * (claimCells * G))
    (h : Cmd.SatList rd ρ (mlFrame G nb cS)) :
    MonoFrameM G nb cS rd (ρ .chain) (ρ .mark) (ρ .x) := by
  obtain ⟨h1, cells, hr⟩ := mlFrame_fwdAt hB h
  exact ⟨_, _, h1, _, cells, hr⟩

/-- **Frame `x` at its record's slot `slot0`, state `init` and the gaps `gaps`**:
`MonoFrameM`'s. -/
def MonoFrameAt (G nb : ℕ) (cS : E) (rd : Reader) (chain mark x slot0 : E) (init gaps : List E) :
    Prop :=
  LoadHolds rd (chain * x ^ monoRec) keccakState slot0 ∧
    ∃ cells : List E, gaps.length = G ∧ cells.length = claimCells * G ∧
      (∀ j < G, MonoClaimAt rd slot0 mark gaps j cells) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState) (slotW slot0 gaps G * cS) ∧
      RecAt rd (chain * x ^ monoRec) init ∧
      ∃ out, ChainR init cells nb (.state .even) out ∧ RecAt rd (chain * x ^ monoRec * gen ^ monoRec) out

theorem MonoFrameAt.frameM {G nb : ℕ} {cS chain mark x slot0 : E} {init gaps : List E}
    (h : MonoFrameAt G nb cS rd chain mark x slot0 init gaps) : MonoFrameM G nb cS rd chain mark x :=
  let ⟨h1, cells, hr⟩ := h
  ⟨slot0, init, h1, gaps, cells, hr⟩

/-- **A frame's meaning gives its commands**, at a valuation naming its slot, state and gaps. -/
theorem mlFrame_bwdAt {G nb : ℕ} {cS : E} {chain mark x slot0 : E} {init gaps : List E}
    (hB : 17 * nb ≤ 2 * (claimCells * G))
    (h : MonoFrameAt G nb cS rd chain mark x slot0 init gaps) (n : E) :
    ∃ ρ : MlName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .mark = mark ∧ ρ .slot0 = slot0 ∧
      (∀ c, ρ (.rc c) = init.getD c 0) ∧ (∀ j, ρ (.gap j) = gaps.getD j 0) ∧
      Cmd.SatList rd ρ (mlFrame G nb cS) := by
  obtain ⟨hc0, cells, hlg, hl, hcl, hcG, hst, out, hch, hout⟩ := h
  choose gt hgt using fun j (hj : j < G) => (hcl j hj).1
  let gtw : ℕ → E := fun j => if hj : j < G then gt j hj else 0
  obtain ⟨g, w, hg⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms MlName.rc)
    (tk := fun j => .v (MlName.run j)) (sp := fun j => .v (MlName.half j))
    (P := mlMsg (claimCells * G)) (out := recTms MlName.out)
    (splitVars_of (by simpa [mlMsg] using hB) (by simp [mlMsg])) hch
  let ρ : MlName → E := fun
    | .x => x | .n => n | .chain => chain | .mark => mark | .slot0 => slot0
    | .rc c => init.getD c 0 | .gap j => gaps.getD j 0 | .gt j => gtw j | .cell i => cells.getD i 0
    | .run j => g j | .half j => w j | .out j => out.getD j 0
  have hi : (recTms MlName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
  have ho : (recTms MlName.out).map (Tm.eval ρ) = out := recTms_of hout.1 fun _ => rfl
  refine ⟨ρ, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  have hrec : mlRec.eval ρ = chain * x ^ monoRec := mlRec_eval ρ
  rw [mlFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_append, Cmd.satList_unroll, recLoads_iff, recLoads_iff, hrec,
    recAt_zero, hi, ho]
  refine ⟨⟨⟨⟨⟨?_, fun j _ hj => ?_⟩, ?_⟩, hst⟩, hg ρ hi ?_ ho (fun _ => rfl) fun _ => rfl⟩, hout⟩
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, hrec, Tm.eval]
    exact hc0
  · rw [mlClaim_iff ρ gaps (fun _ => rfl)]
    obtain ⟨-, h2, h3⟩ := hcl j hj
    exact ⟨by simp only [ρ, gtw, dite_eq_left hj]; exact hgt j hj, h2, fun c hc => h3 c hc⟩
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, hrec, Tm.eval,
      mlSlot_eval ρ gaps (fun _ => rfl)]
    exact hcG
  · rw [mlMsg_eval]
    exact cells_of cells _ hl

/-- **A frame's meaning gives its commands**, for a valuation of its names chosen from it. -/
private theorem mlFrame_bwd {G nb : ℕ} {cS : E} {chain mark x : E}
    (hB : 17 * nb ≤ 2 * (claimCells * G))
    (h : MonoFrameM G nb cS rd chain mark x) (n : E) :
    ∃ ρ : MlName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .mark = mark ∧
      Cmd.SatList rd ρ (mlFrame G nb cS) := by
  obtain ⟨slot0, init, hc0, gaps, cells, hr⟩ := h
  obtain ⟨ρ, h1, h2, h3, h4, -, -, -, hs⟩ := mlFrame_bwdAt (gaps := gaps) hB ⟨hc0, cells, hr⟩ n
  exact ⟨ρ, h1, h2, h3, h4, hs⟩

/-- **A gap walk's loop body, its self-call under `C`**: frame `x`, then the call at `x · g` unless
`x · g = n`. -/
theorem mlpRef_semC (G nb : ℕ) (hB : 17 * nb ≤ 2 * (claimCells * G)) (cS : E) (self : FnId)
    (R : Reader → List E → List E → Prop) (x n c m : E) :
    (mlpRef G nb cS self R).SemC C rd [x, n, c, m] [] ↔
      MonoFrameM G nb cS rd c m x ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, c, m] []) := by
  constructor
  · rintro ⟨ρ, hp, hb, -⟩
    simp only [mlpRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    rw [mlpRef, Cmd.satListC_append, Cmd.satListC_iff _ (mlFrame_callsOk G nb cS)] at hb
    obtain ⟨hf, hc⟩ := hb
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC] at hc
    obtain ⟨hK, -, hcall⟩ := hc
    have hnx : Tm.eval ρ mlNext = ρ .x * gen := mlNext_eval ρ
    refine ⟨mlFrame_fwd hB hf, ?_, fun h => ?_⟩
    · rw [← hnx]; exact hK
    · rw [← hnx] at h
      have := hcall h
      rw [← hnx]; exact this
  · rintro ⟨hf, hK, hcall⟩
    obtain ⟨ρ, h1, h2, h3, h4, hs⟩ := mlFrame_bwd hB hf n
    have hnx : Tm.eval ρ mlNext = x * gen := by rw [mlNext_eval, h1]
    refine ⟨ρ, by simp [mlpRef, h1, h2, h3, h4], ?_, rfl⟩
    rw [mlpRef, Cmd.satListC_append, Cmd.satListC_iff _ (mlFrame_callsOk G nb cS)]
    refine ⟨hs, ?_⟩
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC]
    refine ⟨?_, fun _ => trivial, fun h => ?_⟩
    · show IsInK (Tm.eval ρ mlNext + ρ .n); rw [hnx, h2]; exact hK
    · show C self [Tm.eval ρ mlNext, ρ .n, ρ .chain, ρ .mark] []
      rw [hnx, h2, h3, h4]
      exact hcall (by rw [← hnx, ← h2]; exact h)

end
end LeanVM.Guest.B1.Digest
