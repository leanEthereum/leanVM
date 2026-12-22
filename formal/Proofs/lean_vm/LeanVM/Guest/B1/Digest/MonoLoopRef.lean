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
coverage slot `cov0` and table entry `ent0` (cells `g^KECCAK_STATE`, `g^(KECCAK_STATE + 1)`); walks
`G` claims by hinted gaps (`child_claims_mono`, as `cmlClaim nc`); writes the walk's next slot and
entry, `covW G · g^G` and `entW nc G · g^(nc G)` (the constants `cG`, `cE`), into the next
record; hashes the `nc · G` cells in `nb` whole blocks continuing the record's state
(`recLoads`), the state they end on into the next record; then calls itself at `x · g` while
`x · g ≠ n`.

`mlpRef nc G nb cG cE self R` is that body read line by line (`LeanVM.Guest.Ref.Lang`), its self-call
`self`; `MonoFrameM nc` is the meaning of a frame, and `mlpRef_semC` the body's relation with its call
read under any call relation, from which `loop_iff` gives the loop's.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- The names of a gap walk's frame loop. -/
inductive MlName where
  | x | n | chain | mark | cov0 | ent0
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
  deriving DecidableEq

instance : Coded MlName where
  code
    | .x => 0
    | .n => 1
    | .chain => 2
    | .mark => 3
    | .cov0 => 4
    | .ent0 => 5
    | .rc c => 8 * c + 6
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
def mlEnt (nc : ℕ) : ℕ → Tm MlName
  | 0 => .v .ent0
  | j + 1 => .mul (mlEnt nc j) ((Tm.v (.gap j)).powC nc)

/-- Claim `j` of `child_claims_mono`: its gap read through, its coverage slot marked, its cells
read. -/
def mlClaim (nc j : ℕ) : List (Cmd MlName) :=
  [.load (.v (.gt j)) (.v (.gap j)) 0, .load (.v .mark) (mlCov (j + 1)) j] ++
    ((List.range nc).map fun c =>
      .load (.v (.cell (nc * j + c))) (mlEnt nc (j + 1)) (nc * j + c)) ++ padCmds MlName.cell nc j

/-- The `n` claim cells. -/
def mlMsg (n : ℕ) : List (Tm MlName) := (List.range n).map fun i => .v (.cell i)

/-- A big frame's entry step, `g^(nc · CLAIM_BIG)`, as the word the compiler folds, at the compiled sizes. -/
def eBig : ℕ → E
  | 3 => word 370832123625472 0
  | _ => word 91273758758513335 0

/-- A group frame's entry step, `g^(nc · CLAIM_GROUP)`, as the word the compiler folds, at the compiled sizes. -/
def eGroup : ℕ → E
  | 3 => word 2251799813685248 0
  | _ => word 56623104 0

/-- The next counter, `x · g`. -/
def mlNext : Tm MlName := .mul (.v .x) (.const (word 2 0))

/-- A frame: the record's slot and entry, the walk, the next record's
slot and entry, the record's state, the hash, its state stored in the next record. -/
def mlFrame (nc G nb : ℕ) (cG cE : E) : List (Cmd MlName) :=
  [.load (.v .cov0) mlRec keccakState, .load (.v .ent0) mlRec (keccakState + 1)] ++
    unroll 0 G (mlClaim nc) ++
    [.load (.mul (mlCov G) (.const cG)) mlRec (monoRec + keccakState),
      .load (.mul (mlEnt nc G) (.const cE)) mlRec (monoRec + keccakState + 1)] ++
    recLoads .rc mlRec 0 ++
    chainC (recTms .rc) (fun j => .v (.run j)) (mlMsg (nc * G)) nb false (recTms .out) ++
    recLoads .out mlRec monoRec

/-- **A gap walk's frame loop's body**, `G` claims a frame, calling itself (`self`, relation `R`). -/
def mlpRef (nc G nb : ℕ) (cG cE : E) (self : FnId) (R : Reader → List E → List E → Prop) : Func MlName where
  params := [.x, .n, .chain, .mark]
  body := mlFrame nc G nb cG cE ++
    [.ifNz (.add mlNext (.v .n)) [] [.call self R [mlNext, .v .n, .v .chain, .v .mark] []]]
  rets := []

/-- **Frame `x` of a gap walk's loop**: the record `rec = chain · x^MONO_REC` holds the walk's slot
`cov0` and entry `ent0` and the state `init`; `G` claims of gaps `gaps` (`MonoClaimAt`); the next
record the walk's end `covW G · cG`, `entW G · cE`, and the state the `nb` whole blocks of the
claims' cells continuing `init` write. -/
def MonoFrameM (nc G nb : ℕ) (cG cE : E) (rd : Reader) (chain mark x : E) : Prop :=
  ∃ cov0 ent0 init, LoadHolds rd (chain * x ^ monoRec) keccakState cov0 ∧
    LoadHolds rd (chain * x ^ monoRec) (keccakState + 1) ent0 ∧
    ∃ gaps cells : List E, gaps.length = G ∧ cells.length = nc * G ∧
      (∀ j < G, MonoClaimAt nc rd cov0 ent0 mark gaps j cells) ∧ (∀ j < G, PadAt nc j cells) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState) (covW cov0 gaps G * cG) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState + 1) (entW nc ent0 gaps G * cE) ∧
      RecAt rd (chain * x ^ monoRec) init ∧
      ∃ out, ChainR init cells nb false out ∧ RecAt rd (chain * x ^ monoRec * gen ^ monoRec) out

variable {rd : Reader} {C : CallRel}

theorem mlRec_eval (ρ : MlName → E) : mlRec.eval ρ = ρ .chain * ρ .x ^ monoRec := by
  rw [mlRec, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

theorem mlNext_eval (ρ : MlName → E) : mlNext.eval ρ = ρ .x * gen := by
  rw [mlNext, Tm.eval, Tm.eval, Tm.eval, word_gen]

private theorem mlMsg_eval (ρ : MlName → E) (n : ℕ) :
    (mlMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
  simp [mlMsg, Tm.eval]

theorem mlCov_eval (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (mlCov j).eval ρ = covW (ρ .cov0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mlCov, Tm.eval, covW, ih, hg]

theorem mlEnt_eval (hnc : 1 ≤ nc) (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (mlEnt nc j).eval ρ = entW nc (ρ .ent0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mlEnt, Tm.eval, entW, ih, hg, Tm.powC_eval ρ _ hnc]

private theorem satList_map {α : Type} {ρ : MlName → E} (f : α → Cmd MlName) :
    ∀ l : List α, Cmd.SatList rd ρ (l.map f) ↔ ∀ x ∈ l, (f x).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | x :: l => by simp [Cmd.SatList, satList_map f l]

private theorem mlClaim_iff (hnc : 1 ≤ nc) (ρ : MlName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : Cmd.SatList rd ρ (mlClaim nc j) ↔
      (LoadHolds rd (gaps.getD j 0) 0 (ρ (.gt j)) ∧
      LoadHolds rd (covW (ρ .cov0) gaps (j + 1)) j (ρ .mark) ∧
      ∀ c < nc, LoadHolds rd (entW nc (ρ .ent0) gaps (j + 1)) (nc * j + c)
        (ρ (.cell (nc * j + c)))) ∧
      (nc = pcsCells → IsInK (ρ (.cell (nc * j + (nc - 1))))) := by
  rw [mlClaim, Cmd.satList_append, padCmds_iff, List.cons_append, List.cons_append, List.nil_append,
    Cmd.satList_cons, Cmd.satList_cons, satList_map]
  simp only [Cmd.Sat, Tm.eval, mlCov_eval ρ gaps hg, mlEnt_eval hnc ρ gaps hg, hg, List.mem_range]

/-- A frame calls no function. -/
theorem mlFrame_callsOk (G nb : ℕ) (cG cE : E) : Cmd.CallsOk C rd (mlFrame nc G nb cG cE) := by
  simp only [mlFrame, chainC, recLoads, Cmd.callsOk_append, Cmd.callsOk_unroll]
  refine ⟨⟨⟨⟨⟨⟨trivial, trivial, trivial⟩, fun j _ _ => ?_⟩, trivial, trivial, trivial⟩,
    fun _ _ _ => ⟨trivial, trivial⟩⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩
  simp only [mlClaim, Cmd.callsOk_append]
  refine ⟨⟨⟨trivial, trivial, trivial⟩, ?_⟩, padCmds_callsOk _ _ _⟩
  induction (List.range nc) with
  | nil => trivial
  | cons a l ih => exact ⟨trivial, ih⟩

/-- A frame's gaps at a valuation of its names. -/
def mlGaps (ρ : MlName → E) (G : ℕ) : List E := (List.range G).map fun j => ρ (.gap j)

/-- **A frame's commands are its meaning**, forward, at the valuation's slot, entry, gaps and state. -/
theorem mlFrame_fwdPad (hnc : 1 ≤ nc) {G nb : ℕ} {cG cE : E} {ρ : MlName → E}
    (h : Cmd.SatList rd ρ (mlFrame nc G nb cG cE)) :
    LoadHolds rd (ρ .chain * ρ .x ^ monoRec) keccakState (ρ .cov0) ∧
      LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (keccakState + 1) (ρ .ent0) ∧
      ∃ cells : List E, (mlGaps ρ G).length = G ∧ cells.length = nc * G ∧
        (∀ j < G, MonoClaimAt nc rd (ρ .cov0) (ρ .ent0) (ρ .mark) (mlGaps ρ G) j cells) ∧
        (∀ j < G, PadAt nc j cells) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + keccakState) (covW (ρ .cov0) (mlGaps ρ G) G * cG) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + keccakState + 1)
          (entW nc (ρ .ent0) (mlGaps ρ G) G * cE) ∧
        RecAt rd (ρ .chain * ρ .x ^ monoRec) ((recTms .rc).map (Tm.eval ρ)) ∧
        ∃ out, ChainR ((recTms .rc).map (Tm.eval ρ)) cells nb false out ∧
          RecAt rd (ρ .chain * ρ .x ^ monoRec * gen ^ monoRec) out := by
  rw [mlFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_append, Cmd.satList_unroll, recLoads_iff, recLoads_iff,
    mlRec_eval, recAt_zero] at h
  obtain ⟨⟨⟨⟨⟨hA, hcl⟩, hB⟩, hst⟩, hch⟩, hC⟩ := h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, mlRec_eval, Tm.eval] at hA hB
  obtain ⟨hc0, he0⟩ := hA
  obtain ⟨hcG, heE⟩ := hB
  let G' : List E := mlGaps ρ G
  have hG : ∀ j, j < G → ρ (.gap j) = G'.getD j 0 := fun j hj => by
    simp [G', mlGaps, List.getD_eq_getElem?_getD, hj]
  have hcov : ∀ j, j ≤ G → (mlCov j).eval ρ = covW (ρ .cov0) G' j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [mlCov, Tm.eval, covW, ih (by omega), hG j (by omega)]
  have hent : ∀ j, j ≤ G → (mlEnt nc j).eval ρ = entW nc (ρ .ent0) G' j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [mlEnt, Tm.eval, entW, ih (by omega), hG j (by omega), Tm.powC_eval ρ _ hnc]
  refine ⟨hc0, he0,
    (List.range (nc * G)).map fun i => ρ (.cell i), by simp [mlGaps], by simp,
    fun j hj => ?_, fun j hj e => ?_, by rw [← hcov G le_rfl]; exact hcG, by rw [← hent G le_rfl]; exact heE, hst,
    _, ?_, hC⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [mlClaim, Cmd.satList_append, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, satList_map] at h
    simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
    refine ⟨⟨ρ (.gt j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
    · rw [← hcov (j + 1) hj]; exact h2
    · have := h3 c hc
      rw [hent (j + 1) hj] at this
      have hlt : nc * j + c < nc * G := by
        have : nc * (j + 1) ≤ nc * G := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      simpa [List.getD_eq_getElem?_getD, hlt] using this
  · have h := hcl j (Nat.zero_le j) hj
    rw [mlClaim, Cmd.satList_append, padCmds_iff] at h
    rw [getD_map_range _ (last_cell_lt hnc hj)]
    exact h.2 e
  · have := chainC_chainR hch
    rwa [mlMsg_eval] at this

/-- **A frame's commands are its meaning**, forward, without the entries' padding (`mlFrame_fwdPad`). -/
theorem mlFrame_fwdAt (hnc : 1 ≤ nc) {G nb : ℕ} {cG cE : E} {ρ : MlName → E}
    (h : Cmd.SatList rd ρ (mlFrame nc G nb cG cE)) :
    LoadHolds rd (ρ .chain * ρ .x ^ monoRec) keccakState (ρ .cov0) ∧
      LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (keccakState + 1) (ρ .ent0) ∧
      ∃ cells : List E, (mlGaps ρ G).length = G ∧ cells.length = nc * G ∧
        (∀ j < G, MonoClaimAt nc rd (ρ .cov0) (ρ .ent0) (ρ .mark) (mlGaps ρ G) j cells) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + keccakState) (covW (ρ .cov0) (mlGaps ρ G) G * cG) ∧
        LoadHolds rd (ρ .chain * ρ .x ^ monoRec) (monoRec + keccakState + 1)
          (entW nc (ρ .ent0) (mlGaps ρ G) G * cE) ∧
        RecAt rd (ρ .chain * ρ .x ^ monoRec) ((recTms .rc).map (Tm.eval ρ)) ∧
        ∃ out, ChainR ((recTms .rc).map (Tm.eval ρ)) cells nb false out ∧
          RecAt rd (ρ .chain * ρ .x ^ monoRec * gen ^ monoRec) out :=
  let ⟨h1, h2, cells, hg, hl, hcl, _, hr⟩ := mlFrame_fwdPad hnc h
  ⟨h1, h2, cells, hg, hl, hcl, hr⟩

/-- **A frame's commands are its meaning**, forward. -/
private theorem mlFrame_fwd (hnc : 1 ≤ nc) {G nb : ℕ} {cG cE : E} {ρ : MlName → E}
    (h : Cmd.SatList rd ρ (mlFrame nc G nb cG cE)) :
    MonoFrameM nc G nb cG cE rd (ρ .chain) (ρ .mark) (ρ .x) := by
  obtain ⟨h1, h2, cells, hr⟩ := mlFrame_fwdPad hnc h
  exact ⟨_, _, _, h1, h2, _, cells, hr⟩

/-- **Frame `x` at its record's slot `cov0`, entry `ent0`, state `init` and the gaps `gaps`**:
`MonoFrameM`'s. -/
def MonoFrameAt (nc G nb : ℕ) (cG cE : E) (rd : Reader) (chain mark x cov0 ent0 : E) (init gaps : List E) :
    Prop :=
  LoadHolds rd (chain * x ^ monoRec) keccakState cov0 ∧
    LoadHolds rd (chain * x ^ monoRec) (keccakState + 1) ent0 ∧
    ∃ cells : List E, gaps.length = G ∧ cells.length = nc * G ∧
      (∀ j < G, MonoClaimAt nc rd cov0 ent0 mark gaps j cells) ∧ (∀ j < G, PadAt nc j cells) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState) (covW cov0 gaps G * cG) ∧
      LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState + 1) (entW nc ent0 gaps G * cE) ∧
      RecAt rd (chain * x ^ monoRec) init ∧
      ∃ out, ChainR init cells nb false out ∧ RecAt rd (chain * x ^ monoRec * gen ^ monoRec) out

theorem MonoFrameAt.frameM {G nb : ℕ} {cG cE chain mark x cov0 ent0 : E} {init gaps : List E}
    (h : MonoFrameAt nc G nb cG cE rd chain mark x cov0 ent0 init gaps) : MonoFrameM nc G nb cG cE rd chain mark x :=
  let ⟨h1, h2, cells, hr⟩ := h
  ⟨cov0, ent0, init, h1, h2, gaps, cells, hr⟩

/-- **A frame's meaning gives its commands**, at a valuation naming its slot, entry, state and gaps. -/
theorem mlFrame_bwdAt (hnc : 1 ≤ nc) {G nb : ℕ} {cG cE : E} {chain mark x cov0 ent0 : E} {init gaps : List E}
    (h : MonoFrameAt nc G nb cG cE rd chain mark x cov0 ent0 init gaps) (n : E) :
    ∃ ρ : MlName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .mark = mark ∧ ρ .cov0 = cov0 ∧
      ρ .ent0 = ent0 ∧ (∀ c, ρ (.rc c) = init.getD c 0) ∧ (∀ j, ρ (.gap j) = gaps.getD j 0) ∧
      Cmd.SatList rd ρ (mlFrame nc G nb cG cE) := by
  obtain ⟨hc0, he0, cells, hlg, hl, hcl, hpad, hcG, heE, hst, out, hch, hout⟩ := h
  choose gt hgt using fun j (hj : j < G) => (hcl j hj).1
  let gtw : ℕ → E := fun j => if hj : j < G then gt j hj else 0
  obtain ⟨g, hg⟩ := chainC_of_chainR (rd := rd) (st := recTms MlName.rc) (tk := fun j => .v (MlName.run j))
    (P := mlMsg (nc * G)) (out := recTms MlName.out) hch
  let ρ : MlName → E := fun
    | .x => x | .n => n | .chain => chain | .mark => mark | .cov0 => cov0 | .ent0 => ent0
    | .rc c => init.getD c 0 | .gap j => gaps.getD j 0 | .gt j => gtw j | .cell i => cells.getD i 0
    | .run j => g j | .out j => out.getD j 0
  have hi : (recTms MlName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
  have ho : (recTms MlName.out).map (Tm.eval ρ) = out := recTms_of hout.1 fun _ => rfl
  refine ⟨ρ, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  have hrec : mlRec.eval ρ = chain * x ^ monoRec := mlRec_eval ρ
  rw [mlFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_append, Cmd.satList_unroll, recLoads_iff, recLoads_iff, hrec,
    recAt_zero, hi, ho]
  refine ⟨⟨⟨⟨⟨?_, fun j _ hj => ?_⟩, ?_⟩, hst⟩, hg ρ hi ?_ ho fun _ => rfl⟩, hout⟩
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, hrec, Tm.eval]
    exact ⟨hc0, he0⟩
  · rw [mlClaim_iff hnc ρ gaps (fun _ => rfl)]
    obtain ⟨-, h2, h3⟩ := hcl j hj
    exact ⟨⟨by simp only [ρ, gtw, dite_eq_left hj]; exact hgt j hj, h2, fun c hc => h3 c hc⟩, hpad j hj⟩
  · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, hrec, Tm.eval,
      mlCov_eval ρ gaps (fun _ => rfl), mlEnt_eval hnc ρ gaps (fun _ => rfl)]
    exact ⟨hcG, heE⟩
  · rw [mlMsg_eval]
    exact cells_of cells _ hl

/-- **A frame's meaning gives its commands**, for a valuation of its names chosen from it. -/
private theorem mlFrame_bwd (hnc : 1 ≤ nc) {G nb : ℕ} {cG cE : E} {chain mark x : E}
    (h : MonoFrameM nc G nb cG cE rd chain mark x) (n : E) :
    ∃ ρ : MlName → E, ρ .x = x ∧ ρ .n = n ∧ ρ .chain = chain ∧ ρ .mark = mark ∧
      Cmd.SatList rd ρ (mlFrame nc G nb cG cE) := by
  obtain ⟨cov0, ent0, init, hc0, he0, gaps, cells, hr⟩ := h
  obtain ⟨ρ, h1, h2, h3, h4, -, -, -, -, hs⟩ := mlFrame_bwdAt hnc (gaps := gaps) ⟨hc0, he0, cells, hr⟩ n
  exact ⟨ρ, h1, h2, h3, h4, hs⟩

/-- **A gap walk's loop body, its self-call under `C`**: frame `x`, then the call at `x · g` unless
`x · g = n`. -/
theorem mlpRef_semC (hnc : 1 ≤ nc) (G nb : ℕ) (cG cE : E) (self : FnId) (R : Reader → List E → List E → Prop)
    (x n c m : E) :
    (mlpRef nc G nb cG cE self R).SemC C rd [x, n, c, m] [] ↔
      MonoFrameM nc G nb cG cE rd c m x ∧ IsInK (x * gen + n) ∧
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
    refine ⟨mlFrame_fwd hnc hf, ?_, fun h => ?_⟩
    · rw [← hnx]; exact hK
    · rw [← hnx] at h
      have := hcall h
      rw [← hnx]; exact this
  · rintro ⟨hf, hK, hcall⟩
    obtain ⟨ρ, h1, h2, h3, h4, hs⟩ := mlFrame_bwd hnc hf n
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
