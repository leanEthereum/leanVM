module

public import ProverAsm.Model.OrchA.Pcs
public import ProverAsm.Model.OrchA.Shape
public import ProverAsm.Model.Whir.StackOpen.Full

/-!
# The stacked opening's contract, from `open_batch_mixed_whir_stacked`'s model

The orchestration's contract on `stack_open::open_batch_mixed_whir_stacked` (`Stages.openBatch`),
from lane A's model of it with its recursive prover (`StackOpen.openBatchMixedWhirStacked`,
`StackOpen.recursiveOf`, `StackOpen.stackedOpening_eq`).

The glue: the orchestration's point claims and ring-switched claims are the model's
(`pointSO`, `ringSO`); `Callees.openBatch` is `openBatchA`, the model on the WHIR ladder of the
stack's log-size and the rate. A claim's offset in the stack is its placement's index, which the
model reads as its block (`blockOff`): the two agree on a layout whose placements are aligned
blocks inside the stack (`LayoutAligned`). The Rust's stack `q` cuts the specification's
(`StackCut`), whose stack table is the same (`stackTableA_cut`).

Hypotheses: the layout's alignment (`LayoutAligned`, a fact of `stackOffsets`), the WHIR ladder of
the stack (`hlad`, the verifier's admissibility), `Terms::project`'s meaning (`ProjectSpec`, the
projection's model), and the Keccak opening's point on `q_keccak`'s variables (`hpt`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch

@[expose] public section

variable {T : Types}

/-! ## The glue -/

/-- `pcs::StackClaim::Point` as the stacked opening model's. -/
def pointSO (c : Orch.StackClaim) : Whir.StackOpen.PointClaim := ⟨c.offset, c.lowPoint, c.value⟩

/-- `pcs::RingSwitchOpen` as the stacked opening model's, each claim's slices as an array. -/
def ringSO (r : Orch.RingSwitchOpen) : Whir.StackOpen.RingSwitchOpen :=
  ⟨r.offset, r.claims.map fun c ↦ ⟨c.suffixPoint, (c.sHatV.getD []).toArray⟩⟩

/-- **`open_batch_mixed_whir_stacked` as the orchestration calls it** (`Callees.openBatch`): the
model with its recursive prover on the ladder of the stack's log-size `μ` and the rate `ρ`, with
`threads` threads, `nLanes` committed lanes and the chunks `chunkOf`; nothing off the ladder,
where `derive_config` fails. -/
def openBatchA (threads nLanes : Nat) (chunkOf : Nat → Nat) (μ ρ : Nat) (q : Array K)
    (points : List Orch.StackClaim) (ring : Orch.RingSwitchOpen) : Script Unit :=
  match Whir.ladder μ ρ with
  | none => .ret ()
  | some config =>
    Whir.StackOpen.openBatchMixedWhirStacked
      (Whir.StackOpen.recursiveOf config μ threads nLanes chunkOf q) μ Whir.initialFold q
      (points.map pointSO) (ringSO ring)

/-- **A layout's placements are aligned blocks inside its stack**: each column's block of
`2^v` words starts at a multiple of `2^v` and ends within the stack. -/
def LayoutAligned (layout : LeanVM.Protocol.Verifier.Layout) : Prop :=
  ∀ c, 2 ^ (layout.placement c).variableCount ∣ (layout.placement c).index ∧
    (layout.placement c).index + 2 ^ (layout.placement c).variableCount ≤ 2 ^ layout.stackLog

/-- An aligned block's offset is its index. -/
theorem blockOff_aligned {μ v index : Nat} (hd : 2 ^ v ∣ index) (hle : index + 2 ^ v ≤ 2 ^ μ) :
    blockOff μ v index = index ∧ v ≤ μ := by
  have hv : v ≤ μ := by
    by_contra h
    have : 2 ^ μ < 2 ^ v := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  refine ⟨?_, hv⟩
  obtain ⟨k, rfl⟩ := hd
  have hk : k < 2 ^ (μ - v) := by
    have h2 : 2 ^ μ = 2 ^ v * 2 ^ (μ - v) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h2] at hle
    have : 2 ^ v * (k + 1) ≤ 2 ^ v * 2 ^ (μ - v) := by rw [Nat.mul_add, Nat.mul_one]; exact hle
    have := Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos v)
    omega
  unfold blockOff
  rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos v), Nat.mod_eq_of_lt hk, Nat.mul_comm]

/-- The stack table of a cut stack is the whole stack's. -/
theorem stackTableA_cut {q stack : Array K} {μ : Nat} (hcut : StackCut q stack μ) :
    stackTableA μ q = stackTableA μ stack := by
  obtain ⟨-, -, -, hpre⟩ := hcut
  simp only [stackTableA, hpre]

theorem openingFast_cut {q stack : Array K} {μ : Nat} (hcut : StackCut q stack μ) (R : Nat)
    (claims : List ClaimDesc) : openingFast μ R q claims = openingFast μ R stack claims := by
  unfold openingFast
  rw [stackTableA_cut hcut]

/-- A layout's stack has at least `2^minLogStack` words. -/
theorem minLogStack_le_of_buildLayout {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {L : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some L) :
    Whir.minLogStack ≤ L.stackLog := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · cases h
      exact le_max_left _ _
    · cases h

/-- A witness's stack has at least `2^minLogStack` words. -/
theorem minLogStack_le {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : Whir.minLogStack ≤ W.layout.stackLog :=
  minLogStack_le_of_buildLayout (witness_buildLayout hW)

/-! ## The contract -/

/-- **The stacked opening** (`Stages.openBatch`, with the Keccak opening's 64 slices on
`q_keccak`'s variables): the ring switch then the WHIR opening of the claims and the witness's
stack, from the stacked opening's model (`StackOpen.stackedOpening_eq`). -/
theorem openBatch_of (C : Callees T) (threads nLanes : Nat) (chunkOf : Nat → Nat)
    (hopen : C.openBatch = openBatchA threads nLanes chunkOf)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {q : Array K}
    (hcut : StackCut q W.stack W.layout.stackLog) (haligned : LayoutAligned W.layout) {ρ : Nat}
    (hlad : ∃ config, Whir.ladder W.layout.stackLog ρ = some config)
    (hproj : ∀ point descs B, Whir.StackOpen.BasisOf q W.layout.stackLog W.layout point descs B →
      Whir.StackOpen.ProjectSpec B.terms threads q) :
    ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
      ∀ point slices, slices.length = 64 →
        point.length = (W.layout.placement qkeccak).variableCount →
        C.openBatch W.layout.stackLog ρ q points
            ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
          (ringFast point slices).bind fun r ↦
            openingFast W.layout.stackLog ρ W.stack (r.claim W.layout :: descs) := by
  intro points descs hrel point slices _ hpt
  obtain ⟨config, hcfg⟩ := hlad
  set μ := W.layout.stackLog
  have h6 : 6 ≤ μ := le_trans (by decide) (minLogStack_le hW)
  obtain ⟨n, hn, hsize, -⟩ := id hcut
  -- every column's offset is its block
  have hoff : ∀ c, blockOff μ (W.layout.placement c).variableCount (W.layout.placement c).index =
      (W.layout.placement c).index ∧ (W.layout.placement c).variableCount ≤ μ :=
    fun c ↦ blockOff_aligned (haligned c).1 (haligned c).2
  -- the claims as the model receives them
  have hpoints : points.map pointSO = descs.map (Whir.StackOpen.toPoint μ) ∧
      ∀ d ∈ descs, Whir.StackOpen.Sliced μ d ∧ Whir.StackOpen.isRing d = false := by
    induction hrel with
    | nil => exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons hr _ ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨?_, fun d hd ↦ ?_⟩
      · simp only [List.map_cons, ih1, List.cons.injEq, and_true]
        cases hr with
        | column c h =>
          simp only [pointSO, Whir.StackOpen.toPoint, (hoff c.column).1]
        | ood z v h => rfl
      · rcases List.mem_cons.1 hd with rfl | hd
        · cases hr with
          | column c h => exact ⟨⟨h, (hoff c.column).2, rfl⟩, rfl⟩
          | ood z v h => exact ⟨h, rfl⟩
        · exact ih2 d hd
  have hring : ringSO ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
      ⟨Whir.StackOpen.ringOffset μ W.layout, [⟨point, slices.toArray⟩]⟩ := by
    simp only [ringSO, Whir.StackOpen.ringOffset, (hoff qkeccak).1, List.map_cons, List.map_nil,
      Option.getD_some]
  rw [hopen, openBatchA, hcfg]
  dsimp only
  rw [hpoints.1, hring, Whir.StackOpen.stackedOpening_eq config μ ρ threads nLanes chunkOf hcfg h6 q n
    hsize hn W.layout point slices slices.toArray hpt (hoff qkeccak).2 descs hpoints.2
    (fun B hB ↦ hproj point descs B hB)]
  refine congrArg _ (funext fun r ↦ ?_)
  exact openingFast_cut hcut ρ _

end

end ProverAsm.Model.OrchA
