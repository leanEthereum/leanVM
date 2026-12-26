/-
  LeanVM.Protocol.Verifier.ClaimCount

  The exact number of claims passed to the deployed stacked opening.
-/

module

public import LeanVM.Protocol.Verifier.Claims
import LeanVM.Protocol.Compile.Prog

/-! # The number of stacked claims

The claim-list form filters the virtual Keccak lanes, appends the committed Keccak word,
and includes the ring-switch and out-of-domain claims. Each successful opening receives
137 claims, regardless of the proof inputs or the admitted stack shape.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier.Claims


-- This uses the same bind induction as the pinned verifier's own AllRet proofs.
local macro "count_chain" : tactic =>
  `(tactic| repeat (first
    | refine AllRet.bind (fun _ _ ↦ ?_) _ (allRet_true _)
    | split))

private theorem allRetAnd {α : Type} {p : VerifierProgram α} {P Q : α → Prop}
    (hp : AllRet p P) (hq : AllRet p Q) : AllRet p (fun a => P a ∧ Q a) := by
  induction hp with
  | ret h => cases hq with | ret g => exact .ret ⟨h, g⟩
  | fail => exact .fail
  | read _ hi => cases hq with | read g => exact .read fun a => hi a (g a)
  | sample _ hi => cases hq with | sample g => exact .sample fun a => hi a (g a)
  | grind _ hi => cases hq with | grind g => exact .grind (hi g)
  | commit _ hi => cases hq with | commit g => exact .commit (hi g)
  | query _ hi => cases hq with | query g => exact .query fun a => hi a (g a)

private theorem busCount (layout : Layout) :
    AllRet (verifyBusBalance layout) (fun bus => bus.claims.length = 4) := by
  unfold verifyBusBalance
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  -- The only variable-length list relevant to the return is the two memory claims.
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  refine AllRet.bind (fun memory hmem => ?_) _ (allRet_readN 2)
  count_chain
  refine .ret ?_
  simp [hmem]

private theorem publicCount (layout : Layout) (publicInput : Digest256) :
    AllRet (publicInputPhase layout publicInput) (fun cs => cs.length = 2) := by
  unfold publicInputPhase
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  exact .ret rfl

private theorem keccakCount (height : Nat) (point outputs : List E) :
    AllRet (verifyKeccak height point outputs) (fun r => r.1.length = 1) := by
  unfold verifyKeccak
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  count_chain
  exact .ret rfl

private theorem keccakPhaseCount (layout : Layout) (rows : List (List E × List E)) :
    AllRet (keccakPhase layout rows) (fun r => r.1.length = 1) := by
  unfold keccakPhase
  generalize rows.getD opKeccak ([], []) = row
  cases row
  exact keccakCount _ _ _

private theorem tableCount {rows : List (List E × List E)} (h : RowsOk rows) :
    (tableColumnClaims rows).length = 153 := by
  obtain ⟨hl, hw⟩ := rowsOk_iff h
  have hw0 := hw 0 (by decide)
  have hw1 := hw 1 (by decide)
  have hw2 := hw 2 (by decide)
  have hw3 := hw 3 (by decide)
  have hw4 := hw 4 (by decide)
  have hw5 := hw 5 (by decide)
  rw [tableClaims_range hl, show tables.length = 6 from rfl]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, rowClaims,
    List.length_map, List.length_zipIdx, hw0, hw1, hw2, hw3, hw4, hw5]
  rfl

private theorem placedFrontCount {rows : List (List E × List E)} {bus pub : List ColumnClaim}
    (hr : RowsOk rows) (hbus : bus.length = 4) (hpub : pub.length = 2)
    (hb : ∀ c ∈ bus, c.column ∈ framework)
    (hp : ∀ c ∈ pub, c.column ∈ [memory0, memory1]) :
    ((bus ++ tableColumnClaims rows ++ pub).filter
      (fun c => decide (c.column ∉ keccakOutputColumns))).length = 134 := by
  have hcut : ((bus ++ tableColumnClaims rows ++ pub).filter
      (fun c => decide (c.column ∈ keccakOutputColumns))).length = 25 := by
    rw [lanes_eq hb hp hr]
    rfl
  have htot := (List.length_eq_length_filter_add
    (l := bus ++ tableColumnClaims rows ++ pub)
    (fun c => decide (c.column ∈ keccakOutputColumns))).symm
  simp only [List.length_append, tableCount hr, hbus, hpub, hcut] at htot
  simpa only [decide_not] using show
    ((bus ++ tableColumnClaims rows ++ pub).filter
      (fun c => !decide (c.column ∈ keccakOutputColumns))).length = 134 by omega

private theorem afterKeccakCount {layout : Layout} {rows : List (List E × List E)}
    {bus pub : List ColumnClaim}
    (hr : RowsOk rows) (hbus : bus.length = 4) (hpub : pub.length = 2)
    (hb : ∀ c ∈ bus, c.column ∈ framework)
    (hp : ∀ c ∈ pub, c.column ∈ [memory0, memory1]) :
    AllRet (keccakPhaseClaims layout (bus ++ tableColumnClaims rows ++ pub))
      (fun r => r.1.length = 135) := by
  rw [keccakPhaseClaims_eq hb hp hr]
  refine AllRet.bind (fun r h => .ret ?_) _ (keccakPhaseCount layout rows)
  rw [List.length_append, placedFrontCount hr hbus hpub hb hp, h]

-- The count is paired with the same layout and stack rate used by the verifier.
private def openingInputs (bytecode : List K) (publicInput : Digest256) :
    VerifierProgram (Layout × Nat × List StackClaim × BusResult) := do
  let (layout, rate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog rate layout.stackLanes
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← publicInputPhase layout publicInput
  let (claims, point, slices) ← keccakPhaseClaims layout (claims ++ publicClaims)
  let (target, weight) ← ringSwitch point slices
  return (layout, rate, ringSwitchClaim layout target weight ::
    claims.map (·.stackClaim layout) ++ [ood], bus)

private theorem openingInputs_length (bytecode : List K) (publicInput : Digest256) :
    AllRet (openingInputs bytecode publicInput) (fun x => x.2.2.1.length = 137) := by
  unfold openingInputs
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine AllRet.bind (fun x hl => ?_) _ (allRet_readSizes bytecode)
  obtain ⟨layout, rate⟩ := x
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  refine AllRet.bind (fun ood _ => ?_) _ (allRet_true _)
  refine AllRet.bind (Q := fun bus => BusOk bus ∧ bus.claims.length = 4) (fun bus hb => ?_) _
    (allRetAnd (allRet_verifyBusBalance layout) (busCount layout))
  rw [tablePhaseClaims_eq, VerifierProgram.bind_assoc]
  refine AllRet.bind (fun rows hr => ?_) _ (allRet_tablePhase hl hb.1)
  rw [VerifierProgram.ret_bind]
  refine AllRet.bind (Q := fun cs => (∀ c ∈ cs, c.column ∈ [memory0, memory1]) ∧ cs.length = 2)
    (fun pub hp => ?_) _ (allRetAnd (allRet_publicInputPhase layout publicInput) (publicCount layout publicInput))
  refine AllRet.bind (fun r hn => ?_) _ (afterKeccakCount hr hb.2 hp.2 hb.1.2 hp.1)
  obtain ⟨cs, point, slices⟩ := r
  refine AllRet.bind (fun rs _ => ?_) _ (allRet_true _)
  obtain ⟨target, weight⟩ := rs
  refine .ret ?_
  simp [hn]

private theorem verifyExecution_openingInputs (ev : List K → List E → E → VerifierProgram Unit)
    (bytecode : List K) (publicInput : Digest256) :
    verifyExecution ev bytecode publicInput = (openingInputs bytecode publicInput).bind
      (fun (layout, rate, claims, bus) => do
        verifyStackedOpening layout.stackLog rate claims
        ev layout.bytecode bus.bytecodePoint bus.bytecodeValue) := by
  rw [verifyExecution_claims]
  unfold verifyExecutionClaims openingInputs
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

private theorem readSizes_admissible (bytecode : List K) :
    AllRet (readAnnouncedSizes bytecode) (fun x => Whir.Admissible x.1.stackLog x.2) := by
  rw [readAnnouncedSizes_eq]
  refine AllRet.bind (fun _ _ => ?_) _ (allRet_true _)
  exact AllRet.mono (fun _ h => let spec := sizesOf_spec h
    ⟨spec.stack_ge, spec.stack_le, spec.rate_ge, spec.rate_le⟩) (allRet_liftOption _)

private theorem openingInputs_admissible (bytecode : List K) (publicInput : Digest256) :
    AllRet (openingInputs bytecode publicInput)
      (fun x => Whir.Admissible x.1.stackLog x.2.1) := by
  unfold openingInputs
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine AllRet.bind (fun x h => ?_) _ (readSizes_admissible bytecode)
  obtain ⟨layout, rate⟩ := x
  count_chain
  exact .ret h

private theorem openingInputs_exactShape (bytecode : List K) (publicInput : Digest256) :
    AllRet (openingInputs bytecode publicInput)
      (fun x => x.2.2.1.length = 137 ∧ Whir.Admissible x.1.stackLog x.2.1) :=
  allRetAnd (openingInputs_length bytecode publicInput)
    (openingInputs_admissible bytecode publicInput)


public section

/-- The actual verifier passes exactly 137 claims to its stacked opening on every run
that reaches that opening. The stack height and inverse rate satisfy the deployed WHIR shape bounds. -/
theorem verifyExecution_claimCount
    (ev : List K → List E → E → VerifierProgram Unit)
    (bytecode : List K) (publicInput : Digest256) :
    ∃ front : VerifierProgram (Layout × Nat × List StackClaim × BusResult),
      verifyExecution ev bytecode publicInput = front.bind
        (fun (layout, rate, claims, bus) => do
          verifyStackedOpening layout.stackLog rate claims
          ev layout.bytecode bus.bytecodePoint bus.bytecodeValue) ∧
      AllRet front (fun x => x.2.2.1.length = 137 ∧ Whir.Admissible x.1.stackLog x.2.1) :=
  ⟨openingInputs bytecode publicInput, verifyExecution_openingInputs ev bytecode publicInput,
    openingInputs_exactShape bytecode publicInput⟩

end
end LeanVM.Protocol.Verifier
