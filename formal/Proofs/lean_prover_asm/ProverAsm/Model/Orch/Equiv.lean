module

public import ProverAsm.Model.Orch.Glue
import Mathlib.Tactic.IntervalCases

/-!
# The orchestration's transcript is the honest script

`proveScript_eq_honestScript`: given its stages' contracts (`Contracts`), `prove_execution`'s
transcript (`proveScript`) from a witness `w` is `honestScript` of the specification's witness `W`.

The contracts say what each callee computes, against the honest script's phase it stands for:

* the witness build: the memory's log-size, the rows and the placements of `W.layout` but the `q_keccak` slots' (`PlacementsAgree`), the stack's
  `2^stackLog` words;
* `pcs::commit`'s callees: the committed matrix is `stackWordFast` of `W.stack`, and the
  out-of-domain sample `oodFast`;
* `leaf::prove_balance`: the bus phase beside the verifier (`busPhase`), its result a function
  `busOf` of the verifier's, which has the same claims; the claims are on framework columns, at
  points of their variables;
* `table_sumcheck::prove` after `ξ`: the table phase's rest (`tableRest`), its claims the
  verifier's evaluations (`claimsOf`), one per table at the table's log-height and width
  (`TableShape`);
* the Keccak reduction after the word challenges: the Keccak phase's rest (`keccakRest`);
* the stacked opening: ring switching then the WHIR opening (`ringFast`, `openingFast`), at claim
  descriptions related to the prover's stack claims (`StackRel`).

A stage's script returns the Rust's value, the honest script the verifier's (`Script.alongside`),
so a contract is an equation between the stage and the phase's value mapped to the Rust's type,
and a later stage's contract is stated for the values the earlier phases can return
(`Script.Returns`).

Beside the contracts, the theorem takes the facts of the specification's layout that `slot_claims`
and `bind_pi_claim` read (`LayoutFacts`), which `ProverAsm.Model.Orch.LayoutFacts` proves of every
witness's layout.
-/

namespace ProverAsm.Model.Orch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

variable {T : Types}

/-- **The bus phase of the honest script**: the verifier's bus phase beside the prover's. -/
def busPhase (W : LeanVM.Prover.Witness) : Script BusResult :=
  Script.alongside (verifyBusBalance W.layout) (busFast W.layout W.cols)

/-- **What the orchestration needs of the specification's layout**: the memory's columns at one
variable or more, all three alike; a committed column of table `t` at the table's log-height; and a
column on a slot of `q_keccak` placed at its slot of `q_keccak`'s block. -/
structure LayoutFacts (layout : LeanVM.Protocol.Verifier.Layout) : Prop where
  mem : 1 ≤ (layout.placement memory0).variableCount
  mem1 : (layout.placement memory1).variableCount = (layout.placement memory0).variableCount
  mem2 : (layout.placement memory2).variableCount = (layout.placement memory0).variableCount
  table : ∀ t < 6, ∀ i < tableWidths.getD t 0,
    globalColumnBases.getD t 0 + i ∉ keccakVirtualColumns →
      (layout.placement (globalColumnBases.getD t 0 + i)).variableCount =
        layout.tableLogHeights.getD t 0
  slot : ∀ column s, keccakSlot column = some s →
    (layout.placement column).index =
      (layout.placement qkeccak).index + s * 2 ^ layout.tableLogHeights.getD opKeccak 0

variable (C : Callees T)

/-- **The stages' contracts** for `prove_execution` on the program `program` (of bytecode
log-size `logBytecode`) with the witness `w`, against the specification's witness `W`, at the rate
`ρ` and the public input `publicInput`; `busOf` gives `leaf::BusProof` of the verifier's bus
result. -/
structure Contracts (logBytecode : Nat) (program : T.Program) (w : Witness T)
    (W : LeanVM.Prover.Witness) (ρ : Nat) (busOf : BusResult → BusProof) : Prop where
  logMem : w.logMem = W.layout.logMemory
  rows : w.layout.rows = W.rows
  placements : PlacementsAgree w.layout W.layout
  mu : w.layout.shape.mu = W.layout.stackLog
  whirCommit : C.whirCommit w.q W.layout.stackLog ρ = stackWordFast W.layout.stackLog ρ W.stack
  oodSample : C.oodSample w.q W.layout.stackLog =
    (oodFast W.layout.stackLog W.stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩
  bus : C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring logBytecode w.layout).1 tableSpans = (busPhase W).map busOf
  busClaims : ∀ b, (busOf b).claims = b.claims.map ColumnClaim.ofSpec
  busShape : ∀ b, (busPhase W).Returns b → ∀ c ∈ b.claims,
    c.column < globalColumnCount ∧ c.point.length = (W.layout.placement c.column).variableCount
  table : ∀ b, (busPhase W).Returns b → ∀ xi,
    C.tableSumcheck (tableInputs w.layout.taus (busOf b) (C.columns w) tableSpans xi)
        (busOf b).point = (tableRest W.layout W.cols b xi).map claimsOf
  tableShape : ∀ b, (busPhase W).Returns b → ∀ xi ev, (tableRest W.layout W.cols b xi).Returns ev →
    TableShape W.layout ev
  keccak : ∀ b, (busPhase W).Returns b → ∀ xi ev, (tableRest W.layout W.cols b xi).Returns ev →
    ∀ zs, w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev)) =
      (keccakRest W.layout W.cols ev zs).map openingOf
  openBatch : ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
    ∀ point slices, C.openBatch W.layout.stackLog ρ w.q points
        ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
      (ringFast point slices).bind fun r ↦
        openingFast W.layout.stackLog ρ W.stack (r.claim W.layout :: descs)

/-! ## The claims' facts -/

theorem returns_sampleN {n : Nat} {zs : List E} (h : (Script.sampleN n).Returns zs) :
    zs.length = n := by
  induction n generalizing zs with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨x, -, hx⟩ := Script.returns_bind h
    obtain ⟨xs, hxs, hr⟩ := Script.returns_bind hx
    cases hr
    exact congrArg (· + 1) (ih hxs)

theorem returns_oodFast {μ : Nat} {stack : Array K} {ood : List E × E}
    (h : (oodFast μ stack).Returns ood) : ood.1.length = μ := by
  obtain ⟨z, hz, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  cases h
  exact returns_sampleN hz

private theorem not_virtual_of_lt {column : Nat} (h : column < globalColumnBases.getD opKeccak 0) :
    column ∉ keccakVirtualColumns := by
  rw [← isVirtualColumn_iff]
  simp only [isVirtualColumn, keccakColumn, keccakSlot_of_lt h,
    show ¬ globalColumnBases.getD opKeccak 0 ≤ column by omega, false_and, ↓reduceIte]
  decide

private theorem keccakBase : globalColumnBases.getD opKeccak 0 = 73 := by
  rw [globalColumnBases_eq]; rfl

/-- A table's column other than `KECCAK`'s is below `KECCAK`'s base. -/
private theorem lt_keccakBase {t i : Nat} (ht : t < 6) (hi : i < tableWidths.getD t 0)
    (h5 : t ≠ opKeccak) : globalColumnBases.getD t 0 + i < globalColumnBases.getD opKeccak 0 := by
  rw [keccakBase, globalColumnBases_eq]
  rw [tableWidths_eq] at hi
  have : opKeccak = 5 := rfl
  interval_cases t <;> simp_all <;> omega

/-- The table sumcheck's claims are where `slot_claims` needs them. -/
private theorem claimOk_table (layout : LeanVM.Protocol.Verifier.Layout) (hL : LayoutFacts layout)
    (ev : List (List E × List E)) (hev : TableShape layout ev) :
    ∀ x ∈ tableColumnClaimsOf (claimsOf ev), ClaimOk layout x.col x.point := by
  intro x hx
  simp only [tableColumnClaimsOf, tables_length, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.not_eq_true'] at hx
  obtain ⟨t, ht, c, ⟨hc, hv⟩, rfl⟩ := hx
  have hnv : globalColumnBases.getD t 0 + c ∉ keccakVirtualColumns := by
    rw [← isVirtualColumn_iff, hv]; decide
  have hlen := (hev.2 t ht).1
  simp only [claimsOf_getD]
  refine ⟨by rw [hlen, hL.table t ht c hc hnv], fun s hs ↦ ?_⟩
  have h5 : t = opKeccak := by
    by_contra h5
    rw [keccakSlot_of_lt (lt_keccakBase ht hc h5)] at hs
    cases hs
  rw [hL.slot _ s hs, hlen, h5]

/-- The public input's claims are where `slot_claims` needs them. -/
private theorem claimOk_public (layout : LeanVM.Protocol.Verifier.Layout) (hL : LayoutFacts layout)
    (publicInput : Digest256) (r : E) :
    ∀ c ∈ publicClaimsAt layout publicInput r,
      c.column < globalColumnCount ∧ ClaimOk layout c.column c.point := by
  have hlen : (r :: List.replicate ((layout.placement memory0).variableCount - 1) 0).length =
      (layout.placement memory0).variableCount := by
    simp only [List.length_cons, List.length_replicate]; have := hL.mem; omega
  have hok : ∀ column, column < 3 →
      (layout.placement column).variableCount = (layout.placement memory0).variableCount →
      column < globalColumnCount ∧ ClaimOk layout column
        (r :: List.replicate ((layout.placement memory0).variableCount - 1) 0) := by
    intro column h3 hvc
    refine ⟨by unfold globalColumnCount; omega, by rw [hlen, hvc], fun s hs ↦ ?_⟩
    rw [keccakSlot_of_lt (by rw [keccakBase]; omega)] at hs
    cases hs
  intro c hc
  simp only [publicClaimsAt, List.map_cons, List.map_nil, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact hok memory0 (by decide) rfl
  · exact hok memory1 (by decide) hL.mem1
  · exact hok memory2 (by decide) hL.mem2

private theorem forall₂_slotClaims (l : Layout T) (layout : LeanVM.Protocol.Verifier.Layout)
    (μ : Nat) (hl : PlacementsAgree l layout) (cs : List LeanVM.Protocol.Verifier.ColumnClaim)
    (hcs : ∀ c ∈ cs, ClaimOk layout c.column c.point) {tl : List StackClaim} {tl' : List ClaimDesc}
    (htl : List.Forall₂ (StackRel layout μ) tl tl') :
    List.Forall₂ (StackRel layout μ) (slotClaims l (cs.map ColumnClaim.ofSpec) ++ tl)
      (cs.map (ClaimDesc.column layout) ++ tl') := by
  induction cs with
  | nil => exact htl
  | cons c cs ih =>
    exact .cons (stackRel_slotClaim l layout μ hl c (hcs c (.head _)))
      (ih fun c hc ↦ hcs c (.tail _ hc))

/-- **The stacked opening**: once the Keccak reduction has opened at `k`, `pcs::open` at the
orchestration's claims (`finish_claims`) is ring switching then the WHIR opening at the honest
script's claim descriptions. -/
theorem tail_eq {w : Witness T}
    {W : LeanVM.Prover.Witness} {ρ : Nat} {publicInput : Digest256} {busOf : BusResult → BusProof}
    (hpl : PlacementsAgree w.layout W.layout) (hL : LayoutFacts W.layout)
    (hbc : ∀ b, (busOf b).claims = b.claims.map ColumnClaim.ofSpec)
    (hopen : ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
      ∀ point slices, C.openBatch W.layout.stackLog ρ w.q points
          ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
        (ringFast point slices).bind fun r ↦
          openingFast W.layout.stackLog ρ W.stack (r.claim W.layout :: descs))
    (ood : List E × E) (hood : ood.1.length = W.layout.stackLog) (b : BusResult)
    (hbus : ∀ c ∈ b.claims,
      c.column < globalColumnCount ∧ c.point.length = (W.layout.placement c.column).variableCount)
    (ev : List (List E × List E)) (hshape : TableShape W.layout ev) (r : E)
    (k : List E × List E) :
    pcsOpen C ⟨W.layout.stackLog, ρ, ⟨0, ood.1, ood.2⟩⟩ w.q
        (finishClaims w.layout (busOf b).claims (claimsOf ev) r (digestHalves publicInput))
        ((openingOf k).intoPcsClaims (w.layout.window qkeccak).1) =
      (ringFast k.1 k.2).bind fun r' ↦ openingFast W.layout.stackLog ρ W.stack
        (r'.claim W.layout :: ((b.claims ++ tableColumnClaims ev ++
          publicClaimsAt W.layout publicInput r).filter
            (fun c ↦ decide (c.column ∉ keccakVirtualColumns))).map (ClaimDesc.column W.layout) ++
          [.ood ood.1 ood.2]) := by
  have hpub := claimOk_public W.layout hL publicInput r
  have hbus' : ∀ c ∈ b.claims, decide (c.column ∉ keccakVirtualColumns) = true := by
    intro c hc
    have hlt := (hbus c hc).1
    unfold globalColumnCount at hlt
    simpa using not_virtual_of_lt (column := c.column) (by rw [keccakBase]; omega)
  have hpub' : ∀ c ∈ publicClaimsAt W.layout publicInput r,
      decide (c.column ∉ keccakVirtualColumns) = true := by
    intro c hc
    have hlt := (hpub c hc).1
    unfold globalColumnCount at hlt
    simpa using not_virtual_of_lt (column := c.column) (by rw [keccakBase]; omega)
  have hfilter : (b.claims ++ tableColumnClaims ev ++ publicClaimsAt W.layout publicInput r).filter
      (fun c ↦ decide (c.column ∉ keccakVirtualColumns)) =
      b.claims ++ (tableColumnClaims ev).filter (fun c ↦ decide (c.column ∉ keccakVirtualColumns)) ++
        publicClaimsAt W.layout publicInput r := by
    rw [List.filter_append, List.filter_append, List.filter_eq_self.2 hbus',
      List.filter_eq_self.2 hpub']
  unfold pcsOpen Opening.intoPcsClaims openingOf finishClaims
  rw [hbc, tableColumnClaimsOf_eq W.layout ev hshape,
    bindPiClaim_eq w.layout W.layout hpl hL.mem, ← List.map_append,
    ← List.map_append, window_eq w.layout W.layout hpl (keccakSlot_framework (by decide) : keccakSlot qkeccak = none), hfilter]
  dsimp only
  simp only [List.cons_append]
  refine hopen _ _ ?_ k.1 k.2
  refine forall₂_slotClaims w.layout W.layout _ hpl _ ?_
    (.cons (.ood ood.1 ood.2 hood) .nil)
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨hlt, hlen⟩ := hbus c hc
    exact ⟨hlen, fun s hs ↦ by
      rw [keccakSlot_of_lt (by rw [keccakBase]; unfold globalColumnCount at hlt; omega)] at hs
      cases hs⟩
  · have hmem : ColumnClaim.ofSpec c ∈ tableColumnClaimsOf (claimsOf ev) := by
      rw [tableColumnClaimsOf_eq W.layout ev hshape]; exact List.mem_map_of_mem hc
    exact claimOk_table W.layout hL ev hshape _ hmem
  · exact (hpub c hc).2

/-! ## The composition -/

/-- **`prove_execution`'s transcript is the honest script**: from the witness `w`, with every
stage computing its phase of the honest script (`Contracts`), the orchestration's moves are
`honestScript` of the specification's witness `W` at the rate `ρ` and the public input
`publicInput`, whose two halves are the Rust's `public_input`. -/
theorem proveScript_eq_honestScript {logBytecode : Nat} {program : T.Program} {w : Witness T}
    {W : LeanVM.Prover.Witness} {ρ : Nat} {publicInput : Digest256} {busOf : BusResult → BusProof}
    (h : Contracts C logBytecode program w W ρ busOf) (hL : LayoutFacts W.layout) :
    proveScript C logBytecode program w (digestHalves publicInput) ρ =
      honestScript W ρ publicInput := by
  have hann : announcePublic w.logMem w.layout.rows ρ = Script.sendList (W.announce ρ) := by
    rw [announcePublic_eq, h.logMem, h.rows]; rfl
  unfold proveScript honestScript
  dsimp only
  rw [hann]
  refine congrArg (Script.bind _) (funext fun _ ↦ ?_)
  -- the commitment and its out-of-domain sample
  unfold commit
  dsimp only
  rw [h.mu, h.whirCommit, h.oodSample, Script.bind_assoc]
  refine congrArg (Script.bind _) (funext fun _ ↦ ?_)
  rw [Script.map_bind, Script.map_bind]
  refine Script.bind_congr fun ood hood ↦ ?_
  -- the bus
  rw [show (busWiring logBytecode w.layout).2 = tableSpans from rfl, h.bus, Script.map_bind]
  refine Script.bind_congr fun b hb ↦ ?_
  -- `ξ` and the table sumcheck
  rw [show Script.alongside (tablePhase W.layout b) (tableFast W.cols W.layout.tableLogHeights b) =
    _ from alongside_tablePhase W.layout W.cols b, Script.bind_assoc]
  refine congrArg (Script.bind _) (funext fun xi ↦ ?_)
  rw [h.table b hb xi, Script.map_bind]
  refine Script.bind_congr fun ev hev ↦ ?_
  have hshape := h.tableShape b hb xi ev hev
  -- the public input's challenge
  rw [alongside_publicInputPhase, Script.bind_assoc]
  refine congrArg (Script.bind _) (funext fun r ↦ ?_)
  rw [Script.ret_bind]
  -- the `KECCAK` table's claims and the Keccak reduction
  unfold keccakOutputClaim
  rw [Script.map_bind, alongside_keccakPhase, Script.bind_assoc]
  refine congrArg (Script.bind _) (funext fun zs ↦ ?_)
  rw [h.keccak b hb xi ev hev zs, Script.map_bind]
  refine congrArg (Script.bind _) (funext fun k ↦ ?_)
  -- the stacked opening
  exact tail_eq C h.placements hL h.busClaims h.openBatch ood (returns_oodFast hood) b
    (h.busShape b hb) ev hshape r k

end

end ProverAsm.Model.Orch
