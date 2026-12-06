/-
  LeanVM.Guest.B1.VerifySub.Split

  The deferring verifier's program (`deferringVerifierProgram`) regrouped along `verify_sub`'s
  callees.
-/

module

public import LeanVM.Protocol.Verifier.WhirTarget
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Guest.B1.VerifySub.Interface
public import LeanVM.Guest.B1.Whir.Interface
public import LeanVM.Guest.B1.Gkr.InterfaceP
public import LeanVM.Guest.B1.Tables.InterfaceP
import LeanVM.Guest.B1.Common.Run

/-!
# The deferring verifier, regrouped

`deferredFlat c bytecode pi` is `deferringVerifierProgram c bytecode pi` (`deferred_eq`) with its
phases grouped as `verify_sub` runs them: the announced sizes (`readAnnouncedSizes`), the stack's
commitment and its out-of-domain sample (`readOod`: a grind, the point, the value), the bus's
depth check, grind, slot weights and `β`, the bus's GKR (`gkrPhase`, `verify_bus_gkr`), the bus's
rest, the table sumcheck and the public input (`tablesSeg`, `verify_tables`), the output lanes'
check and the Keccak reduction (`keccakPhaseClaims`, `verify_keccak`), the ring switch (a grind
and its sixteen challenges), the stacked opening (the batching challenge, `whirOpen`, i.e.
`open_stacked`, and the terminal's check, `check_opening_terminal`), then the bus's bytecode claim.

The regrouped bus checks nothing (`noCheck`); `runId_tablesSeg_claimed` relates it to
`verify_tables`'s, which checks the claim.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The push side's bus depth of a layout. -/
abbrev busDepth (layout : Layout) : ℕ :=
  (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth

/-- The bytecode evaluation that checks nothing. -/
def noCheck : List K → List E → E → VerifierProgram Unit := fun _ _ _ ↦ VerifierProgram.ret ()

/-- `verifyBusBalance` as the depth's check, the grind, the weights and `β`, `gkrPhase` and
`busRest` without a check. -/
theorem verifyBusBalance_split (layout : Layout) :
    verifyBusBalance layout =
      (VerifierProgram.require (busDepth layout < 64)).bind fun _ ↦
      (VerifierProgram.grindProofOfWork (busGrindingBits (busDepth layout))).bind fun _ ↦
      (VerifierProgram.sampleChallenges (2 ^ busBits)).bind fun weights ↦
      VerifierProgram.sampleChallenge.bind fun beta ↦
      (Tables.gkrPhase (busDepth layout)).bind fun r ↦
        Tables.busRest noCheck layout weights beta r.2.1 r.2.2 := by
  simp only [verifyBusBalance, Tables.gkrPhase, Tables.busRest, noCheck, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- The output lanes' claims. -/
def lanesOf (claims : List ColumnClaim) : List ColumnClaim :=
  claims.filter fun c ↦ c.column ∈ keccakOutputColumns

/-- The claims the stacked opening batches: the ring switch's, the column claims with a
placement (the output lanes' replaced by the Keccak reduction's), the out-of-domain one. -/
def stackClaims (layout : Layout) (claims : List ColumnClaim) (target : E)
    (weight : List E → E) (ood : StackClaim) : List StackClaim :=
  ringSwitchClaim layout target weight :: claims.map (·.stackClaim layout) ++ [ood]

/-- The bus's grind, its slot weights and `β`. -/
def busChallenges (depth : ℕ) : VerifierProgram (List E × E) :=
  (VerifierProgram.grindProofOfWork (busGrindingBits depth)).bind fun _ ↦
  (VerifierProgram.sampleChallenges (2 ^ busBits)).bind fun weights ↦
  VerifierProgram.sampleChallenge.bind fun beta ↦ VerifierProgram.ret (weights, beta)

/-- **The deferring verifier's program, regrouped.** -/
def deferredFlat (c : BytecodeClaim) (bytecode : List K) (pi : Digest256) : VerifierProgram Bool :=
  (readAnnouncedSizes bytecode).bind fun ls ↦
  (commitStack ls.1.stackLog ls.2 ls.1.stackLanes).bind fun _ ↦
  (readOod ls.1.stackLog).bind fun ood ↦
  (VerifierProgram.require (busDepth ls.1 < 64)).bind fun _ ↦
  (busChallenges (busDepth ls.1)).bind fun wb ↦
  (Tables.gkrPhase (busDepth ls.1)).bind fun r ↦
  (Tables.tablesSeg noCheck ls.1 pi wb.1 wb.2 r.2.1 r.2.2).bind fun bc ↦
  (keccakPhaseClaims ls.1 bc.2).bind fun kc ↦
  (ringSwitch kc.2.1 kc.2.2).bind fun rs ↦
  (verifyStackedOpening ls.1.stackLog ls.2 (stackClaims ls.1 kc.1 rs.1 rs.2 ood)).bind fun _ ↦
  (claimedBytecodeValue c ls.1.bytecode bc.1.bytecodePoint bc.1.bytecodeValue).bind fun _ ↦
  VerifierProgram.ret true

theorem deferred_eq (c : BytecodeClaim) (bytecode : List K) (pi : Digest256) :
    deferringVerifierProgram c bytecode pi = deferredFlat c bytecode pi := by
  rw [deferredProgram_eq]
  simp only [verifyExecutionClaims, deferredFlat, verifyBusBalance_split, busChallenges,
    Tables.tablesSeg, stackClaims, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-! ## The bus's check -/

/-- `tablesSeg ev`: the check-free `busRest`, `ev` at the claim it returns, then the rest. -/
theorem tablesSeg_check (ev : List K → List E → E → VerifierProgram Unit) (L : Layout)
    (pi : Digest256) (weights : List E) (beta : E) (point tv : List E) :
    Tables.tablesSeg ev L pi weights beta point tv =
      (Tables.busRest noCheck L weights beta point tv).bind fun bus ↦
        (ev L.bytecode bus.bytecodePoint bus.bytecodeValue).bind fun _ ↦
        (tablePhaseClaims L bus).bind fun claims ↦ (publicInputPhase L pi).bind fun pc ↦
          VerifierProgram.ret (bus, claims ++ pc) := by
  simp only [Tables.tablesSeg, Tables.busRest, noCheck, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **A run of `tablesSeg` with the claimed check** is the check-free run, its bus at the claim. -/
theorem runId_tablesSeg_claimed {c : BytecodeClaim} {L : Layout} {pi : Digest256}
    {weights : List E} {beta : E} {point tv : List E} {st : TypedState}
    {r : (BusResult × List ColumnClaim) × TypedState} :
    runId (Tables.tablesSeg (claimedBytecodeValue c) L pi weights beta point tv) st = some r ↔
      runId (Tables.tablesSeg noCheck L pi weights beta point tv) st = some r ∧
        r.1.1.bytecodePoint = c.bytecodePoint ∧ r.1.1.bytecodeValue = c.bytecodeValue := by
  -- the rest returns the bus it is given
  have htail : ∀ (bus : BusResult) st1 r, runId ((tablePhaseClaims L bus).bind fun claims ↦
      (publicInputPhase L pi).bind fun pc ↦ VerifierProgram.ret (bus, claims ++ pc)) st1 =
        some r → r.1.1 = bus := fun bus st1 r h ↦ by
    rw [run_bind] at h
    obtain ⟨⟨cl, _⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [run_bind] at h
    obtain ⟨⟨pc, st3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    have e : runId (VerifierProgram.ret (bus, cl ++ pc)) st3 = some ((bus, cl ++ pc), st3) := rfl
    rw [e] at h
    rw [← Option.some.inj h]
  rw [tablesSeg_check, tablesSeg_check, run_bind, run_bind]
  cases runId (Tables.busRest noCheck L weights beta point tv) st with
  | none => simp
  | some p =>
    obtain ⟨bus, st1⟩ := p
    simp only [Option.bind_some, claimedBytecodeValue, noCheck, VerifierProgram.require,
      VerifierProgram.ret_bind]
    split
    · next hc =>
      simp only [VerifierProgram.ret_bind]
      exact ⟨fun h ↦ ⟨h, by rw [htail _ _ _ h]; exact hc⟩, fun h ↦ h.1⟩
    · next hc =>
      refine ⟨fun h ↦ absurd h (by simp [VerifierProgram.bind, runTyped]), fun h ↦ ?_⟩
      exact absurd (by rw [← htail _ _ _ h.1]; exact h.2) hc

/-- A carried run of `tablesSeg` with the claimed check is a check-free one. -/
theorem RunsTo.tablesSeg_noCheck {c : BytecodeClaim} {L : Layout} {pi : Digest256}
    {weights : List E} {beta : E} {point tv : List E} {s s' : Fs} {xs : List E}
    {bc : BusResult × List ColumnClaim}
    (h : RunsTo (Tables.tablesSeg (claimedBytecodeValue c) L pi weights beta point tv) s xs bc s') :
    RunsTo (Tables.tablesSeg noCheck L pi weights beta point tv) s xs bc s' := by
  intro sp hs rest os roots
  obtain ⟨sp', hs', e⟩ := h sp hs rest os roots
  exact ⟨sp', hs', (runId_tablesSeg_claimed.1 e).1⟩

/-- A carried run of `tablesSeg` with the claimed check, from a sponge, returns the claim. -/
theorem RunsTo.tablesSeg_claim {c : BytecodeClaim} {L : Layout} {pi : Digest256}
    {weights : List E} {beta : E} {point tv : List E} {s s' : Fs} {xs : List E}
    {bc : BusResult × List ColumnClaim}
    (h : RunsTo (Tables.tablesSeg (claimedBytecodeValue c) L pi weights beta point tv) s xs bc s')
    {sp : Sponge} (hs : s.Carries sp) :
    bc.1.bytecodePoint = c.bytecodePoint ∧ bc.1.bytecodeValue = c.bytecodeValue := by
  obtain ⟨_, -, e⟩ := h sp hs [] [] []
  exact (runId_tablesSeg_claimed.1 e).2

/-- A check-free carried run of `tablesSeg` returning the claim runs with the claimed check. -/
theorem RunsTo.tablesSeg_claimed {c : BytecodeClaim} {L : Layout} {pi : Digest256}
    {weights : List E} {beta : E} {point tv : List E} {s s' : Fs} {xs : List E}
    {bc : BusResult × List ColumnClaim}
    (h : RunsTo (Tables.tablesSeg noCheck L pi weights beta point tv) s xs bc s')
    (hc : bc.1.bytecodePoint = c.bytecodePoint ∧ bc.1.bytecodeValue = c.bytecodeValue) :
    RunsTo (Tables.tablesSeg (claimedBytecodeValue c) L pi weights beta point tv) s xs bc s' := by
  intro sp hs rest os roots
  obtain ⟨sp', hs', e⟩ := h sp hs rest os roots
  exact ⟨sp', hs', runId_tablesSeg_claimed.2 ⟨e, hc⟩⟩

end
end LeanVM.Guest.B1.VerifySub
