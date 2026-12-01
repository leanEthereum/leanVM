module

public import X86Bridge.PinChildReplaySpine
public import X86Bridge.PinChildSeed
public import X86.Model.Aggregation.NodeChildRead2

/-!
# The child's replay on a machine holding its values

On a machine holding a child's values (`Node.Holds`), the replay `NewCall0CModel.chRes` runs reads the proof's stream
(`zrel_holds`) and its phases' count (`oc_holds`), from the seed `formal/`'s `replayUnchecked` starts from (C1,
`s0_pin`), for the guest's bytecode length. So, given the bus's and the tail's agreements (C4 to C7):

- `rpl_holds`: the model's replay and `replayUnchecked` agree (`SmRel`);
- `rpl_ret` (toward `Pin.ChildRet`): on a child `childOf` accepts, the model's replay returns, its point read as the
  slot's cells is the child's fresh point;
- `rpl_acc` (toward `Pin.ChildAcc`): where `chRes` returns, `replayUnchecked` returns, so `childOf` accepts the child
  wherever its point has the table's variables and the proof fits the guest's caps (`childOf_of_replay`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry
open LeanVM.FvEntry.Replay LeanVM.Node
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NodeAggModel (ProofV)
open X86.Pilot.FvPModel (proofV ProofW)
open X86.Model.LeanVmCore.Prover (ivWords piWords)
open X86.Model.Aggregation.Node (Holds)

section
variable {hHost : X86.XHost} {m : MachineData} {i nT : ℕ} {iv : List UInt8} {kb : ℕ} {pi : List X86.Model.V}
  {q : ProofW}

/-- **The replay's stream is the proof's.** -/
theorem zrel_holds (h : Holds m i nT iv kb pi (proofV q)) :
    ZRel (X86.Pilot.NewCall0CModel.cIn m i).z (EndDecode.proofOf q).toProof.proof.stream := by
  have hl : (EndDecode.proofOf q).toProof.proof.stream.length = (proofV q).stream.length := by
    simp [Decode.ProofW.toProof, EndDecode.proofOf, proofV]
  refine ⟨h.zL.trans hl.symm, fun k hk => ?_, rfl⟩
  have hk' : k < (proofV q).stream.length := hl ▸ hk
  rw [h.c0 hk', h.c1 hk']
  simp only [Decode.ProofW.toProof, EndDecode.proofOf, List.getElem_map, proofV] at hk' ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  rfl

/-- **The phases' count the replay's `finish` reads is the proof's.** -/
theorem oc_holds (h : Holds m i nT iv kb pi (proofV q)) :
    (X86.word (X86.Pilot.NewCall0CModel.cIn m i).z.d ((X86.Pilot.NewCall0CModel.cIn m i).pr +
      BitVec.ofNat 64 40)).toNat = (EndDecode.proofOf q).toProof.proof.openings.length := by
  rw [show (X86.Pilot.NewCall0CModel.cIn m i).z.d = m.dmem from rfl, h.oc]
  simp [Decode.ProofW.toProof, EndDecode.proofOf, proofV]

/-- **The model's replay on a holding machine is `replayUnchecked`**, given the digests' words and C4 to C7. -/
theorem rpl_holds (h : Holds m i nT iv kb pi (proofV q)) {div dpu : Digest}
    (hiv : ∀ j < 4, div[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0))
    (hpu : ∀ j < 4, dpu[j]! = UInt64.ofBitVec ((piWords pi).getD j 0))
    (hbus : BusAgr (X86.Pilot.NewCall0CModel.cIn m i).z (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (htail : TailAgr inferInstance (X86.Pilot.NewCall0CModel.cIn m i) (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings) :
    Agr SmRel (X86.Pilot.NewCall0CModel.rpl (X86.Pilot.NewCall0CModel.cIn m i) (X86.Pilot.NewCall0CModel.s0 m i))
      (replayUnchecked nT div dpu (EndDecode.proofOf q).toProof.proof) := by
  have e := rpl_agr (zrel_holds h) (oc_holds h) (s0 := X86.Pilot.NewCall0CModel.s0 m i) rfl hbus htail
  rwa [s0_pin h hiv hpu, h.bl] at e

/-- **Toward `ChildRet`**: on a child `childOf` accepts, the model's replay returns, its point read as the slot's
cells the child's fresh point. -/
theorem rpl_ret (h : Holds m i nT iv kb pi (proofV q)) {bytecode : List K} {table : Array K} {seed : Digest}
    {cl : AggregateClaims} (hnT : nT = bytecode.length)
    (hiv : ∀ j < 4, seed[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0))
    (hpu : ∀ j < 4, (statementDigest seed (Wit.childStmt table (cl, (EndDecode.proofOf q).toProof)))[j]! =
      UInt64.ofBitVec ((piWords pi).getD j 0))
    (hbus : BusAgr (X86.Pilot.NewCall0CModel.cIn m i).z (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (htail : TailAgr inferInstance (X86.Pilot.NewCall0CModel.cIn m i) (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    {x : Child × Array E × Array E} (hx : childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x) :
    ∃ sm, X86.Pilot.NewCall0CModel.rpl (X86.Pilot.NewCall0CModel.cIn m i) (X86.Pilot.NewCall0CModel.s0 m i) =
      some sm ∧ (sm.pt.map fun e => e.2 ++ e.1).map X86Bridge.BatchAD.vE = x.1.freshClaim.bytecodePoint := by
  obtain ⟨_, su, hsu, hpt⟩ := childOf_replay hx
  have e := rpl_holds h hiv hpu hbus htail
  rw [hnT, hsu] at e
  revert e
  cases X86.Pilot.NewCall0CModel.rpl (X86.Pilot.NewCall0CModel.cIn m i) (X86.Pilot.NewCall0CModel.s0 m i) with
  | none => exact fun e => e.elim
  | some sm => exact fun e => ⟨sm, rfl, (vE_cells _).trans (e.pt.trans hpt.symm)⟩

/-- **Toward `ChildAcc`**: where the child slot returns, `replayUnchecked` returns. -/
theorem rpl_acc (h : Holds m i nT iv kb pi (proofV q)) {bytecode : List K} {table : Array K} {seed : Digest}
    {cl : AggregateClaims} (hnT : nT = bytecode.length)
    (hiv : ∀ j < 4, seed[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0))
    (hpu : ∀ j < 4, (statementDigest seed (Wit.childStmt table (cl, (EndDecode.proofOf q).toProof)))[j]! =
      UInt64.ofBitVec ((piWords pi).getD j 0))
    (hbus : BusAgr (X86.Pilot.NewCall0CModel.cIn m i).z (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (htail : TailAgr inferInstance (X86.Pilot.NewCall0CModel.cIn m i) (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (hs : (X86.Pilot.NewCall0CModel.chRes m i).isSome) :
    ∃ su, replayUnchecked bytecode.length seed
      (statementDigest seed (Wit.childStmt table (cl, (EndDecode.proofOf q).toProof)))
      (EndDecode.proofOf q).toProof.proof = .ok su := by
  have e := rpl_holds h hiv hpu hbus htail
  rw [hnT] at e
  unfold X86.Pilot.NewCall0CModel.chRes at hs
  revert e hs
  cases X86.Pilot.NewCall0CModel.rpl (X86.Pilot.NewCall0CModel.cIn m i) (X86.Pilot.NewCall0CModel.s0 m i) with
  | none => exact fun hs _ => absurd hs (by simp)
  | some sm =>
    intro _ e
    revert e
    cases replayUnchecked bytecode.length seed (statementDigest seed (Wit.childStmt table
      (cl, (EndDecode.proofOf q).toProof))) (EndDecode.proofOf q).toProof.proof with
    | error _ => exact fun e => e.elim
    | ok su => exact fun _ => ⟨su, rfl⟩

end

end X86Bridge.Pin

end
