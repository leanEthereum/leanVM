/-
  LeanVM.Guest.EndFinal

  The aggregation guest's soundness for the deployed bytecode: `MemoryGuestKnowledge` of the decoder
  `decode` (`Guest/EndDecode.lean`; `GuestKnowledgeSoundness` of `Security/GuestSoundness.lean` for a
  decoder of memories), given the decoder's obligations (`DecoderObligations`).
-/

module

public import LeanVM.Guest.EndDecode
public import LeanVM.Guest.Located.ReplayUnfolds
public import LeanVM.Guest.Located.Places
public import LeanVM.Facts.BytecodeShape
import LeanVM.Guest.B1.VerifySub.Sound
public import LeanVM.Guest.EndLoc
import LeanVM.Guest.Binding
import LeanVM.Guest.Start
import LeanVM.Guest.Batch.Node

/-!
# The guest's soundness

`decode` (`Guest/EndDecode.lean`) reads, off a memory, the IV and the statement from `main`'s frame
and the witness off the replayed frame map: each leanXMSS and leanSPHINCS signature off the frames
of its check, the DA matrix off `da_verify`'s and its callees' frames, each child's proof off its
`verify_sub` frame and the memory (`VerifySub.vsBytesOf`), the batching's hints off
`aggregate_claims`' frame and the memory. It chooses nothing: it is computed by the compiled decoder program, a cost-machine program with no
classical choice (`decoderFlatD_encode`). That it runs no verifier, only the machine (whose `KECCAK`
instruction checks Keccak-f[1600]), is checked by a test alone, `tests/LeanVMTests/Guest/Vc.lean`,
which follows every definition it unfolds to.

* `guest_knowledge : DecoderObligations → MemoryGuestKnowledge decode`: every valid execution of
  the guest on a public input decodes to a statement of that input's digest under the decoded IV,
  and a witness holding it (`NodeRelation`). The obligations are `sp_layer`'s calls and the claim
  lists'. The back end locates every call of `main` at a frame the run entered
  (`World.Entered`), so the located relation unfolds along the replayed frame map
  (`Located.unfoldsV_replay`), and B1 applies to it.
* `guest_children_typed`: on a valid execution, the deferring verifier's typed run accepts what
  each child's `verify_sub` frame read.
* `decode_eq`: on a memory of fewer than `2^64` words, `decode` reads `main`'s frame and the
  memory directly, with the replayed frame map.
* `decode_binds`: a consumer whose statement `s₀` has, under the IV `iv`, the public input's digest
  learns that the decoded IV and statement are `iv` and `s₀`, or holds an explicit Keccak-256
  collision.

They rest on B2, the back end's correctness at the guest (`End.mainBodyL_of`, `End.globSpec`:
`Compiler.contracts` given `Compiled.guest_compiles`), the places decoded from the table
(`Located.placesAgree`), and B1 (`B1.Main.main_sound_V_of_sub` with
`VerifySub.verify_sub_sound_w`).
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **Knowledge soundness of the guest program, for a decoder of memories**: from the memory of
every valid execution of the guest program on a public input, `decode` reads an IV, the node
statement the input commits to under that IV, and a witness proving it (`ExplainsPublicInput`). -/
def MemoryGuestKnowledge (decode : MemoryDecoder) : Prop :=
  ∀ input (t : Execution Guest.guestProgram), ValidExecution Guest.guestProgram input t →
    ExplainsPublicInput input (decode t.memory)

end

end LeanVM.Node

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Node
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Protocol LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

attribute [local instance] lexOrd

/-- **What the decoder takes from the schemes, the claim lists and the leanPCS verifier**: on every
valid execution, at its located relation, `sp_layer`'s calls are in its relation
(`B1.Main.LayerAt`); the claim lists' statements; `verify_lean_pcs_statement`'s, its claims and
openings those the decoder reads (`B1.Pcs.pcsWitOf`). -/
structure DecoderObligations : Prop where
  layer : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    B1.Main.LayerAt (Located.RLg t.memory) t.memory.read
  claimList : Digest.claim_list_digest_sound_Spec
  childClaimList : Digest.child_claim_list_digest_sound_Spec
  pcs : B1.Pcs.PcsSoundW B1.Pcs.pcsWitOf

/-- On a memory of fewer than `2^64` words, the decoder reads `main`'s frame and the memory
directly, with `main`'s row of the table of places and the replayed frame map. -/
theorem decode_eq {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    decode L = ⟨B1.Main.decIv (mainValWith L.read), B1.Main.decStmt (mainValWith L.read) L.read,
      B1.Main.decWitV (mainValWith L.read) L.read (Located.replayFrameV L)
        (VerifySub.vsBytesOf bytecode) B1.Pcs.pcsWitOf⟩ := by
  have hV : Located.frameVFast (Located.selfTest L.read)
      (Located.statesIn (Extraction.powIndex κ) (Extraction.powIndex guestProgram.logSize) guestProgram L
        Located.replayFuel ⟨addressOfIndex 0, 1⟩) L.read = Located.replayFrameV L := by
    rw [Located.replayFrameV, Located.readIn_powIndex hκ]
    exact (Located.frameVWith_eq_frameVFast _ L.read).symm
  simp only [decode, Located.readTable_powTable hκ, Located.statesTable_eq hκ, hV]

/-- A valid execution's memory has fewer than `2^64` words. -/
private theorem logMemorySize_lt {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) : t.logMemorySize < 64 := by
  have := hv.1.2.1
  unfold maxLogMem at this
  omega

/-- A valid execution's memory is an image of `2` to `2^32` words. -/
private theorem memOk_of {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) : MemOk t.memory.read :=
  ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩

set_option linter.concreteInstances false

variable [Compiled.Cpl.GuestChecks]

/-- **B2 at `main`, read off the table**: on a valid execution, `main`'s body under its row of the
table of places at `fp = 1`, its calls located, and the public input's cells. -/
theorem mainBodyP_of {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    Stmt.HoldsList (Located.RLg t.memory) t.memory.read (mainValWith t.memory.read) Data.core0.body
      False (fun rs ↦ rs = []) ∧
    LoadHolds t.memory.read 1 0 (digestHalves (publicInputDigest input)).1 ∧
    LoadHolds t.memory.read 1 1 (digestHalves (publicInputDigest input)).2 := by
  obtain ⟨hb, h0, h1⟩ := mainBodyL_of hv
  have hagree := Located.placesAgree 1 le_rfl (by decide) t.memory 1
  rw [coreOf_one] at hagree
  exact ⟨(B1.Sig.holdsList_congr _ (fun v hv => hagree v (List.mem_append_right _ hv)) _ _).mpr hb, h0, h1⟩

/-- **Soundness of the guest, its witness named**: given the obligations, every
valid execution of the guest on a public input decodes, from its memory, to a statement
of the input's digest under the decoded IV and a witness holding it. -/
theorem guest_knowledge (hD : DecoderObligations) : MemoryGuestKnowledge decode := by
  intro input t hv
  show ExplainsPublicInput input (decode t.memory)
  rw [decode_eq (logMemorySize_lt hv)]
  obtain ⟨hb, h0, h1⟩ := mainBodyP_of hv
  exact B1.Main.main_sound_V_of_sub hD.claimList hD.childClaimList
    (B1.VerifySub.verify_sub_sound_w bytecode) hD.pcs bytecode_length
    t.memory.read (memOk_of hv) _ _ (Located.unfoldsV_replay Located.placesAgree hv)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory) _ _ h0 h1 hb

/-- **A node opens at most `PCS_MAX_OPENINGS` raw leanPCS claims**: on a valid execution of the
guest, the claims of the decoded witness's raw statements are together at most the guest's cap. -/
theorem guest_rawPcsCapped (hD : DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    B1.Main.RawPcsCapped B1.Main.pcsMaxOpenings (decode t.memory).witness := by
  rw [decode_eq (logMemorySize_lt hv)]
  obtain ⟨hb, -, -⟩ := mainBodyP_of hv
  exact B1.Main.main_rawPcsCapped_V hD.claimList hD.childClaimList
    (B1.VerifySub.verify_sub_sound_w bytecode) hD.pcs bytecode_length
    t.memory.read (memOk_of hv) _ _ (Located.unfoldsV_replay Located.placesAgree hv)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory) _ hb

/-- **The chain of the raw leanPCS statements' claims holds small powers of `g`**: on a valid
execution of the guest, each cell of `main`'s `pcs_opened`, up to the raw statements' count, holds
`g^A` with `A ≤ PCS_MAX_OPENINGS`. -/
theorem guest_pcsOpened_pow (hD : DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    ∀ j ≤ B1.Main.lg (mainValWith t.memory.read) 8, ∃ A ≤ B1.Main.pcsMaxOpenings,
      LoadHolds t.memory.read (B1.Main.pcsOpened (mainValWith t.memory.read)) j (Verifier.gen ^ A) := by
  obtain ⟨hb, -, -⟩ := mainBodyP_of hv
  exact B1.Main.main_pcsOpened_V hD.claimList hD.childClaimList
    (B1.VerifySub.verify_sub_sound_w bytecode) hD.pcs bytecode_length
    t.memory.read (memOk_of hv) _ _ (Located.unfoldsV_replay Located.placesAgree hv)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory) _ hb

/-- **Every child's read is accepted**: on a valid execution of the guest, the deferring verifier's
typed run accepts what each child's `verify_sub` frame read (`VerifySub.vsPiOf` at the replayed
frame map), no scalar left. -/
theorem guest_children_typed (hD : DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < B1.Main.nKids (mainValWith t.memory.read)) :
    ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256) (st' : B1.TypedState),
      B1.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Compile.seedInput iv pi), [], none⟩,
          (VerifySub.vsPiOf t.memory.read (B1.Main.kidFrame t.memory.read
            (mainValWith t.memory.read) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).scalars,
          (VerifySub.vsPiOf t.memory.read (B1.Main.kidFrame t.memory.read
            (mainValWith t.memory.read) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).openings, []⟩ = some (true, st') ∧
      st'.stream = [] := by
  obtain ⟨hb, -, -⟩ := mainBodyP_of hv
  exact B1.Main.kids_of_sub_V hD.claimList hD.childClaimList
    (Q := fun rd σ V ↦ ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256)
      (st' : B1.TypedState), B1.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Compile.seedInput iv pi), [], none⟩, (VerifySub.vsPiOf rd σ V).scalars,
          (VerifySub.vsPiOf rd σ V).openings, []⟩ = some (true, st') ∧ st'.stream = [])
    (fun L hκ rd hrd C V hU hLe σ rets hb hpre ↦
      B1.VerifySub.verify_sub_typed bytecode bytecode_length L hκ rd hrd C V hU hLe σ rets hb hpre)
    t.memory.read (memOk_of hv) _ _ (Located.unfoldsV_replay Located.placesAgree hv)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory) _ hb hc

/-- **What a consumer learns**: a valid execution of the guest on the digest of its statement
`s₀` under the IV `iv` decodes to `iv` and `s₀`, or its memory and `s₀` give a Keccak-256
collision among the explicit candidates. -/
theorem decode_binds (hD : DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
    {iv : Digest256} {s₀ : NodeStatement} (hpub : publicInputDigest input = statementDigest iv s₀) :
    ((decode t.memory).iv = iv ∧ (decode t.memory).statement = s₀) ∨
      ∃ p ∈ collisionCandidates (decode t.memory).iv
        (decode t.memory).statement iv s₀, Collides p.1 p.2 := by
  obtain ⟨hd, hrel⟩ := guest_knowledge hD input t hv
  exact Binding.decoded_binds hpub hd

/-- **Soundness, the existential form**: a valid execution of the guest on `input` gives an IV and
a statement of the input's digest, of the guest's shape, that a witness holds (`NodeRelation`). -/
theorem guest_sound (hD : DecoderObligations) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge hD input t hv
  exact ⟨_, _, hd, hrel.hasBytecodeShape, _, hrel⟩

end
end LeanVM.Guest.End
