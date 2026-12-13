/-
  Guest.EndFinal

  The aggregation guest's soundness for the deployed bytecode: `MemoryGuestKnowledge` of the decoder
  `decode` (`Guest/EndDecode.lean`; `GuestKnowledgeSoundness` of `Guest/Statement/LeanVmGuest.lean` for a
  decoder of memories), given the decoder's obligations (`DecoderObligations`).
-/

module

public import Guest.Facts.BytecodeShape
public import Guest.EndDecode
import Guest.Located.ReplayUnfolds
public import Guest.BytecodeLevel.Sound
import Guest.Functions.Bits.Tables
import Guest.Functions.VerifySub.Sound
import Guest.Functions.VerifySub.KnownAll
import Guest.VsTabs
import Guest.WalkKnownAll
public import Guest.EndLoc
import Guest.Binding
import Guest.Start
import Guest.Batch.Node

/-!
# The guest's soundness

`decode` (`Guest/EndDecode.lean`) reads, off a memory, the IV and the statement from `main`'s frame
and the witness off the replayed frame map: each leanXMSS and leanSPHINCS signature off the frames
of its check, the DA matrix off `da_verify`'s and its callees' frames, each child's proof off its
`verify_sub` frame and the memory (`VerifySub.vsBytesOf`), the batching's hints off
`aggregate_claims`' frame and the memory. It chooses nothing: it is computed by the compiled decoder program, a cost-machine program with no
classical choice (`decoderFlatD_encode`). That it runs no verifier, only the machine (whose `KECCAK`
instruction checks Keccak-f[1600]), is checked by a test alone, `tests/GuestTests/Vc.lean`,
which follows every definition it unfolds to.

* `guest_knowledge : DecoderObligations → MemoryGuestKnowledge decode`: every valid execution of
  the guest on a public input decodes to a statement of that input's digest under the decoded IV,
  and a witness holding it (`NodeRelation`). The obligations are `sp_layer`'s calls and the claim
  lists'. The bytecode level locates every call of `main` at a frame the run entered
  (`Check.EnteredAt`), so the located relation unfolds along the replayed frame map
  (`Located.unfoldsV_replay`), and the function level applies to it.
* `guest_children_typed`: on a valid execution, the deferring verifier's typed run accepts what
  each child's `verify_sub` frame read.
* `decode_eq`: on a memory of fewer than `2^64` words, `decode` reads `main`'s frame and the
  memory directly, with the replayed frame map.
* `decode_binds`: a consumer whose statement `s₀` has, under the IV `iv`, the public input's digest
  learns that the decoded IV and statement are `iv` and `s₀`, or holds an explicit Keccak-256
  collision.

They rest on the bytecode level (`bytecodeSoundL`: the kernel-checked certificates, `VsDimsKnown`, `VsKnown` and
the walks' obligations) and the function level (`Functions.Main.main_sound_V_of_sub` with
`VerifySub.verify_sub_sound_w`), with the walks' obligations proved (`endPending_proved`,
below).
-/

/-!
## The bytecode level, proved, and the end theorems from the function level's statements

* `expTablesSound`: `exponent_tables`' returns are the exponent tables (the function level's
  `exponent_tables_holds`).
* `vsDimsKnown_proved`: `verify_sub`'s `dims_g[g^0]` below `g^34`, an arm `verify_tables`
  dispatches on (the function level's `VerifySub.vsDimsKnown0_holds`).
* `vsKnown_proved`: `verify_sub`'s `kappa_base` entries below `vsKbBound`, the arms
  `check_opening_terminal` dispatches on (the function level's `VerifySub.vsKnown_holds`), and the window table
  it hands `open_stacked` (`vsTabsKnown_proved`, `VsTabs.lean`).
* `EndPending`, `endPending_proved`: the walks' cut obligations (`WalkKnown`; `walkKnown_proved`,
  `WalkKnownAll.lean`: the opened positions' window dispatches (`winsP_of_run`) through the
  certificates' cells, and the GKR layers' parities); `verify_sub`'s statement is
  `VerifySub.verify_sub_sound_w`.
* `bytecodeSoundL_of`, `bytecodeSoundL`: the bytecode level by checker K (`bytecode_step`, `bytecode_mainL`), `bytecodeSoundL` from
  `EndPending`.
-/

namespace LeanVM.Node

open LeanVM.Parameters Common.Parameters LeanVM.Semantics

@[expose] public section

/-- **Knowledge soundness of the guest program, for a decoder of memories**: from the memory of
every valid execution of the guest program on a public input within leanVM's limits, `decode` reads an IV, the node statement the
input commits to under that IV, and a witness proving it (`ExplainsPublicInput`). -/
def MemoryGuestKnowledge (decode : MemoryDecoder) : Prop :=
  ∀ input (t : Execution Guest.guestProgram), ValidExecution Guest.guestProgram input t → WithinLimits t →
    ExplainsPublicInput input (decode t.memory)

end

end LeanVM.Node

namespace LeanVM.Guest.End

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Node LeanVM.Guest.Functions
open LeanVM.Protocol.KeccakHash LeanVM.Protocol Common.KeccakHash

@[expose] public section

/-- **`exponent_tables`' relation is the exponent tables** (the function level's `exponent_tables_holds`). -/
theorem expTablesSound : ExpTablesSound := fun rd q h ↦
  have ht := (exponent_tables_holds rd [] [q]).mp h
  ⟨ht.1, ht.2.1⟩

/-- **`verify_sub`'s `kappa_base`** below `vsKbBound` (the function level's `VerifySub.vsKnown_holds`;
`coreOf (fn_idx% «verify_sub»)` is `fn% «verify_sub»`), and its window table at `tabs`. -/
theorem vsKnown_proved : VsKnown :=
  ⟨fun L h16 h32 σ hexp h ↦ VerifySub.vsKnown_holds L h16 h32 rfl σ hexp h, vsTabsKnown_proved⟩

/-- **`verify_sub`'s `dims_g[g^0]`** below `g^34`, an arm `verify_tables` dispatches on (the function level's
`VerifySub.vsDimsKnown0_holds`). -/
theorem vsDimsKnown_proved : VsDimsKnown := fun L h16 h32 σ h ↦
  VerifySub.vsDimsKnown0_holds L h16 h32 rfl σ h

/-- **The walks' cut obligations**, what the bytecode level takes beyond `verify_sub`'s. -/
structure EndPending : Prop where
  /-- The walks' cut obligations. -/
  walk : WalkKnown

/-- **The walks' cut obligations hold** (`walkKnown_proved`). -/
theorem endPending_proved : EndPending := ⟨walkKnown_proved⟩

/-- **The bytecode level, proved**, given `verify_sub`'s `dims_g` and `kappa_base` bounds and the walks'
obligations. -/
theorem bytecodeSoundL_of (hvd : VsDimsKnown) (hvs : VsKnown) (hwalk : WalkKnown) : BytecodeSoundL :=
  ⟨bytecode_step fun _ h2 hj ↦ cutsKnown_of hvd hvs hwalk h2 hj, bytecode_mainL expTablesSound⟩

/-- **The bytecode level, proved**, given `verify_sub`'s obligations. -/
theorem bytecodeSoundL (h : EndPending) : BytecodeSoundL := bytecodeSoundL_of vsDimsKnown_proved vsKnown_proved h.walk

end
end LeanVM.Guest.End

namespace LeanVM.Guest.End

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Check LeanVM.Node
  Common.Parameters
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Digest LeanVM.Protocol LeanVM.Protocol.KeccakHash
  Common Common.KeccakHash
open scoped ENNReal

@[expose] public section

attribute [local instance] lexOrd

/-- **What the decoder takes from the schemes and the claim lists**: on every valid execution, at
its located relation, `sp_layer`'s calls are in its relation (`Functions.Main.LayerAt`); the claim
lists' statements. -/
structure DecoderObligations : Prop where
  layer : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    Functions.Main.LayerAt (Located.RLg t.memory) t.memory.read
  claimList : Digest.claim_list_digest_sound_Spec
  childClaimList : Digest.child_claim_list_digest_sound_Spec

/-- On a memory of fewer than `2^64` words, the decoder reads `main`'s frame and the memory
directly, with the replayed frame map. -/
theorem decode_eq {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    decode L = ⟨Functions.Main.decIv (valG L 1 (certOf 1)), Functions.Main.decStmt (valG L 1 (certOf 1)) L.read,
      Functions.Main.decWitV (valG L 1 (certOf 1)) L.read (Located.replayFrameV L)
        (VerifySub.vsBytesOf bytecode)⟩ := by
  have hV : Located.frameVFast (Located.preTest L.read)
      (Located.statesIn (Extraction.powIndex κ) (Extraction.powIndex guestProgram.logSize) guestProgram L
        Located.replayFuel ⟨addressOfIndex 0, 1⟩) L.read = Located.replayFrameV L := by
    rw [Located.replayFrameV, Located.readIn_powIndex hκ]
    exact (Located.frameVWith_eq_frameVFast _ L.read).symm
  simp only [decode, Located.readTable_powTable hκ, Located.statesTable_eq hκ, hV]
  rfl

/-- **Soundness of the guest, its witness named**: given the obligations, every
valid execution of the guest on a public input within leanVM's limits decodes, from its memory, to a statement
of the input's digest under the decoded IV and a witness holding it. -/
theorem guest_knowledge (hD : DecoderObligations) : MemoryGuestKnowledge decode := by
  intro input t hv hl
  have hκ : t.logMemorySize < 64 := by
    have := hl.2
    unfold maxLogMem at this
    omega
  show ExplainsPublicInput input (decode t.memory)
  rw [decode_eq hκ]
  obtain ⟨hb, h0, h1⟩ := mainBodyL_of (bytecodeSoundL endPending_proved) hv hl
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hl.1, hl.2.trans (by decide), t.memory, rfl⟩
  exact Functions.Main.main_sound_V_of_sub hD.claimList hD.childClaimList
    (Functions.VerifySub.verify_sub_sound_w bytecode) bytecode_length
    t.memory.read hm _ _ (Located.unfoldsV_replay (bytecodeSoundL endPending_proved) hv hl)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory) _ _ h0 h1 hb

/-- **Every child's read is accepted**: on a valid execution of the guest, the deferring verifier's
typed run accepts what each child's `verify_sub` frame read (`VerifySub.vsPiOf` at the replayed
frame map), no scalar left. -/
theorem guest_children_typed (hD : DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) {c : ℕ}
    (hc : c < Functions.Main.nKids (valG t.memory 1 (certOf 1))) :
    ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256) (st' : Functions.TypedState),
      Functions.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Common.Transcript.seedInput iv pi), [], none⟩,
          (VerifySub.vsPiOf t.memory.read (Functions.Main.kidFrame t.memory.read
            (valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).scalars,
          (VerifySub.vsPiOf t.memory.read (Functions.Main.kidFrame t.memory.read
            (valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).openings, []⟩ = some (true, st') ∧
      st'.stream = [] := by
  obtain ⟨hb, -, -⟩ := mainBodyL_of (bytecodeSoundL endPending_proved) hv hl
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hl.1, hl.2.trans (by decide), t.memory, rfl⟩
  exact Functions.Main.kids_of_sub_V hD.claimList hD.childClaimList
    (Q := fun rd σ V ↦ ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256)
      (st' : Functions.TypedState), Functions.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Common.Transcript.seedInput iv pi), [], none⟩, (VerifySub.vsPiOf rd σ V).scalars,
          (VerifySub.vsPiOf rd σ V).openings, []⟩ = some (true, st') ∧ st'.stream = [])
    (fun L hκ rd hrd C V hU hLe σ rets hb hpre ↦
      Functions.VerifySub.verify_sub_typed bytecode bytecode_length L hκ rd hrd C V hU hLe σ rets hb hpre)
    t.memory.read hm _ _ (Located.unfoldsV_replay (bytecodeSoundL endPending_proved) hv hl)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory) _ hb hc

/-- **What a consumer learns**: a valid execution of the guest within leanVM's limits on the digest
of its statement `s₀` under the IV `iv` decodes to `iv` and `s₀`, or its memory and `s₀` give a
Keccak-256 collision among the explicit candidates. -/
theorem decode_binds (hD : DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) (hl : WithinLimits t)
    {iv : Digest256} {s₀ : NodeStatement} (hpub : publicInputDigest input = statementDigest iv s₀) :
    ((decode t.memory).iv = iv ∧ (decode t.memory).statement = s₀) ∨
      ∃ p ∈ collisionCandidates (decode t.memory).iv
        (decode t.memory).statement iv s₀, Collides p.1 p.2 := by
  obtain ⟨hd, hrel⟩ := guest_knowledge hD input t hv hl
  exact Binding.decoded_binds hpub hd

/-- **Soundness, the existential form**: a valid execution of the guest on `input` within leanVM's
limits gives an IV and a statement of the input's digest, of the guest's shape, that a witness
holds (`NodeRelation`). -/
theorem guest_sound (hD : DecoderObligations) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge hD input t hv hl
  exact ⟨_, _, hd, hrel.hasBytecodeShape, _, hrel⟩

end
end LeanVM.Guest.End
