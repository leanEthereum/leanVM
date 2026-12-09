/-
  LeanVM.Guest.EndFinal

  The aggregation guest's soundness for the deployed bytecode: `MemoryGuestKnowledge` of the decoder
  `decode` (`Guest/EndDecode.lean`; `GuestKnowledgeSoundness` of `Statement/LeanVmGuest.lean` for a
  decoder of memories and rows; `MemoryAggregateSound`, in the random-permutation model, is composed
  in `LeanVM/Guest/EndRpm.lean`), given the decoder's obligations (`DecoderObligations`).
-/

module

public import LeanVM.Guest.EndDecode
import LeanVM.Guest.Located.ReplayUnfolds
public import LeanVM.Facts.BytecodeShape
public import LeanVM.Guest.Sound
import LeanVM.Guest.B1.Bits.Tables
import LeanVM.Guest.B1.VerifySub.Sound
import LeanVM.Guest.B1.VerifySub.KnownAll
import LeanVM.Guest.VsTabs
import LeanVM.Guest.WalkKnownAll
public import LeanVM.Guest.EndLoc
import LeanVM.Guest.Binding
import LeanVM.Guest.Start
import LeanVM.Guest.Batch.Node

/-!
# The guest's soundness

`decode P` (`Guest/EndDecode.lean`) reads, off a memory and its `KECCAK` rows, the IV and the
statement from `main`'s frame and the witness off the replayed frame map: each leanXMSS and
leanSPHINCS signature off the frame of its check, its hinted values off the rows at the registers
of its `KECCAK` instructions (at the positions `P`) and the frames the replay entered
(`replayFp`), the DA matrix off `da_verify`'s and its callees' frames, each child's proof off its
`verify_sub` frame and the memory (`VerifySub.vsBytesOf`), the batching's hints off
`aggregate_claims`' frame and the memory. It chooses nothing: it is computed by the compiled decoder program, a cost-machine program with no
classical choice (`decoderFlatD_encode`). That it runs no verifier, only the machine (whose `KECCAK`
instruction checks Keccak-f[1600]), is checked by a test alone, `tests/LeanVMTests/Guest/Vc.lean`,
which follows every definition it unfolds to.

* `guest_knowledge : DecoderObligations P → MemoryGuestKnowledge (decode P)`: every valid execution
  of the guest on a public input decodes to a statement of that input's digest under the decoded
  IV, and a witness holding it (`NodeRelation`). The obligations are the schemes' (the hinted
  values fit the rows, `sp_layer`'s calls, the leanSPHINCS check's statement), the claim lists' and
  `verify_tables`'. B2 locates every call of `main` at a frame the run entered
  (`Check.EnteredAt`), so the located relation unfolds along the replayed frame map
  (`Located.unfoldsV_replay`), and B1 applies to it.
* `guest_children_typed`: on a valid execution, the deferring verifier's typed run accepts what
  each child's `verify_sub` frame read.
* `decode_eq`: on a memory of fewer than `2^64` words, `decode` reads `main`'s frame, the memory and
  the rows directly, with the replayed frame map.
* `aggregate_sound_outer : MemoryAggregateSound decode` (`EndRpm.lean`): in the
  random-permutation experiment, the verifier accepts a proof of the guest on the digest of a
  statement `s` under the deployed IV, `s` of the guest's shape, while no
  execution is extracted from the proof and the adversary's transcript, or the extracted one does
  not decode to the deployed IV, `s` and a witness holding it, nor give a Keccak-256 collision
  among `collisionCandidates`, with probability at most the bound of `KnowledgeSoundnessVcv`.
* `decode_binds`: a consumer whose statement `s₀` has, under the IV `iv`, the public input's digest
  learns that the decoded IV and statement are `iv` and `s₀`, or holds an explicit Keccak-256
  collision.

They rest on B2 (`b2SoundL`: the kernel-checked certificates, `VsDimsKnown`, `VsKnown` and
the walks' obligations) and B1 (`B1.Main.main_sound_V_of_sub` with
`VerifySub.verify_sub_sound_w`), with the walks' obligations proved (`endPending_proved`,
below).
-/

/-!
## B2, proved, and the end theorems from B1's statements

* `expTablesSound`: `exponent_tables`' returns are the exponent tables (B1-a's
  `exponent_tables_holds`).
* `vsDimsKnown_proved`: `verify_sub`'s `dims_g[g^0]` below `g^34`, an arm `verify_tables`
  dispatches on (B1-d's `VerifySub.vsDimsKnown0_holds`).
* `vsKnown_proved`: `verify_sub`'s `kappa_base` entries below `vsKbBound`, the arms
  `check_opening_terminal` dispatches on (B1-d's `VerifySub.vsKnown_holds`), and the window table
  it hands `open_stacked` (`vsTabsKnown_proved`, `VsTabs.lean`).
* `EndPending`, `endPending_proved`: the walks' cut obligations (`WalkKnown`; `walkKnown_proved`,
  `WalkKnownAll.lean`: the opened positions' window dispatches (`winsP_of_run`) through the
  certificates' cells, and the GKR layers' parities); `verify_sub`'s statement is
  `VerifySub.verify_sub_sound_w`.
* `b2SoundL_of`, `b2SoundL`: checker K's B2 (`b2_step`, `b2_mainL`), `b2SoundL` from
  `EndPending`.
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **Knowledge soundness of the guest program, for a decoder of executions**: from the memory and
the `KECCAK` rows of every valid execution of the guest program on a public input, `decode` reads
an IV, the node statement the input commits to under that IV, and a witness proving it
(`ExplainsPublicInput`). -/
def MemoryGuestKnowledge (decode : MemoryDecoder) : Prop :=
  ∀ input (t : Execution Guest.guestProgram), ValidExecution Guest.guestProgram input t →
    ExplainsPublicInput input (decode t.memory t.keccakRows)

end

end LeanVM.Node

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Node LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`exponent_tables`' relation is the exponent tables** (B1-a's `exponent_tables_holds`). -/
theorem expTablesSound : ExpTablesSound := fun rd q h ↦
  have ht := (exponent_tables_holds rd [] [q]).mp h
  ⟨ht.1, ht.2.1⟩

/-- **`verify_sub`'s `kappa_base`** below `vsKbBound` (B1-d's `VerifySub.vsKnown_holds`;
`coreOf (fn_idx% «verify_sub»)` is `fn% «verify_sub»`), and its window table at `tabs`. -/
theorem vsKnown_proved : VsKnown :=
  ⟨fun L _ h16 h32 σ hexp h ↦ VerifySub.vsKnown_holds L h16 h32 rfl σ hexp h, vsTabsKnown_proved⟩

/-- **`verify_sub`'s `dims_g[g^0]`** below `g^34`, an arm `verify_tables` dispatches on (B1-d's
`VerifySub.vsDimsKnown0_holds`). -/
theorem vsDimsKnown_proved : VsDimsKnown := fun L _ h16 h32 σ h ↦
  VerifySub.vsDimsKnown0_holds L h16 h32 rfl σ h

/-- **The walks' cut obligations**, what B2 takes beyond `verify_sub`'s. -/
structure EndPending : Prop where
  /-- The walks' cut obligations. -/
  walk : WalkKnown

/-- **The walks' cut obligations hold** (`walkKnown_proved`). -/
theorem endPending_proved : EndPending := ⟨walkKnown_proved⟩

/-- **B2, proved**, given `verify_sub`'s `dims_g` and `kappa_base` bounds and the walks'
obligations. -/
theorem b2SoundL_of (hvd : VsDimsKnown) (hvs : VsKnown) (hwalk : WalkKnown) : B2SoundL :=
  ⟨b2_step fun _ h2 hj ↦ cutsKnown_of hvd hvs hwalk h2 hj, b2_mainL expTablesSound⟩

/-- **B2, proved**, given `verify_sub`'s obligations. -/
theorem b2SoundL (h : EndPending) : B2SoundL := b2SoundL_of vsDimsKnown_proved vsKnown_proved h.walk

end
end LeanVM.Guest.End

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Check LeanVM.Node
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Protocol LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

attribute [local instance] lexOrd

theorem rowsReader_read {κ : ℕ} (L : MemoryImage κ) (R : KeccakRows) :
    rowsReader L.read R = rdG L R := rfl

/-- **The frame the replay entered `f` at on `args`, `rets`** (`Located.firstEntered`, the frame
`Located.replayFrameV` reads), `0` if none. -/
noncomputable def replayFp {κ : ℕ} (L : MemoryImage κ) (f : ℕ) (args rets : List E) : K :=
  (Located.firstEntered (Located.statesIn (Extraction.powIndex κ)
    (Extraction.powIndex guestProgram.logSize) guestProgram L Located.replayFuel ⟨addressOfIndex 0, 1⟩)
    (Located.readIn (Extraction.powIndex κ) L) f args rets).getD 0

/-- **What the decoder takes from the schemes and the claim lists**: on every valid execution, at
its located relation along the replayed frame map, the hinted values read at the positions `P` fit
the leanXMSS and leanSPHINCS checks' rows (`B1.Main.XFitsV`, `B1.Main.SFitsV`) and `sp_layer`'s
calls are in its relation (`B1.Main.LayerAt`); the leanSPHINCS check's statement
(`B1.Main.SphincsSoundV`) and the claim lists'. -/
structure DecoderObligations (P : DecoderPcs) : Prop where
  xmss : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    B1.Main.XFitsV (xvalsOf P t.keccakRows (replayFp t.memory)) (Located.RLg t.memory t.keccakRows)
      (rdG t.memory t.keccakRows) (Located.replayFrameV t.memory)
  sphincs : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    B1.Main.SFitsV (svalsOf P t.keccakRows (replayFp t.memory)) (Located.RLg t.memory t.keccakRows)
      (rdG t.memory t.keccakRows) (Located.replayFrameV t.memory)
  layer : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    B1.Main.LayerAt (Located.RLg t.memory t.keccakRows) (rdG t.memory t.keccakRows)
  sphincsSound : B1.Main.SphincsSoundV
  claimList : Digest.claim_list_digest_sound_Spec
  childClaimList : Digest.child_claim_list_digest_sound_Spec

/-- On a memory of fewer than `2^64` words, the decoder reads `main`'s frame, the memory and the
rows directly, with the replayed frame map and its frames' pointers. -/
theorem decode_eq (P : DecoderPcs) {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) (R : KeccakRows) :
    decode P L R = ⟨B1.Main.decIv (valG L 1 (certOf 1)),
      B1.Main.decStmt (valG L 1 (certOf 1)) (rdG L R),
      B1.Main.decWitV (xvalsOf P R (replayFp L)) (svalsOf P R (replayFp L)) (valG L 1 (certOf 1))
        (rdG L R) (Located.replayFrameV L) (VerifySub.vsBytesOf bytecode)⟩ := by
  have hV : Located.frameVFast (Located.preTest (rdG L R))
      (Located.statesIn (Extraction.powIndex κ) (Extraction.powIndex guestProgram.logSize) guestProgram L
        Located.replayFuel ⟨addressOfIndex 0, 1⟩) (rdG L R) = Located.replayFrameV L := by
    rw [Located.replayFrameV, Located.readIn_powIndex hκ]
    exact (Located.frameVWith_eq_frameVFast _ (rdG L R)).symm
  have hfp : (fun f args rets ↦ ((Located.entryTable (Located.preTest (rdG L R))
      (Located.statesIn (Extraction.powIndex κ) (Extraction.powIndex guestProgram.logSize) guestProgram L
        Located.replayFuel ⟨addressOfIndex 0, 1⟩) (rdG L R)).get? (Located.callKey f args rets)).getD 0) =
      replayFp L := by
    funext f args rets
    rw [replayFp, Located.readIn_powIndex hκ, Located.entryTable_get?]
    rfl
  simp only [decode, Located.readTable_powTable hκ, Located.statesTable_eq hκ, rowsReader_read, hV,
    hfp]
  rfl

/-- **Soundness of the guest, its witness named**: at positions meeting the obligations, every
valid execution of the guest on a public input decodes, from its memory and its rows, to a statement
of the input's digest under the decoded IV and a witness holding it. -/
theorem guest_knowledge {P : DecoderPcs} (hD : DecoderObligations P) :
    MemoryGuestKnowledge (decode P) := by
  intro input t hv
  have hκ : t.logMemorySize < 64 := by
    have := hv.1.2.1
    unfold maxLogMem at this
    omega
  show ExplainsPublicInput input (decode P t.memory t.keccakRows)
  rw [decode_eq P hκ]
  obtain ⟨hb, h0, h1⟩ := mainBodyL_of (b2SoundL endPending_proved) hv
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩
  exact B1.Main.main_sound_V_of_sub hD.sphincsSound hD.claimList hD.childClaimList
    (B1.VerifySub.verify_sub_sound_w bytecode) bytecode_length
    (rdG t.memory t.keccakRows) hm (KeccakTable.tableReader_free _ _ _) (KeccakTable.tableReader_rows _ _ _)
    _ _ (Located.unfoldsV_replay (b2SoundL endPending_proved) hv) (hD.xmss input t hv) (hD.sphincs input t hv)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory t.keccakRows) _ _ h0 h1 hb

/-- **Every child's read is accepted**: on a valid execution of the guest, the deferring verifier's
typed run accepts what each child's `verify_sub` frame read (`VerifySub.vsPiOf` at the replayed
frame map), no scalar left. -/
theorem guest_children_typed {P : DecoderPcs} (hD : DecoderObligations P) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < B1.Main.nKids (valG t.memory 1 (certOf 1))) :
    ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256) (st' : B1.TypedState),
      B1.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Compile.seedInput iv pi), [], none⟩,
          (VerifySub.vsPiOf (rdG t.memory t.keccakRows) (B1.Main.kidFrame (rdG t.memory t.keccakRows)
            (valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).scalars,
          (VerifySub.vsPiOf (rdG t.memory t.keccakRows) (B1.Main.kidFrame (rdG t.memory t.keccakRows)
            (valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).openings, []⟩ = some (true, st') ∧
      st'.stream = [] := by
  obtain ⟨hb, -, -⟩ := mainBodyL_of (b2SoundL endPending_proved) hv
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩
  exact B1.Main.kids_of_sub_V hD.sphincsSound hD.claimList hD.childClaimList
    (Q := fun rd σ V ↦ ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256)
      (st' : B1.TypedState), B1.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Compile.seedInput iv pi), [], none⟩, (VerifySub.vsPiOf rd σ V).scalars,
          (VerifySub.vsPiOf rd σ V).openings, []⟩ = some (true, st') ∧ st'.stream = [])
    (fun L hκ rd hrd hf hrows C V hU hLe σ rets hb hpre ↦
      B1.VerifySub.verify_sub_typed bytecode bytecode_length L hκ rd hrd hf hrows C V hU hLe
        σ rets hb hpre)
    (rdG t.memory t.keccakRows) hm (KeccakTable.tableReader_free _ _ _) (KeccakTable.tableReader_rows _ _ _) _ _
    (Located.unfoldsV_replay (b2SoundL endPending_proved) hv) (hD.xmss input t hv) (hD.sphincs input t hv)
    (hD.layer input t hv) (Located.rlg_le_rel t.memory t.keccakRows) _ hb hc

/-- **What a consumer learns**: a valid execution of the guest on the digest of its statement
`s₀` under the IV `iv` decodes to `iv` and `s₀`, or its memory and `s₀` give a Keccak-256
collision among the explicit candidates. -/
theorem decode_binds {P : DecoderPcs} (hD : DecoderObligations P) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
    {iv : Digest256} {s₀ : NodeStatement} (hpub : publicInputDigest input = statementDigest iv s₀) :
    ((decode P t.memory t.keccakRows).iv = iv ∧ (decode P t.memory t.keccakRows).statement = s₀) ∨
      ∃ p ∈ collisionCandidates (decode P t.memory t.keccakRows).iv
        (decode P t.memory t.keccakRows).statement iv s₀, Collides p.1 p.2 := by
  obtain ⟨hd, hrel⟩ := guest_knowledge hD input t hv
  exact Binding.decoded_binds hpub hd

/-- **Soundness, the existential form**: a valid execution of the guest on `input` gives an IV and
a statement of the input's digest, of the guest's shape, that a witness holds (`NodeRelation`). -/
theorem guest_sound {P : DecoderPcs} (hD : DecoderObligations P) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge hD input t hv
  exact ⟨_, _, hd, hrel.hasBytecodeShape, _, hrel⟩

end
end LeanVM.Guest.End
