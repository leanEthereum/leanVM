/-
  LeanVM.Guest.EndFinal

  The aggregation guest's soundness for the deployed bytecode, with nothing assumed: the decoder
  `decode`, which replays the run, and `MemoryGuestKnowledge` (`GuestKnowledgeSoundness` of
  `Statement/LeanVmGuest.lean` for a decoder of memories; `MemoryAggregateSound`, in the
  random-permutation model, is composed in `LeanVM/Guest/EndRpm.lean`).
-/

module

public import LeanVM.Guest.Located.ReplayFast
public import LeanVM.Guest.Located.ReplayUnfolds
public import LeanVM.Facts.BytecodeShape
public import LeanVM.Guest.Sound
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.VerifySub.Sound
public import LeanVM.Guest.B1.VerifySub.KnownAll
public import LeanVM.Guest.VsTabs
public import LeanVM.Guest.WalkKnownAll
public import LeanVM.Guest.EndLoc
public import LeanVM.Guest.Located.Interface
public import LeanVM.Guest.B1.Main.SoundV
public import LeanVM.Guest.Binding
public import LeanVM.Protocol.LeanVMSound

/-!
# The guest's soundness

`decode` reads, off a memory `L`, through the sorted table of its `2^κ` addresses
(`Located.readTable`, `Extraction.Fast.powTable`, the extractor's binary search), the IV and the
statement from `main`'s frame (`fp = 1`, the words of `main`'s certificate's cells, `mainValWith`)
and the witness `B1.Main.decWitV` off `main`'s valuation, the memory and the **replayed** frame map
(`Located.replayFrameV`): the run from `(g^0, 1)` stepped through the tables (`Located.statesTable`,
the extractor's `stepTable`), each call given the valuation of the first frame at which the run
entered its callee (the entries indexed once, `Located.frameVFast`), its precondition holding there
(decided, `Located.preTest`) and its argument and return cells holding the call's words. So each
leanXMSS and leanSPHINCS signature is read off the frame of its check, the DA matrix off
`da_verify`'s and its callees' frames, each child's proof off its `verify_sub` frame and the memory
(`VerifySub.vsBytesOf`: the bytes of the stream words `verify_sub` reads and the openings
`open_stacked`'s queries hash), the batching's hints off `aggregate_claims`' frame and the memory.
It chooses nothing: it is computed by the compiled decoder program, a cost-machine program with no
classical choice (`decoderFlatD_encode`). That it runs no verifier, only the machine (whose `KECCAK`
instruction checks Keccak-f[1600]), is checked by a test alone, `tests/LeanVMTests/Guest/Vc.lean`,
which follows every definition it unfolds to.

* `guest_knowledge : MemoryGuestKnowledge decode`: every valid execution of the guest on a
  public input decodes to a statement of that input's digest under the decoded IV, and a witness
  holding it (`NodeRelation`). B2 locates every call of `main` at a frame the run entered
  (`Check.EnteredAt`), so the located relation unfolds along the replayed frame map
  (`Located.unfoldsV_replay`), and B1 applies to it.
* `guest_children_typed`: on a valid execution, the deferring verifier's typed run accepts what
  each child's `verify_sub` frame read.
* `decode_eq`: on a memory of fewer than `2^64` words, `decode` is `decodeV`'s reading with the
  replayed frame map in place of `Located.frameV`.
* `aggregate_sound_outer : MemoryAggregateSound decode` (`EndRpm.lean`): in the
  random-permutation experiment, the verifier accepts a proof of the guest on the digest of a
  statement `s` under the deployed IV, `s` of the guest's shape, while no
  execution is extracted from the proof and the adversary's transcript, or the extracted one does
  not decode to the deployed IV, `s` and a witness holding it, nor give a Keccak-256 collision
  among `collisionCandidates`, with probability at most the bound of `KnowledgeSoundness`.
* `decode_binds`: a consumer whose statement `s₀` (its deferred claim of the bytecode's shape) has,
  under the IV
  `iv`, the public input's digest learns that the decoded IV and statement are `iv` and `s₀`,
  or holds an explicit Keccak-256 collision.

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

/-!
## The guest's witness, named

The decoder `decodeWith W` reads, off a memory `L`:

* the IV and the statement from `main`'s frame (`fp = 1`, the words of `main`'s certificate's
  cells `σ = Check.valG L 1 (certOf 1)`: `B1.Main.decIv σ`, `B1.Main.decStmt σ L.read`);
* the witness `W σ L.read (Located.frameV L)`: `main`'s witness as a function of its valuation, the
  memory and the frame map of the memory, which gives each call the valuation of its frame, the
  first frame of the memory at which the callee's code holds on the call's words
  (`Located.frameOf`). With B1-f's `decWitV σ rd V piOf` for `W`, each signature, matrix, child
  proof and the batching's hints is read off the frames of the functions that checked them.

`SoundHyps W` gathers what the theorems rest on: B2 (`B2SoundL`, proved from the certificates
and B1's statements about the core IR, above) and `main`'s soundness with the
witness `W` over any
call relation that unfolds along a frame map (`Located.MainSoundV`).

* `guest_knowledge_of`: every valid execution of the guest on a public input decodes to a
  statement of that input's digest under the decoded IV, and a witness holding it (`NodeRelation`).
  B2 gives `main`'s body at its frame with every call located (`mainBodyL_of`); the located
  relation unfolds along the memory's frame map (`Located.unfoldsV_RL`), so B1 applies to it.
* `decode_binds_of`: a consumer whose own statement `s₀` (its deferred claim of the bytecode's
  shape) has, under the
  IV `iv`, the public input's digest learns that the decoded IV and statement are `iv` and
  `s₀`, or holds an explicit Keccak-256 collision (`collisionCandidates`).
* `aggregate_knowledge_of`, `aggregate_sound_outer_of : MemoryAggregateSound (decodeWith W)`:
  composed with knowledge soundness in the random-permutation model, in `LeanVM/Guest/EndRpm.lean`.

**With B1's witnesses** (`decodeV piOf`): `W σ rd V = B1.Main.decWitV σ rd V piOf`, `main`'s
witness with each callee's read off the frame map (B1-f), the child proof by `piOf` (B1-d). Then
`main`'s soundness is B1-f's `main_sound_V_of_sub`, from `verify_sub`'s statement with its proof
named (`B1.Main.SubSoundW bytecode piOf`), and the theorems rest on `B2SoundL` and
`SubSoundW bytecode piOf` alone (`soundHyps_of_sub`, `guest_knowledge_V`, `decode_binds_V`; and
`aggregate_sound_outer_V` in `EndRpm.lean`).
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **A decoder of memories**: from a memory, an IV, a statement and a witness. The statement's
decoder is a cost-machine program (`GuestKnowledgeSoundness`, `Statement/LeanVmGuest.lean`); this is
the proofs' form, which `Ram/End/Decoder.lean` relates to it. -/
abbrev MemoryDecoder : Type := ∀ {κ : ℕ}, MemoryImage κ → Decoding

/-- **Knowledge soundness of the guest program, for a decoder of memories**: from the memory of
every valid execution of the guest program on a public input, `decode` reads an IV, the node statement the
input commits to under that IV, and a witness proving it (`ExplainsPublicInput`). -/
def MemoryGuestKnowledge (decode : MemoryDecoder) : Prop :=
  ∀ input (t : Execution Guest.guestProgram), ValidExecution Guest.guestProgram input t →
    ExplainsPublicInput input (decode t.memory)

end

end LeanVM.Node

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Check LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Guest.Binding
open scoped ENNReal

@[expose] public section

/-- **The guest's decoder, for `main`'s witness function `W`**: the IV and the statement `main`'s
frame holds, and the witness `W` reads off `main`'s valuation, the memory and the memory's frame
map. -/
noncomputable def decodeWith (W : Val → Reader → FrameMap → NodeWitness) : MemoryDecoder :=
  fun {_} L ↦
  let σ := valG L 1 (certOf 1)
  ⟨B1.Main.decIv σ, B1.Main.decStmt σ L.read, W σ L.read (Located.frameV L)⟩

/-- **What the guest's soundness rests on**, for `main`'s witness function `W`: B2, and `main`'s
soundness over any call relation that unfolds along a
frame map. -/
structure SoundHyps (W : Val → Reader → FrameMap → NodeWitness) : Prop where
  /-- B2 (`b2_step`, `b2_mainL`; `b2SoundL_of`). -/
  b2 : B2SoundL
  /-- `main`'s soundness with the witness `W` (B1-f, B1-d, B1-b). -/
  main : Located.MainSoundV bytecode W

variable {W : Val → Reader → FrameMap → NodeWitness}

/-- **Soundness of the deployed guest, its witness named**: every valid execution of the guest on
a public input decodes, from its memory, to a statement of the input's digest under the decoded
IV and a witness holding it. -/
theorem guest_knowledge_of (h : SoundHyps W) : MemoryGuestKnowledge (decodeWith W) := by
  intro input t hv
  obtain ⟨hb, h0, h1⟩ := mainBodyL_of h.b2 hv
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩
  exact h.main bytecode_length t.memory.read hm _ _ (Located.unfoldsV_RL t.memory)
    (Located.rlg_le_rel t.memory) _ _ h0 h1 hb

/-- **What a consumer learns**: a valid execution of the guest on the digest of its statement
`s₀` under the IV `iv` (`s₀`'s deferred claim of the bytecode's shape: `bytecode`'s `23`
coordinates, which the outer verifier's check that it holds implies) decodes to
`iv` and `s₀`, or its memory and `s₀` give a Keccak-256 collision among the explicit
candidates. -/
theorem decode_binds_of (h : SoundHyps W) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) {iv : Digest256} {s₀ : NodeStatement}
    (hs₀ : s₀.deferredClaim.HasBytecodeShape bytecode) (hpub : publicInputDigest input = statementDigest iv s₀) :
    ((decodeWith W t.memory).iv = iv ∧ (decodeWith W t.memory).statement = s₀) ∨
      ∃ p ∈ collisionCandidates (decodeWith W t.memory).iv
        (decodeWith W t.memory).statement iv s₀, Collides p.1 p.2 := by
  obtain ⟨hd, hrel⟩ := guest_knowledge_of h input t hv
  exact decoded_binds hs₀ hrel.hasBytecodeShape hpub hd

/-- **Soundness, the existential form**: a valid execution of the guest on `input` gives an IV
and a statement of the input's digest of the guest's shape that a witness holds
(`NodeRelation`). -/
theorem guest_sound_of (h : SoundHyps W) (input : PublicInput) (t : Execution guestProgram)
    (hv : ValidExecution guestProgram input t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge_of h input t hv
  exact ⟨_, _, hd, hrel.hasBytecodeShape, _, hrel⟩

/-! ## With B1's witnesses -/

variable {piOf : Reader → Val → FrameMap → Protocol.Compile.Proof}

/-- **The guest's decoder, for the child proof `piOf`**: the IV and the statement off `main`'s
frame, the witness `B1.Main.decWitV` off `main`'s valuation, the memory and the memory's frame
map. -/
noncomputable def decodeV (piOf : Reader → Val → FrameMap → Protocol.Compile.Proof) :
    MemoryDecoder :=
  decodeWith fun σ rd V ↦ B1.Main.decWitV σ rd V piOf

/-- **What the theorems rest on, with B1's witnesses**: B2, and `verify_sub`'s statement with its
proof named by `piOf`. -/
theorem soundHyps_of_sub (hb2 : B2SoundL) (hv : B1.Main.SubSoundW bytecode piOf) :
    SoundHyps fun σ rd V ↦ B1.Main.decWitV σ rd V piOf :=
  ⟨hb2, B1.Main.main_sound_V_of_sub hv⟩

/-- **Soundness of the deployed guest, its witness named**, from B2 and `verify_sub`'s statement. -/
theorem guest_knowledge_V (hb2 : B2SoundL) (hv : B1.Main.SubSoundW bytecode piOf) :
    MemoryGuestKnowledge (decodeV piOf) :=
  guest_knowledge_of (soundHyps_of_sub hb2 hv)

/-- **What a consumer learns**, from B2 and `verify_sub`'s statement. -/
theorem decode_binds_V (hb2 : B2SoundL)
    (hv : B1.Main.SubSoundW bytecode piOf) {input : PublicInput} {t : Execution guestProgram}
    (hvt : ValidExecution guestProgram input t) {iv : Digest256} {s₀ : NodeStatement}
    (hs₀ : s₀.deferredClaim.HasBytecodeShape bytecode) (hpub : publicInputDigest input = statementDigest iv s₀) :
    ((decodeV piOf t.memory).iv = iv ∧ (decodeV piOf t.memory).statement = s₀) ∨
      ∃ p ∈ collisionCandidates (decodeV piOf t.memory).iv
        (decodeV piOf t.memory).statement iv s₀, Collides p.1 p.2 :=
  decode_binds_of (soundHyps_of_sub hb2 hv) hvt hs₀ hpub

end
end LeanVM.Guest.End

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
  ⟨fun L h16 h32 σ hexp h ↦ VerifySub.vsKnown_holds L h16 h32 σ hexp h, vsTabsKnown_proved⟩

/-- **`verify_sub`'s `dims_g[g^0]`** below `g^34`, an arm `verify_tables` dispatches on (B1-d's
`VerifySub.vsDimsKnown0_holds`). -/
theorem vsDimsKnown_proved : VsDimsKnown := fun L h16 h32 σ h ↦
  VerifySub.vsDimsKnown0_holds L h16 h32 σ h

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

variable {piOf : Reader → Val → FrameMap → Protocol.Compile.Proof}

end
end LeanVM.Guest.End

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Check LeanVM.Node
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Protocol LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

/-- The words of `main`'s certificate's cells at `fp = 1`, read with `rd` (`Check.valG`). -/
noncomputable def mainValWith (rd : Reader) : Val :=
  fun v ↦ Located.wordWith rd 1 ((certOf 1).locs.getD v.idx 0)

/-- **The guest's decoder**, by replay: through the sorted table of the memory's addresses
(`Extraction.Fast.powTable`, the extractor's), the IV and the statement off `main`'s frame, the
witness off `main`'s valuation, the memory and the replayed frame map (the frames the run entered
the functions that checked it at, indexed once, `Located.frameVFast`). -/
noncomputable def decode : MemoryDecoder := fun {κ} L ↦
  let memT := Extraction.Fast.powTable κ
  let rd := Located.readTable memT L
  let states := Located.statesTable memT (Extraction.Fast.powTable guestProgram.logSize) guestProgram L
    Located.replayFuel ⟨addressOfIndex 0, 1⟩
  let σ := mainValWith rd
  let V := Located.frameVFast (Located.preTest rd) states rd
  ⟨B1.Main.decIv σ, B1.Main.decStmt σ rd, B1.Main.decWitV σ rd V (VerifySub.vsBytesOf bytecode)⟩

/-- On a memory of fewer than `2^64` words, the decoder reads `main`'s frame and the memory as
`decodeV` does, with the replayed frame map. -/
theorem decode_eq {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    decode L = ⟨B1.Main.decIv (valG L 1 (certOf 1)),
      B1.Main.decStmt (valG L 1 (certOf 1)) L.read,
      B1.Main.decWitV (valG L 1 (certOf 1)) L.read (Located.replayFrameV L)
        (VerifySub.vsBytesOf bytecode)⟩ := by
  have hV : Located.frameVFast (Located.preTest L.read)
      (Located.statesIn (Extraction.powIndex κ) (Extraction.powIndex guestProgram.logSize) guestProgram L
        Located.replayFuel ⟨addressOfIndex 0, 1⟩) L.read = Located.replayFrameV L := by
    rw [Located.replayFrameV, Located.readIn_powIndex hκ, Located.frameVWith_eq_frameVFast]
  simp only [decode, Located.readTable_powTable hκ, Located.statesTable_eq hκ, hV]
  rfl

/-- **Soundness of the deployed guest, its witness named**: every valid execution of the guest on
a public input decodes, from its memory, to a statement of the input's digest under the decoded
IV and a witness holding it. -/
theorem guest_knowledge : MemoryGuestKnowledge decode := by
  intro input t hv
  have hκ : t.logMemorySize < 64 := by
    have := hv.1.2.1
    unfold maxLogMem at this
    omega
  show ExplainsPublicInput input (decode t.memory)
  rw [decode_eq hκ]
  obtain ⟨hb, h0, h1⟩ := mainBodyL_of (b2SoundL endPending_proved) hv
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩
  exact B1.Main.main_sound_V_of_sub (B1.VerifySub.verify_sub_sound_w bytecode) bytecode_length
    t.memory.read hm _ _
    (Located.unfoldsV_replay (b2SoundL endPending_proved) hv) (Located.rlg_le_rel t.memory) _ _
    h0 h1 hb

/-- **Every child's read is accepted**: on a valid execution of the guest, the deferring verifier's
typed run accepts what each child's `verify_sub` frame read (`VerifySub.vsPiOf` at the replayed
frame map), no scalar left. -/
theorem guest_children_typed {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < B1.Main.nKids (valG t.memory 1 (certOf 1))) :
    ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256) (st' : B1.TypedState),
      B1.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Compile.seedInput iv pi), [], none⟩,
          (VerifySub.vsPiOf t.memory.read (B1.Main.kidFrame t.memory.read
            (valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).scalars,
          (VerifySub.vsPiOf t.memory.read (B1.Main.kidFrame t.memory.read
            (valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
            (Located.replayFrameV t.memory)).openings, []⟩ = some (true, st') ∧
      st'.stream = [] := by
  obtain ⟨hb, -, -⟩ := mainBodyL_of (b2SoundL endPending_proved) hv
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩
  exact B1.Main.kids_of_sub_V
    (Q := fun rd σ V ↦ ∃ (claim : Verifier.BytecodeClaim) (pi iv : Digest256)
      (st' : B1.TypedState), B1.runTyped (m := Id) keccak256 keccakF1600
        (Verifier.deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (Compile.seedInput iv pi), [], none⟩, (VerifySub.vsPiOf rd σ V).scalars,
          (VerifySub.vsPiOf rd σ V).openings, []⟩ = some (true, st') ∧ st'.stream = [])
    (fun L hκ C V hU hLe σ rets hb hpre ↦
      B1.VerifySub.verify_sub_typed bytecode bytecode_length L hκ C V hU hLe σ rets hb hpre)
    t.memory.read hm _ _ (Located.unfoldsV_replay (b2SoundL endPending_proved) hv)
    (Located.rlg_le_rel t.memory) _ hb hc

/-- **What a consumer learns**: a valid execution of the guest on the digest of its statement
`s₀` under the IV `iv` (`s₀`'s deferred claim of the bytecode's shape: `bytecode`'s `23`
coordinates, which the outer verifier's check that it holds implies) decodes to
`iv` and `s₀`, or its memory and `s₀` give a Keccak-256 collision among the explicit
candidates. -/
theorem decode_binds {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t)
    {iv : Digest256} {s₀ : NodeStatement} (hs₀ : s₀.deferredClaim.HasBytecodeShape bytecode)
    (hpub : publicInputDigest input = statementDigest iv s₀) :
    ((decode t.memory).iv = iv ∧ (decode t.memory).statement = s₀) ∨
      ∃ p ∈ collisionCandidates (decode t.memory).iv (decode t.memory).statement iv s₀,
        Collides p.1 p.2 := by
  obtain ⟨hd, hrel⟩ := guest_knowledge input t hv
  exact Binding.decoded_binds hs₀ hrel.hasBytecodeShape hpub hd

/-- **Soundness, the existential form**: a valid execution of the guest on `input` gives an IV and
a statement of the input's digest, of the guest's shape, that a witness holds (`NodeRelation`). -/
theorem guest_sound (input : PublicInput) (t : Execution guestProgram)
    (hv : ValidExecution guestProgram input t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w := by
  obtain ⟨hd, hrel⟩ := guest_knowledge input t hv
  exact ⟨_, _, hd, hrel.hasBytecodeShape, _, hrel⟩

end
end LeanVM.Guest.End
