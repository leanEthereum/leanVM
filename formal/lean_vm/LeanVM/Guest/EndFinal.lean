/-
  LeanVM.Guest.EndFinal

  The aggregation guest's soundness for the deployed bytecode, with nothing assumed: `MemoryGuestKnowledge`
  of the decoder `decode` (`Guest/EndDecode.lean`), which replays the run (`GuestKnowledgeSoundness` of
  `Statement/LeanVmGuest.lean` for a decoder of memories; `MemoryAggregateSound`, in the
  random-permutation model, is composed in `LeanVM/Guest/EndRpm.lean`).
-/

module

public import LeanVM.Guest.EndKnow
public import LeanVM.Guest.EndDecode
public import LeanVM.Guest.Located.Places
public import LeanVM.Guest.B1.VerifySub.Sound

/-!
# The guest's soundness

`decode` (`Guest/EndDecode.lean`) reads, off a memory, the IV and the statement from `main`'s frame
(`mainValWith`, the words at `main`'s place codes) and the witness off `main`'s valuation, the
memory and the replayed frame map. So each leanXMSS and leanSPHINCS signature is read off the frame
of its check, the DA matrix off `da_verify`'s and its callees' frames, each child's proof off its
`verify_sub` frame and the memory (`VerifySub.vsPiOf`: the stream words `verify_sub` reads, the
openings `open_stacked`'s queries hash), the batching's hints off `aggregate_claims`' frame and the
memory. That it runs no verifier, only the machine (whose `KECCAK` instruction checks
Keccak-f[1600]), is checked by a test alone, `tests/LeanVMTests/Guest/Vc.lean`, which follows every
definition it unfolds to.

* `guest_knowledge : MemoryGuestKnowledge decode`: every valid execution of the guest on a
  public input decodes to a statement of that input's digest under the decoded IV, and a witness
  holding it (`NodeRelation`). The back end locates every call of `main` at a frame the run entered
  (`World.Entered`), so the located relation unfolds along the replayed frame map
  (`Located.unfoldsV_replay`), and B1 applies to it.
* `aggregate_sound_outer : MemoryAggregateSound decode` (`EndRpm.lean`): in the
  random-permutation experiment, the verifier accepts a proof of the guest on the digest of a
  statement `s` under the deployed IV, `s` of the guest's shape, while no
  execution is extracted from the proof and the adversary's transcript, or the extracted one does
  not decode to the deployed IV, `s` and a witness holding it, nor give a Keccak-256 collision
  among `collisionCandidates`, with probability at most the bound of `KnowledgeSoundness`.
* `decode_binds`: a consumer whose statement `s₀` (its deferred claim of the bytecode's shape) has,
  under the IV `iv`, the public input's digest learns that the decoded IV and statement are `iv`
  and `s₀`, or holds an explicit Keccak-256 collision.

They rest on B2, the back end's correctness at the guest (`End.mainBodyL_of`, `End.globSpec`:
`Compiler.contracts` given `Compiled.guest_compiles`), the places decoded from the table
(`Located.placesAgree`), and B1 (`B1.Main.main_sound_V_of_sub` with
`VerifySub.verify_sub_sound_w`).
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Node
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Protocol LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

/-- **B2 at `main`, read off the table**: on a valid execution, `main`'s body under its row of the
table of places at `fp = 1`, its calls located, and the public input's cells. -/
theorem mainBodyP_of (hpa : Located.PlacesAgree) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    Stmt.HoldsList (Located.RLg t.memory) t.memory.read (mainValWith t.memory.read) Data.core0.body
      False (fun rs ↦ rs = []) ∧
    LoadHolds t.memory.read 1 0 (digestHalves (publicInputDigest input)).1 ∧
    LoadHolds t.memory.read 1 1 (digestHalves (publicInputDigest input)).2 := by
  obtain ⟨hb, h0, h1⟩ := mainBodyL_of hv
  have hagree := hpa 1 le_rfl (by decide) t.memory 1
  rw [coreOf_one] at hagree
  exact ⟨(B1.Sig.holdsList_congr _ (fun v hv => hagree v (List.mem_append_right _ hv)) _ _).mpr hb, h0, h1⟩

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
  obtain ⟨hb, h0, h1⟩ := mainBodyP_of Located.placesAgree hv
  have hm : MemOk t.memory.read :=
    ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩
  exact B1.Main.main_sound_V_of_sub (B1.VerifySub.verify_sub_sound_w bytecode) bytecode_length
    t.memory.read hm _ _
    (Located.unfoldsV_replay Located.placesAgree hv) (Located.rlg_le_rel t.memory) _ _
    h0 h1 hb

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
      ∃ p ∈ collisionCandidates (decode t.memory).iv (decode t.memory).statement iv s₀, Collides p.1 p.2 :=
  by
    obtain ⟨hd, hrel⟩ := guest_knowledge input t hv
    exact Binding.decoded_binds hs₀ hrel.hasBytecodeShape hpub hd

/-- **Soundness, the existential form**: a valid execution of the guest on `input` gives an IV and
a statement of the input's digest, of the guest's shape, that a witness holds (`NodeRelation`). -/
theorem guest_sound (input : PublicInput) (t : Execution guestProgram)
    (hv : ValidExecution guestProgram input t) :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w :=
  guest_sound_of (soundHyps_of_sub (B1.VerifySub.verify_sub_sound_w bytecode)) input t hv

end
end LeanVM.Guest.End
