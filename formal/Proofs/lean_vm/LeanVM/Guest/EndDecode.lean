/-
  LeanVM.Guest.EndDecode

  The aggregation guest's decoder `decode`, which replays the run and reads the witness off the
  frames it entered. Apart from its soundness (`Guest/EndFinal.lean`), so that the decoder's
  restatements (`Guest/Fast/`, `Guest/DecodeR/`) and the compiled decoder import no soundness proof
  of the verifier.
-/

module

public import LeanVM.Guest.Located.ReplayFast
public import LeanVM.Guest.B1.Main.SoundV
public import LeanVM.Guest.B1.VerifySub.Proof
public import LeanVM.Guest.B1.LeanPcs.Witness
public import LeanVM.Facts.Guest

/-!
# The guest's decoder

`decode` reads, off a memory `L`, through the sorted table of its `2^κ` addresses
(`Located.readTable`, `Extraction.Fast.powTable`, the extractor's binary search), the IV and the
statement from `main`'s frame (`fp = 1`, the words of `main`'s places there, read off the back
end's table of places, `mainValWith`) and the witness `B1.Main.decWitV` off `main`'s valuation, the
memory and the **replayed** frame map (`Located.frameVFast`): the run from `(g^0, 1)` stepped
through the tables (`Located.statesTable`), each call given the valuation by places of the first
frame at which the run entered its callee, its self test passing there (decided,
`Located.selfTest`) and its argument and return words the call's. So each leanXMSS and leanSPHINCS signature is read off the frames of its check,
the DA matrix off `da_verify`'s and its callees' frames, each child's proof off its `verify_sub`
frame and the memory (`VerifySub.vsBytesOf`), each raw leanPCS statement's claims and opening proofs
off its `verify_lean_pcs_statement` frame, its callees' and the memory (`B1.LeanPcs.leanPcsWitOf`), the
batching's hints off `aggregate_claims`' frame and the memory.
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **A decoder of memories**: from a memory, an IV, a statement and a witness. The statement's
decoder is a cost-machine program (`GuestKnowledgeSoundness`, `Security/GuestSoundness.lean`); this is
the proofs' form, which `Ram/End/Decoder.lean` relates to it. -/
abbrev MemoryDecoder : Type := ∀ {κ : ℕ}, MemoryImage κ → Decoding

end

end LeanVM.Node

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Node LeanVM.Guest.B1

@[expose] public section

attribute [local instance] lexOrd

/-- The words of `main`'s places at `fp = 1`, read with `rd` off the back end's table of places. -/
def mainValWith (rd : Reader) : Val :=
  fun v ↦ placeWith rd 1 ((DecoderTables.guestPlaces.getD 1 #[]).getD v.idx 0)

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
  ⟨B1.Main.decIv σ, B1.Main.decStmt σ rd,
    B1.Main.decWitV σ rd (Located.frameVFast (Located.selfTest rd) states rd) (VerifySub.vsBytesOf bytecode)
      B1.LeanPcs.leanPcsWitOf⟩

end
end LeanVM.Guest.End
