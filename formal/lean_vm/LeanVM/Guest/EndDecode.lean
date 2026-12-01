/-
  LeanVM.Guest.EndDecode

  The aggregation guest's decoder of memories, `decode`, which replays the run: its definition
  and its reading on a memory of fewer than `2^64` words, apart from the proofs of its soundness.
-/

module

public import LeanVM.Guest.Located.ReplayFast
public import LeanVM.Guest.B1.Main.SoundV
public import LeanVM.Guest.B1.VerifySub.Proof

/-!
# The guest's decoder

`decode` reads, off a memory `L`, through the sorted table of its `2^κ` addresses
(`Located.readTable`, `Extraction.Fast.powTable`, the extractor's binary search), the IV and the
statement from `main`'s frame (`fp = 1`, the words at `main`'s place codes, `mainValWith`) and the
witness `B1.Main.decWitV` off `main`'s valuation, the memory and the **replayed** frame map: the
run from `(g^0, 1)` stepped through the tables (`Located.statesTable`, the extractor's
`stepTable`), each call given the valuation by places of the first frame at which the run entered
its callee (the entries indexed once, `Located.frameVFast`), its self test passing there
(`Located.selfTest`) and its argument and return words the call's. It chooses nothing: it is
computed by the compiled decoder program (`Ram/Decoder/`).

`decode_eq`: on a memory of fewer than `2^64` words, `decode` reads `main`'s frame and the memory
directly, with the replayed frame map `Located.replayFrameV`. Its soundness is `End.guest_knowledge`
(`Guest/EndFinal.lean`); this module is apart so that the compiled decoder imports no proof of it.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Node LeanVM.Guest.B1

@[expose] public section

/-- The words of `main`'s place codes at `fp = 1`, read with `rd`. -/
noncomputable def mainValWith (rd : Reader) : Val :=
  fun v ↦ placeWith rd 1 (Sites.cellOf 1 v.idx)

/-- **The guest's decoder**, by replay: through the sorted table of the memory's addresses
(`Extraction.Fast.powTable`, the extractor's), the IV and the statement off `main`'s frame, the
witness off `main`'s valuation, the memory and the replayed frame map (the frames the run entered
the functions that checked it at, indexed once, `Located.frameVFast`). -/
noncomputable def decode {κ : ℕ} (L : MemoryImage κ) : Decoding :=
  let memT := Extraction.Fast.powTable κ
  let rd := Located.readTable memT L
  let states := Located.statesTable memT (Extraction.Fast.powTable guestProgram.logSize) guestProgram L
    Located.replayFuel ⟨addressOfIndex 0, 1⟩
  let σ := mainValWith rd
  ⟨B1.Main.decIv σ, B1.Main.decStmt σ rd,
    B1.Main.decWitV σ rd (Located.frameVFast (Located.selfTest rd) states rd) VerifySub.vsPiOf⟩

/-- On a memory of fewer than `2^64` words, the decoder reads `main`'s frame and the memory
directly, with the replayed frame map. -/
theorem decode_eq {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    decode L = ⟨B1.Main.decIv (mainValWith L.read), B1.Main.decStmt (mainValWith L.read) L.read,
      B1.Main.decWitV (mainValWith L.read) L.read (Located.replayFrameV L) VerifySub.vsPiOf⟩ := by
  have hV : Located.frameVFast (Located.selfTest L.read)
      (Located.statesIn (Extraction.powIndex κ) (Extraction.powIndex guestProgram.logSize) guestProgram L
        Located.replayFuel ⟨addressOfIndex 0, 1⟩) L.read = Located.replayFrameV L := by
    rw [Located.replayFrameV, Located.readIn_powIndex hκ, Located.frameVWith_eq_frameVFast]
  simp only [decode, Located.readTable_powTable hκ, Located.statesTable_eq hκ, hV]

end
end LeanVM.Guest.End
