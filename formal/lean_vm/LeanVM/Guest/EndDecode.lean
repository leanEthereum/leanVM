/-
  LeanVM.Guest.EndDecode

  The aggregation guest's decoder `decode`, which replays the run and reads the signature checks'
  hinted values off the `KECCAK` rows. Apart from its soundness (`Guest/EndFinal.lean`), so that the
  decoder's restatements (`Guest/Fast/`, `Guest/DecodeR/`) and the compiled decoder import no
  soundness proof of the verifier.
-/

module

public import LeanVM.Guest.Located.ReplayFast
public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.Fast.SphincsTables
public import LeanVM.Guest.Fast.DecoderPcs
public import LeanVM.Guest.B1.Main.SoundV
public import LeanVM.Guest.B1.VerifySub.Proof
public import LeanVM.Guest.LogicKeccak
public import LeanVM.Facts.Guest

/-!
# The guest's decoder

`decode P` reads, off a memory `L` and its `KECCAK` rows `R`, through the sorted table of its `2^κ`
addresses (`Located.readTable`, `Extraction.Fast.powTable`, the extractor's binary search), the IV
and the statement from `main`'s frame (`fp = 1`, the words of `main`'s certificate's cells,
`mainValWith`) and the witness `B1.Main.decWitV` off `main`'s valuation, the memory and the
**replayed** frame map (`Located.frameVFast`): the run from `(g^0, 1)` stepped through the tables
(`Located.statesTable`), each call given the valuation of the first frame at which the run entered
its callee, its precondition holding there (decided, `Located.preTest`) and its argument and return
cells holding the call's words. Each leanXMSS and leanSPHINCS check's hinted values are read off
the rows at the registers of its `KECCAK` instructions (at the positions `P`: `xvalsOf`, `svalsOf`)
and the frames the entry table gives.
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **A decoder of executions**: from a memory and its `KECCAK` rows, an IV, a statement and a
witness. The statement's decoder is a cost-machine program (`GuestKnowledgeSoundness`,
`Statement/LeanVmGuest.lean`); this is the proofs' form, which `Ram/End/Decoder.lean` relates to it. -/
abbrev MemoryDecoder : Type :=
  ∀ {κ : ℕ}, MemoryImage κ → List (Registers K × Vector UInt8 18) → Decoding

end

end LeanVM.Node

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Node LeanVM.Guest.B1

@[expose] public section

attribute [local instance] lexOrd

/-- The words of `main`'s certificate's cells at `fp = 1`, read with `rd` (`Check.valG`). -/
noncomputable def mainValWith (rd : Reader) : Val :=
  fun v ↦ Located.wordWith rd 1 ((certOf 1).locs.getD v.idx 0)

/-- **The reader of the rows `R`, the memory read by `read`**: `KeccakTable.tableReader`'s, its
read given. Its outputs are a function, computed only where read. -/
noncomputable def rowsReader (read : K → Option E) (R : KeccakRows) : Reader where
  read := read
  rows := min R.length (2 ^ 30)
  out p := (rowOuts guestProgram read 0 zeroState R).getD p zeroState

/-- **The positions of the signature checks' `KECCAK` instructions** in the guest's bytecode, by
slot (`Fast.xPcIdx`, `Fast.spPcIdx`): where the decoder reads their hinted values among the rows. -/
structure DecoderPcs where
  xmss : Array ℕ
  sphincs : Array ℕ

/-- **The deployed positions**, generated from the compiled code (`Fast/DecoderPcs.lean`). -/
def decoderPcs : DecoderPcs := ⟨Fast.xmssPcs, Fast.sphincsPcs⟩

/-- **leanXMSS's hinted values at a `main_loop2` call** on `args`: the rows at the frame `fp` gives
the call (`Fast.xValsA`). -/
def xvalsOf (P : DecoderPcs) (R : KeccakRows) (fp : ℕ → List E → List E → K) :
    Reader → FrameMap → List E → Sig.XSlot → List UInt8 :=
  fun _ V args ↦ Fast.xValsA Fast.xmssTabs P.xmss R (fp (fn_idx% main_loop2) args [])
    (V (fn_idx% main_loop2) args [])

/-- **leanSPHINCS's hinted values at a `main_loop3` call** on `args`: the rows at its frame and at
its `sp_layer` calls' frames (`Fast.spValsA`). -/
def svalsOf (P : DecoderPcs) (R : KeccakRows) (fp : ℕ → List E → List E → K) :
    Reader → FrameMap → List E → Sig.SpSlot → List UInt8 :=
  fun _ V args ↦
    let σ := V (fn_idx% main_loop3) args []
    Fast.spValsA Fast.spTabs P.sphincs R (fp (fn_idx% main_loop3) args [])
      (fun l ↦ fp (fn_idx% sp_layer) (Fast.spLayerArgsA Fast.spTabs σ l) (Fast.spLayerRetsA Fast.spTabs σ l))
      σ (fun l ↦ V (fn_idx% sp_layer) (Fast.spLayerArgsA Fast.spTabs σ l) (Fast.spLayerRetsA Fast.spTabs σ l))

/-- **The guest's decoder**, by replay, the signature checks' hinted values read at the positions
`P`: through the sorted table of the memory's addresses (`Extraction.Fast.powTable`, the
extractor's), the IV and the statement off `main`'s frame, the witness off `main`'s valuation, the
memory, the rows and the replayed frame map (the frames the run entered the functions that checked
it at, indexed once, `Located.frameVFast`), whose table gives the frames' pointers. -/
noncomputable def decode (P : DecoderPcs) : MemoryDecoder := fun {κ} L R ↦
  let memT := Extraction.Fast.powTable κ
  let rd := Located.readTable memT L
  let states := Located.statesTable memT (Extraction.Fast.powTable guestProgram.logSize) guestProgram L
    Located.replayFuel ⟨addressOfIndex 0, 1⟩
  let rdr := rowsReader rd R
  let table := Located.entryTable (Located.preTest rdr) states rdr
  let fp := fun f args rets ↦ (table.get? (Located.callKey f args rets)).getD 0
  let σ := mainValWith rdr
  let V := Located.frameVFast (Located.preTest rdr) states rdr
  ⟨B1.Main.decIv σ, B1.Main.decStmt σ rdr,
    B1.Main.decWitV (xvalsOf P R fp) (svalsOf P R fp) σ rdr V (VerifySub.vsBytesOf bytecode)⟩

end
end LeanVM.Guest.End
