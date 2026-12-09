module

import LeanVM.Guest.Fast.DiscreteLog
public import LeanVM.Guest.EndDecode
public import LeanVM.Guest.Fast.Main
import LeanVM.Guest.Fast.XmssTablesCheck
import LeanVM.Guest.B1.Sig.XmssLinks5
import LeanVM.Guest.Fast.SphincsTablesCheck

/-!
# The guest's decoder, its frames by index

`decode` (`Guest/EndFinal.lean`) reads `main`'s witness through the replayed frame map
`Located.frameVFast`, keyed by the callee's index: it looks the call up in the entry table and
reads the frame through that function's certificate.

* `frameVFastN pre states rd j` (below): the same lookup at `canonIndex j`;
* `decWitN_eq`: `main`'s witness off the restated readers, at the frame map read through
  `canonIndex`, is `decWitV`'s;
* `decode_eq_numbered`: the decoder is the one reading `decWitN` (`Fast/Main.lean`, the
  restated readers) through `frameVFastN`, the cursor's length by a discrete logarithm
  (`cursorLenWith dl`, `Fast/DiscreteLog.lean`).
-/

/-!
## The replayed frame map, keyed by index

`Located.frameVFast` (`Located/ReplayFast.lean`) looks a call up in the entry table at its
callee's index and reads the frame through that function's certificate.

* `frameVFastN pre states rd j`: the same lookup at `canonIndex j`; `frameVFastN_eq`: it is
  `frameVFast` at `canonIndex j`, for every `j`.

Apart from `Fast/Decode.lean` (the deployed decoder through it), so that the compiled decoder
(`Ram/Decoder/`) imports no soundness proof.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Node
open LeanVM.Guest.Located LeanVM.Extraction.Fast

attribute [local instance] lexOrd

@[expose] public section

/-- **The replayed frame map, keyed by index** (`frameVFast`): the call of function
`canonIndex j` looked up in the entry table, its frame read through `certOf`. -/
noncomputable def frameVFastN (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) :
    NFrames :=
  let table := entryTable pre states rd
  fun j args rets ↦ match table.get? (callKey (canonIndex j) args rets) with
    | some fp => fun v ↦ wordWith rd fp ((certOf (canonIndex j)).locs.getD v.idx 0)
    | none => fun _ ↦ 0

/-- **Through `canonIndex`, the replayed frame map is `frameVFast`.** -/
theorem frameVFastN_eq (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) (j : ℕ) :
    frameVFastN pre states rd j = frameVFast pre states rd (canonIndex j) := by
  rfl

end
end LeanVM.Guest.Fast

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Node
open LeanVM.Guest.Located LeanVM.Extraction.Fast

attribute [local instance] lexOrd

@[expose] public section

/-- **The witnesses are equal.** -/
theorem decWitN_eq (bytecode : List K) (xvals : Reader → FrameMap → List E → Sig.XSlot → List UInt8)
    (svals : Reader → FrameMap → List E → Sig.SpSlot → List UInt8) (σ : Val) (rd : Reader)
    (V : FrameMap) :
    decWitN bytecode (xvals rd V) (svals rd V) σ rd (fun k ↦ V (canonIndex k)) VerifySub.cursorLen =
      decWitV xvals svals σ rd V (VerifySub.vsBytesOf bytecode) := by
  simp only [decWitN, decWitV, decWitVX, kidBytesN, VerifySub.vsBytesOf,
    xCsA_eq Sig.x_distinct xmssOwn_xMap, xmssSigOfA_eq Sig.x_distinct xmssOwn_xMap,
    spCsA_eq sphincs_maps_distinct.1 sphincsOwn_maps,
    sphincsSigOfA_eq sphincs_maps_distinct.1 sphincsOwn_maps, dvWitN_eq,
    vsPiOfN_eq, canon_xmss, canon_main_loop3, canon_da_verify, canon_verify_sub, canon_aggregate_claims]

/-- **The decoder reads the frames by index**, through the restated readers, the frames' pointers
by index, the cursor's length by any discrete logarithm `dl` (`discreteLog`,
`Fast/DiscreteLog.lean`). -/
theorem decode_eq_numbered (P : End.DecoderPcs) {dl : K → Option ℕ} (hdl : DiscreteLogSpec dl)
    {κ : ℕ} (L : MemoryImage κ) (R : KeccakRows) :
    End.decode P L R =
      let memT := Extraction.Fast.powTable κ
      let rdr := End.rowsReader (readTable memT L) R
      let states := statesTable memT (Extraction.Fast.powTable guestProgram.logSize) guestProgram L
        replayFuel ⟨addressOfIndex 0, 1⟩
      let table := entryTable (preTest rdr) states rdr
      let fpn := fun j args rets ↦ (table.get? (callKey (canonIndex j) args rets)).getD 0
      let Vn := frameVFastN (preTest rdr) states rdr
      let σ := End.mainValWith rdr
      ⟨B1.Main.decIv σ, B1.Main.decStmt σ rdr,
        decWitN End.bytecode (xvN P.xmss R fpn Vn) (svN P.sphincs R fpn Vn) σ rdr Vn
          (cursorLenWith dl)⟩ := by
  have hV (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) :
      frameVFastN pre states rd = fun j ↦ frameVFast pre states rd (canonIndex j) :=
    funext (frameVFastN_eq pre states rd)
  simp only [End.decode, hV, cursorLenWith_eq hdl, decWitN, decWitV, decWitVX, kidBytesN,
    VerifySub.vsBytesOf, xCsA_eq Sig.x_distinct xmssOwn_xMap, xmssSigOfA_eq Sig.x_distinct xmssOwn_xMap,
    spCsA_eq sphincs_maps_distinct.1 sphincsOwn_maps,
    sphincsSigOfA_eq sphincs_maps_distinct.1 sphincsOwn_maps, dvWitN_eq, vsPiOfN_eq, xvN, svN,
    End.xvalsOf, End.svalsOf, canon_xmss, canon_main_loop3, canon_sp_layer, canon_da_verify,
    canon_verify_sub, canon_aggregate_claims]

end
end LeanVM.Guest.Fast
