module

import LeanVM.Guest.Fast.DiscreteLog
public import LeanVM.Guest.EndDecode
public import LeanVM.Guest.Fast.Main
public import LeanVM.Guest.Fast.LeanPcs
import LeanVM.Guest.Fast.XmssTablesCheck
import LeanVM.Guest.Fast.SphincsTablesCheck
import LeanVM.Guest.B1.Sig.XmssLinks5
import LeanVM.Guest.B1.Sig.SphincsEnd
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop4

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
callee's index and reads the frame through that function's place codes.

* `frameVFastN pre states rd j`: the same lookup at `canonIndex j`; `frameVFastN_eq`: it is
  `frameVFast` at `canonIndex j`, for every `j`.

Apart from `Fast/Decode.lean` (the deployed decoder through it), so that the compiled decoder
(`Ram/Decoder/`) imports no soundness proof.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1 LeanVM.Node
open LeanVM.Guest.Located LeanVM.Extraction.Fast

attribute [local instance] lexOrd

@[expose] public section

/-- **The replayed frame map, keyed by index** (`frameVFast`): the call of function
`canonIndex j` looked up in the entry table, its frame read through its place codes. -/
def frameVFastN (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) :
    NFrames :=
  let table := entryTable pre states rd
  fun j args rets ↦ match table.get? (callKey (canonIndex j) args rets) with
    | some fp => fun v ↦ placeWith rd fp ((DecoderTables.guestPlaces.getD (canonIndex j) #[]).getD v.idx 0)
    | none => fun _ ↦ 0

/-- **Through `canonIndex`, the replayed frame map is `frameVFast`.** -/
theorem frameVFastN_eq (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) (j : ℕ) :
    frameVFastN pre states rd j = frameVFast pre states rd (canonIndex j) := by
  rfl

end
end LeanVM.Guest.Fast

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Node
open LeanVM.Guest.Located LeanVM.Extraction.Fast

attribute [local instance] lexOrd

@[expose] public section

/-- **The layers' frames the reader reads are the check's** (`Sig.spLayersOf`), at the frame map
read through `canonIndex`. -/
theorem spSigOfA_layers (V : FrameMap) (τ : Val) :
    spSigOfA spTabs τ (fun l ↦ V (canonIndex (fn_idx% sp_layer)) (spLayerArgsA spTabs τ l)
        (spLayerRetsA spTabs τ l)) =
      Sig.spSigOf (Sig.sphMap.rho τ) (Sig.spLayersOf τ V) := by
  rw [spSigOfA_eq sphincs_maps_distinct.1 sphincs_maps_distinct.2 sphincsOwn_maps]
  refine spSigOf_congr _ fun l hl ↦ ?_
  rw [spLayerArgsA_eq sphincs_maps_distinct.1 sphincsOwn_maps τ hl,
    spLayerRetsA_eq sphincs_maps_distinct.1 sphincsOwn_maps τ hl, canon_sp_layer]
  rfl

/-- **The claim's pointer** the table holds is `main_loop4`'s `slot`, the check's `signer`. -/
theorem spSignerA_s3 (τ : Val) : spSignerA spTabs τ = τ (.n (val% «main_loop4» "slot")) := by
  unfold spSignerA spWordA
  rw [show spTabs.words.getD spSignerIdx 0 = val% «main_loop4» "slot" from by decide +kernel]

/-- **The witnesses are equal.** -/
theorem decWitN_eq (bytecode : List K) (σ : Val) (rd : Reader) (V : FrameMap) :
    decWitN bytecode σ rd (fun k ↦ V (canonIndex k)) VerifySub.cursorLen =
      decWitV σ rd V (VerifySub.vsBytesOf bytecode) LeanPcs.leanPcsWitOf := by
  simp only [decWitN, decWitV, decWitVX, kidBytesN, VerifySub.vsBytesOf,
    xmssClaimA_eq Sig.x_distinct xmssOwn_xMap,
    xmssSigOfA_eq Sig.x_distinct xmssOwn_xMap,
    spSignerA_s3, spSigOfA_layers, dvWitN_eq,
    vsPiOfN_eq, leanPcsWitOf_canon, canon_xmss, canon_main_loop4, canon_da_verify, canon_verify_sub,
    canon_aggregate_claims, canon_merge_lean_pcs_statements, witness_lists_canon.2.2.2.1]

/-- **The decoder reads the frames by index**, through the restated readers, the cursor's length
by any discrete logarithm `dl` (`discreteLog`, `Fast/DiscreteLog.lean`). -/
theorem decode_eq_numbered {dl : K → Option ℕ} (hdl : DiscreteLogSpec dl) {κ : ℕ}
    (L : MemoryImage κ) :
    End.decode L =
      let memT := Extraction.Fast.powTable κ
      let rdr := readTable memT L
      let states := statesTable memT (Extraction.Fast.powTable guestProgram.logSize) guestProgram L
        replayFuel ⟨addressOfIndex 0, 1⟩
      let Vn := frameVFastN (selfTest rdr) states rdr
      let σ := End.mainValWith rdr
      ⟨B1.Main.decIv σ, B1.Main.decStmt σ rdr, decWitN End.bytecode σ rdr Vn (cursorLenWith dl)⟩ := by
  have hV (pre : ℕ → K → Bool) (states : List (Registers K)) (rd : Reader) :
      frameVFastN pre states rd = fun j ↦ frameVFast pre states rd (canonIndex j) :=
    funext (frameVFastN_eq pre states rd)
  simp only [End.decode, hV, cursorLenWith_eq hdl, decWitN_eq]

end
end LeanVM.Guest.Fast
