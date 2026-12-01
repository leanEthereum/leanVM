module

public import X86Bridge.EndGuestPins
public import X86Bridge.PinBatch

/-!
# The model's pins as its definition

`pinned hHost G D` is the node model whose `count`, `plan`, `sums`, `value`, `dcells`, `daDigest`, `digest`, `witX` and
`witS` are `formal/`'s functions (or the `New_call` arms' models, `witXc`, `witSc`), whose `batch` and `prove` are the
Rust models (`Node.ofModels`: `Deferred.aggregateDeferredClaims` over that count, `LeanVmCore.Prover.prove` over the
phase callees `D`), and whose other field (`witC`) is `G`'s. Each pin on
those fields (`CountOk`, `PlanOk`, `SumsPin`, `DcellsPin`, `DaPin`, the digest equation, `WitPin`) holds of it by
definition, `BatchPin` by `Pin.batchPin_ofModels` (`batchPin_pinned`). What ties the binary's callees to these
functions is the contract `X86Open` assumes, over the model.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.FvEntry LeanVM.Node
open X86.Pilot.NodeAggModel (Fns)
open X86.Pilot.NewCall0AdWit (witXc witSc)
open X86Bridge.BatchAD (vE)
open X86.Model.LeanVmCore.Prover (Deps)

/-- An element as a register: its high limb, then its low one. -/
def ofE (e : E) : X86.Model.V := X86.Model.pair (e.limb 1).toBitVec (e.limb 0).toBitVec

theorem vE_ofE (e : E) : vE (ofE e) = e := by
  unfold ofE
  rw [BatchAD.vE_pair]
  exact ofLimbs_limb e

theorem ofBitVec_map (l : List K) : (l.map (·.toBitVec)).map BF64.ofBitVec = l := by
  rw [List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-- **The node model with `formal/`'s functions** in the fields the pins name, the Rust models where they exist
(`ofModels`), and `G`'s in the others. -/
noncomputable def pinned (hHost : XHost) (G : Fns) (D : Deps) : Fns :=
  X86.Model.Aggregation.Node.ofModels D {
  count n := X86.Pilot.ADModel.ofW (addressOfIndex n).toBitVec
  daDigest := X86Bridge.Digest.daDigestM
  plan raw ch := if (X86.Pilot.PBModel.allOf raw ch).length < X86.Pilot.PBModel.umax then
    some (X86Bridge.Plan.regionOf (X86.Pilot.PBModel.plan raw ch)) else none
  sums tb pt := if pt.length = Nat.log2 tb.length then
    some ((Batch.bytecodeSums (tb.map BF64.ofBitVec).toArray (pt.map vE)).toList.map ofE) else none
  value pt s := some (ofE (Batch.claimFromSums (pt.map vE) (s.map vE).toArray).bytecodeValue)
  dcells d := d.1 ++ [d.2]
  digest := X86Bridge.Digest.sdV X86Bridge.Digest.daDigestM
  witC := G.witC
  witX := witXc
  witS := witSc
  batch := G.batch
  prove := G.prove }

theorem batchPin_pinned (hHost : XHost) (G : Fns) (D : Deps) : BatchPin (pinned hHost G D) :=
  Pin.batchPin_ofModels Pin.cntOk_cntF

theorem countOk_pinned (hHost : XHost) (G : Fns) (D : Deps) : X86Bridge.EndSpec.CountOk (pinned hHost G D) :=
  fun _ _ => rfl

theorem planOk_pinned (hHost : XHost) (G : Fns) (D : Deps) : X86Bridge.Plan.PlanOk (pinned hHost G D) := by
  intro raw ch h
  show (if _ then _ else _) = _
  simp only [h, ↓reduceIte]

theorem witPin_pinned (hHost : XHost) (G : Fns) (D : Deps) : WitPin hHost (pinned hHost G D) := ⟨rfl, rfl⟩

theorem dcellsPin_pinned (hHost : XHost) (G : Fns) (D : Deps) : DcellsPin (pinned hHost G D) := fun _ => rfl

theorem daPin_pinned (hHost : XHost) (G : Fns) (D : Deps) : X86Bridge.Digest.DaPin (pinned hHost G D) := rfl

theorem digest_pinned (hHost : XHost) (G : Fns) (D : Deps) :
    (pinned hHost G D).digest = X86Bridge.Digest.sdV (pinned hHost G D).daDigest := rfl

theorem sumsPin_pinned (hHost : XHost) (G : Fns) (D : Deps) (table : Array K) : SumsPin (pinned hHost G D) table :=
  fun pt hpt => by
  have hm : (table.toList.map (·.toBitVec)).map BF64.ofBitVec = table.toList := ofBitVec_map _
  have hs : ((Batch.bytecodeSums table (pt.map vE)).toList.map ofE).map vE =
      (Batch.bytecodeSums table (pt.map vE)).toList := by
    simp only [List.map_map, Function.comp_def, vE_ofE, List.map_id']
  have hsa : (((Batch.bytecodeSums table (pt.map vE)).toList.map ofE).map vE).toArray =
      Batch.bytecodeSums table (pt.map vE) := by
    rw [hs]
  refine ⟨(Batch.bytecodeSums table (pt.map vE)).toList.map ofE,
    ofE (Batch.claimFromSums (pt.map vE) (Batch.bytecodeSums table (pt.map vE))).bytecodeValue, ?_, ?_, hs,
    vE_ofE _⟩
  · simp only [pinned, X86.Model.Aggregation.Node.ofModels, List.length_map,
      Array.length_toList, hpt, ↓reduceIte, hm, Array.toArray_toList]
  · show some (ofE (Batch.claimFromSums (pt.map vE) (_ : List _).toArray).bytecodeValue) = _
    rw [hsa]

end X86Bridge.Wit

end
