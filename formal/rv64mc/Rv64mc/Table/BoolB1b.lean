/-
  Rv64mc.Table.BoolB1b

  `MainSpecB`'s second contracts of wave 8's track B1b (the field and multilinear leaves) at the image
  (`liftProg Gen.fns`), each over every `env` with environment facts that do not read the heap's end, and each with
  its `within` corollary, `NEXT` kept (`HoldsT.within`, budget `0`: none of these allocates), what a caller's heap
  accounting reads:

  * `scaledMulB`, `scaledMulW`: `Scaled::mul` with no abort on a table of `1408` entries.
  * `scalerMulB`, `scalerMulSafeB`, `scalerMulSafeW`: `Scaler::mul` with no abort on a scaler `Scaler::new` left.
  * `dotB`, `dotW`, `dotSafeB`, `dotSafeW`, `dotSliceB`, `dotSliceW`: `dot` with no abort on slices of one length.
  * `eqEvalB`, `eqEvalW`, `eqEvalSafeB`, `eqEvalSafeW`: `eq_eval` with no abort on slices of one length.
  * `polyEvalW`, `indexMleW`, `paddingWeightW`, `ringPsiW`: their second total contracts (`*OwnT`) already have no
    stopping set; `NEXT` kept.
  * `eSumRcBitsB`, `eSumRcBitsW`, `eSumEmbedBitsB`, `eSumEmbedBitsW`, `eSumProjectB`, `eSumProjectW`: the
    `E::sum`s over a range (31, 30, 29) with no abort on a range within the table they index.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.MultilinearT
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Proof.Field.ScaledMulB
import Rv64mc.Proof.Multilinear.ScalerMulB
import Rv64mc.Proof.Multilinear.DotB
import Rv64mc.Proof.Multilinear.EqEvalB
import Rv64mc.Proof.Field.ESumRcBitsB
import Rv64mc.Proof.Field.ESumEmbedBitsB
import Rv64mc.Proof.Field.ESumProjectB
import Rv64mc.Gen.Link.Verifier.Field
import Rv64mc.Gen.Link.Verifier.Multilinear
import Rv64mc.Gen.Link.Verifier.RingSwitch

namespace Rv64mc.Table.BoolB1b

open MachineChecked.RiscV.Lift LeanVM.Parameters Rv64mc.Gen Rv64mc.Proof.Field Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Whir
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

variable (env : Env)

theorem scaledMulB :
    ScaledMulB.mulSpecB env (liftProg fns) Idx.Verifier.Field.Scaled.Mul Needs.Verifier.Field.Scaled.Mul :=
  ScaledMulB.total env _ _ _ Verifier.Field.Scaled.Mul.tmpl_eq Verifier.Field.Scaled.Mul.wf (by decide)
    (RuntimeT.panicBoundsCheck env)

theorem scaledMulW (tabs : List Model.Limbs) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.Scaled.Mul Needs.Verifier.Field.Scaled.Mul
      (ScaledMulB.MulPreB env tabs)
      (fun r m r' m' => Spec.Field.Scaled.MulPost tabs r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => ScaledMulB.MulPreB e tabs) (B := fun _ _ => 0) (scaledMulB env tabs)
    (fun hE => scaledMulB (env.lowerHeap hE) tabs)
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, h, _⟩, _⟩ hE => ScaledMulB.mulPreB_lower h hn (by omega)

theorem eSumRcBitsB :
    ESumRcBitsB.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 :=
  ESumRcBitsB.total env _ _ _ Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21.tmpl_eq
    Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21.wf
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

theorem eSumRcBitsW :
    HoldsT env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 (ESumRcBitsB.SumPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := ESumRcBitsB.SumPreB) (B := fun _ _ => 0) (eSumRcBitsB env)
    (fun hE => eSumRcBitsB (env.lowerHeap hE))
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, h, _⟩, _⟩ hE => ESumRcBitsB.preB_lower h hn (by omega)

theorem eSumEmbedBitsB :
    ESumEmbedBitsB.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea :=
  ESumEmbedBitsB.total env _ _ _ Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea.tmpl_eq
    Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea.wf
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

theorem eSumEmbedBitsW :
    HoldsT env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea (ESumEmbedBitsB.SumPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := ESumEmbedBitsB.SumPreB) (B := fun _ _ => 0) (eSumEmbedBitsB env)
    (fun hE => eSumEmbedBitsB (env.lowerHeap hE))
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, h, _⟩, _⟩ hE => ESumEmbedBitsB.preB_lower h hn (by omega)

theorem eSumProjectB (hd : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    ESumProjectB.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5 :=
  ESumProjectB.total env _ _ _ Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.tmpl_eq
    Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.wf hd
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

theorem eSumProjectW (hd : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5
      Needs.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5 (ESumProjectB.SumPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := ESumProjectB.SumPreB) (B := fun _ _ => 0) (eSumProjectB env hd)
    (fun hE => eSumProjectB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, h, _⟩, _⟩ hE => ESumProjectB.preB_lower h hn (by omega)

section
variable (hd : FieldT.ClmulTable env)
include hd

theorem scalerMulB :
    ScalerMulB.mulSpecB env (liftProg fns) Idx.Verifier.Multilinear.Scaler.Mul Needs.Verifier.Multilinear.Scaler.Mul :=
  ScalerMulB.total env _ _ _ Verifier.Multilinear.Scaler.Mul.tmpl_eq Verifier.Multilinear.Scaler.Mul.wf (by decide)
    (by decide) (scaledMulB env) (FieldT.eMul env hd)

theorem scalerMulSafeB :
    ScalerMulB.safeB env (liftProg fns) Idx.Verifier.Multilinear.Scaler.Mul Needs.Verifier.Multilinear.Scaler.Mul :=
  ScalerMulB.safe (scalerMulB env hd)

theorem scalerMulSafeW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Scaler.Mul Needs.Verifier.Multilinear.Scaler.Mul
      (ScalerMulB.SafePreB env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := ScalerMulB.SafePreB) (B := fun _ _ => 0) (scalerMulSafeB env hd)
    (fun hE => scalerMulSafeB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, h, _⟩, _⟩ hE => ScalerMulB.safePreB_lower h hn (by omega)

theorem dotB : DotB.specB env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot :=
  DotB.total env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide) (by decide)
    (FieldT.eMul env hd) (RuntimeT.assertFailedUsizeUsize env)

theorem dotW (xs ys : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot (DotB.PreB env xs ys)
      (fun r m r' m' => Spec.Multilinear.Dot.Post xs ys r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => DotB.PreB e xs ys) (B := fun _ _ => 0) (dotB env hd xs ys)
    (fun hE => dotB (env.lowerHeap hE) hd xs ys) fun _ _ _ _ _ h hE => DotB.preB_lower h (by omega)

theorem dotSafeB :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot (DotSafeT.PreS env)
      (fun _ _ _ _ => True) :=
  DotB.safeB (dotB env hd)

theorem dotSafeW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot (DotSafeT.PreS env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := DotSafeT.PreS) (B := fun _ _ => 0) (dotSafeB env hd)
    (fun hE => dotSafeB (env.lowerHeap hE) hd) fun _ _ _ _ _ h hE => DotB.preS_lower h (by omega)

theorem dotSliceB :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot (DotSliceSafeT.PreO env)
      (fun _ _ _ _ => True) :=
  DotB.sliceB env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide) (by decide)
    (FieldT.eMul env hd) (RuntimeT.assertFailedUsizeUsize env)

theorem dotSliceW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot (DotSliceSafeT.PreO env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := DotSliceSafeT.PreO) (B := fun _ _ => 0) (dotSliceB env hd)
    (fun hE => dotSliceB (env.lowerHeap hE) hd) fun _ _ _ _ _ h hE => DotB.preO_lower h (by omega)

theorem eqEvalB : EqEvalB.specB env (liftProg fns) Idx.Verifier.Multilinear.EqEval Needs.Verifier.Multilinear.EqEval :=
  EqEvalB.total env _ _ _ Verifier.Multilinear.EqEval.tmpl_eq Verifier.Multilinear.EqEval.wf (by decide) (by decide)
    (FieldT.eMul env hd) (RuntimeT.assertFailedUsizeUsize env)

theorem eqEvalW (xs ys : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.EqEval Needs.Verifier.Multilinear.EqEval
      (EqEvalB.PreB env xs ys)
      (fun r m r' m' => Spec.Multilinear.EqEval.Post xs ys r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => EqEvalB.PreB e xs ys) (B := fun _ _ => 0) (eqEvalB env hd xs ys)
    (fun hE => eqEvalB (env.lowerHeap hE) hd xs ys) fun _ _ _ _ _ h hE => EqEvalB.preB_lower h (by omega)

theorem eqEvalSafeB :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.EqEval Needs.Verifier.Multilinear.EqEval
      (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
        OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11) (fun _ _ _ _ => True) :=
  EqEvalB.safeB (eqEvalB env hd)

theorem eqEvalSafeW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.EqEval Needs.Verifier.Multilinear.EqEval
      (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
        OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e regs m => OwnSlice e m (regs .x2) (regs .x10) (regs .x11).toNat ∧
      OwnSlice e m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11) (B := fun _ _ => 0)
    (eqEvalSafeB env hd) (fun hE => eqEvalSafeB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ h hE => EqEvalB.safePre_lower h (by omega)

theorem polyEvalW (cs : List E) (pt : E) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.PolyEval Needs.Verifier.Multilinear.PolyEval
      (PolyEvalOwnT.PreT env cs pt)
      (fun r m r' m' => Spec.Multilinear.PolyEval.Post cs pt r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => PolyEvalOwnT.PreT e cs pt) (B := fun _ _ => 0)
    (MultilinearT6e.polyEvalOwn env hd cs pt) (fun hE => MultilinearT6e.polyEvalOwn (env.lowerHeap hE) hd cs pt)
    fun _ _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, ⟨h1, ho, h2⟩, _⟩, _⟩ hE =>
      ⟨h1, OwnSliceB.lower ho (by rw [ht]; omega) hn (by omega), h2⟩

theorem indexMleW (xs : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.IndexMle Needs.Verifier.Multilinear.IndexMle
      (IndexMleOwnT.PreT env xs)
      (fun r m r' m' => Spec.Multilinear.IndexMle.Post xs r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => IndexMleOwnT.PreT e xs) (B := fun _ _ => 0)
    (MultilinearT6e.indexMleOwn env hd xs) (fun hE => MultilinearT6e.indexMleOwn (env.lowerHeap hE) hd xs)
    fun _ _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, ⟨h1, ho⟩, _⟩, _⟩ hE =>
      ⟨h1, OwnSliceB.lower ho (by rw [ht]; omega) hn (by omega)⟩

theorem paddingWeightW (xs : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.PaddingWeight Needs.Verifier.Multilinear.PaddingWeight
      (PaddingWeightOwnT.PreT env xs)
      (fun r m r' m' => Spec.Multilinear.PaddingWeight.Post xs r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => PaddingWeightOwnT.PreT e xs) (B := fun _ _ => 0)
    (MultilinearT6e.paddingWeightOwn env hd xs) (fun hE => MultilinearT6e.paddingWeightOwn (env.lowerHeap hE) hd xs)
    fun _ _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, ⟨h1, ho⟩, _⟩, _⟩ hE =>
      ⟨h1, OwnSliceB.lower ho (by rw [ht]; omega) hn (by omega)⟩

theorem ringPsiW (v : E) (gs : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.RingSwitch.RingPsi Needs.Verifier.RingSwitch.RingPsi
      (RingPsiOwnT.PreT env v gs)
      (fun r m r' m' => Spec.Whir.RingPsi.Post v gs r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => RingPsiOwnT.PreT e v gs) (B := fun _ _ => 0)
    (MultilinearT6e.ringPsiOwn env hd v gs) (fun hE => MultilinearT6e.ringPsiOwn (env.lowerHeap hE) hd v gs)
    fun _ _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, ⟨h1, h2, h3, ho⟩, _⟩, _⟩ hE =>
      ⟨h1, h2, h3, OwnSliceB.lower ho (by rw [ht]; omega) hn (by omega)⟩

end

end Rv64mc.Table.BoolB1b

/-- info: 'Rv64mc.Table.BoolB1b.scaledMulB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.scaledMulB

/-- info: 'Rv64mc.Table.BoolB1b.scaledMulW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.scaledMulW

/-- info: 'Rv64mc.Table.BoolB1b.scalerMulB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.scalerMulB

/-- info: 'Rv64mc.Table.BoolB1b.scalerMulSafeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.scalerMulSafeB

/-- info: 'Rv64mc.Table.BoolB1b.scalerMulSafeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.scalerMulSafeW

/-- info: 'Rv64mc.Table.BoolB1b.dotB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.dotB

/-- info: 'Rv64mc.Table.BoolB1b.dotW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.dotW

/-- info: 'Rv64mc.Table.BoolB1b.dotSafeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.dotSafeB

/-- info: 'Rv64mc.Table.BoolB1b.dotSafeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.dotSafeW

/-- info: 'Rv64mc.Table.BoolB1b.dotSliceB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.dotSliceB

/-- info: 'Rv64mc.Table.BoolB1b.dotSliceW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.dotSliceW

/-- info: 'Rv64mc.Table.BoolB1b.eqEvalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eqEvalB

/-- info: 'Rv64mc.Table.BoolB1b.eqEvalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eqEvalW

/-- info: 'Rv64mc.Table.BoolB1b.eqEvalSafeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eqEvalSafeB

/-- info: 'Rv64mc.Table.BoolB1b.eqEvalSafeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eqEvalSafeW

/-- info: 'Rv64mc.Table.BoolB1b.polyEvalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.polyEvalW

/-- info: 'Rv64mc.Table.BoolB1b.indexMleW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.indexMleW

/-- info: 'Rv64mc.Table.BoolB1b.paddingWeightW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.paddingWeightW

/-- info: 'Rv64mc.Table.BoolB1b.ringPsiW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.ringPsiW

/-- info: 'Rv64mc.Table.BoolB1b.eSumRcBitsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eSumRcBitsB

/-- info: 'Rv64mc.Table.BoolB1b.eSumRcBitsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eSumRcBitsW

/-- info: 'Rv64mc.Table.BoolB1b.eSumEmbedBitsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eSumEmbedBitsB

/-- info: 'Rv64mc.Table.BoolB1b.eSumEmbedBitsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eSumEmbedBitsW

/-- info: 'Rv64mc.Table.BoolB1b.eSumProjectB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eSumProjectB

/-- info: 'Rv64mc.Table.BoolB1b.eSumProjectW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b.eSumProjectW
