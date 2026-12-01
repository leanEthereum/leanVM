/-
  Rv64mc.Table.BoolB1b2

  Track B1b's allocating field and multilinear functions with no abort at the image (`liftProg Gen.fns`), over
  `from_elem::<E>`'s second contract (`FromElemStatedB.FromElemSpecB`, track B1a's), taken as the hypothesis `hfe`
  in the form B1a's `Table` theorem will have it: over every `env` whose `NEXT` is the allocator's. Each with its
  `within` corollary (`HoldsT.within`), its heap use:

  * `scaledNewB`, `scaledNewW`: `Scaled::new` under `Fits` of `scaledBudget`.
  * `scalerNewB`, `scalerNewW`: `Scaler::new` likewise.
  * `eqKernelB`, `eqKernelW`: `eq_kernel` under `Fits` of `eqBudget`.
  * `allocW`: `alloc` under `Fits` with its heap use (`BoolB0.allocB` and `HoldsT.within`).
  * `selectorPointB`, `selectorPointW`: `selector_point` under `Fits` of `spBudget`, over `Vec<E>::reserve`'s
    second contract (`ReserveB.ReserveSpecB`, track B1a's), the hypothesis `hres` in the same form as `hfe`;
    `reservePreB_lower`, its precondition at a lower heap end.
  * `eqAboveB`, `eqAboveW`: `Placement::eq_above` on a window within the point, under `Fits` of `eqAboveBudget`.
  * `multilinearEvalKB`, `multilinearEvalKW`: `multilinear_eval::<K>` under `Fits` of `mlkBudget`, over `hfe` and
    `hres`.
  * `multilinearEvalEB`, `multilinearEvalEW`: `multilinear_eval::<E>` under `Fits` of `mleBudget` (the latter under
    `PreBP`, the table and the point `Placed`), over `hfe` and `hres`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1b
import Rv64mc.Proof.Multilinear.EqKernelB
import Rv64mc.Proof.Multilinear.SelectorPointB
import Rv64mc.Proof.Multilinear.EqAboveB
import Rv64mc.Proof.Multilinear.MultilinearEvalEB
import Rv64mc.Table.BoolB0
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.BoolB1b2

open MachineChecked.RiscV.Lift LeanVM.Parameters Rv64mc.Gen Rv64mc.Proof.Field Rv64mc.Proof.Multilinear
open RiscvZkvm.Rv64
open Rv64mc.Proof.Runtime.FromElemStatedB (FromElemSpecB FromElemSpecBW FromElemPreB fromElemBudget)
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)

variable (env : Env)

section
variable
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hfe : ∀ e : Env, VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e.nextAddr →
    FromElemSpecB e (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hdiv hfe hnext

theorem scaledNewB :
    ScaledNewB.specB env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New :=
  ScaledNewB.total env _ _ _ Verifier.Field.Scaled.New.tmpl_eq Verifier.Field.Scaled.New.wf hdiv
    (needF := Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal) (by decide) (hfe env hnext)

theorem scaledNewW :
    HoldsT env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New (ScaledNewB.PreB env)
      (fun regs m r' m' => ScaledNewT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget)
      Spec.Field.Scaled.NewOut :=
  HoldsT.within (Pre := ScaledNewB.PreB) (B := fun _ _ => scaledBudget) (scaledNewB env hdiv hfe hnext)
    (fun hE => scaledNewB (env.lowerHeap hE) hdiv hfe hnext) fun _ _ _ _ _ h hE => ScaledNewB.preB_lower h hE

theorem scalerNewB :
    ScalerNewB.safeB env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New :=
  ScalerNewB.safe env _ _ _ Verifier.Multilinear.Scaler.New.tmpl_eq Verifier.Multilinear.Scaler.New.wf (by decide)
    (scaledNewB env hdiv hfe hnext)

theorem scalerNewW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New
      (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut :=
  HoldsT.within (Pre := ScalerNewB.PreB) (B := fun _ _ => scaledBudget) (scalerNewB env hdiv hfe hnext)
    (fun hE => scalerNewB (env.lowerHeap hE) hdiv hfe hnext) fun _ _ _ _ _ h hE => ScalerNewB.preB_lower h hE

omit hdiv in
/-- `from_elem::<E>` with its heap use. -/
theorem fromElemW :
    FromElemSpecBW env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal :=
  HoldsT.within (Pre := FromElemPreB) (B := fromElemBudget) (hfe env hnext)
    (fun hE => hfe (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => Proof.Runtime.FromElemStatedB.preB_lower h hE

theorem eqKernelB (hd : FieldT.ClmulTable env) :
    EqKernelB.specB env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  EqKernelB.total env _ _ _ Verifier.Multilinear.EqKernel.tmpl_eq Verifier.Multilinear.EqKernel.wf (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fromElemW env hfe hnext)
    (scalerNewW env hdiv hfe hnext) (BoolB1b.scalerMulSafeW env hd) (RuntimeT.sliceIndexFail env)
    (RuntimeT.panicFmt env) (RuntimeT.panicBoundsCheck env)

theorem eqKernelW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel
      (EqKernelB.PreB env)
      (fun regs m r' m' => EqKernelT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + EqKernelB.eqBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := EqKernelB.PreB) (B := EqKernelB.eqBudget) (eqKernelB env hdiv hfe hnext hd)
    (fun hE => eqKernelB (env.lowerHeap hE) hdiv hfe hnext hd) fun _ _ _ _ _ h hE => EqKernelB.preB_lower h hE

end

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem allocW :
    HoldsT env (liftProg fns) Idx.VerifierRv64.Bump.AsGlobalAlloc.Alloc Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc
      (fun regs m => Spec.Runtime.AllocPre regs m ∧ Fits env Proof.Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => Spec.Runtime.AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Proof.Runtime.AllocB.allocBudget regs m) :=
  HoldsT.within (Pre := fun e regs m => Spec.Runtime.AllocPre regs m ∧ Fits e Proof.Runtime.AllocB.allocBudget regs m)
    (B := Proof.Runtime.AllocB.allocBudget) (BoolB0.allocB env hnext) (fun hE => BoolB0.allocB (env.lowerHeap hE) hnext)
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, ⟨h1, hf⟩, _⟩, _⟩ hE => ⟨h1, by
      unfold Fits at hf ⊢
      rw [Env.lowerHeap_heapEnd (by omega)]
      exact Nat.le_of_eq hE⟩

omit hnext in
/-- `ReserveB.ReservePreB` at the heap end `NEXT + reserveBudget`: the header is the caller's, so `Placed`. -/
theorem reservePreB_lower {align size need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (Proof.Runtime.ReserveB.ReservePreB env align size) ret top regs m)
    (hE' : (env.next m).toNat + Proof.Runtime.ReserveB.reserveBudget size regs m = hE.toNat) :
    Proof.Runtime.ReserveB.ReservePreB (env.lowerHeap hE) align size regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hP, hV, hb, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  refine ⟨hP, Proof.Runtime.WinB.VecT.lower hV (OwnSliceB.placed_of_owned hP.1 hlim) hn (by omega), hb, ?_⟩
  show (env.next m).toNat + _ ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

variable (hres : ∀ e : Env, VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e.nextAddr →
    Proof.Runtime.ReserveB.ReserveSpecB e 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve Needs.Alloc.Vec.VecE.Reserve)
include hres

omit hnext in
theorem reserveW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    Proof.Runtime.ReserveB.ReserveSpecBW env 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve
      Needs.Alloc.Vec.VecE.Reserve :=
  HoldsT.within (Pre := fun e => Proof.Runtime.ReserveB.ReservePreB e 8 16)
    (B := Proof.Runtime.ReserveB.reserveBudget 16) (hres env hnext) (fun hE => hres (env.lowerHeap hE) hnext)
    fun _ _ _ _ _ h hE => reservePreB_lower env h hE

theorem selectorPointB :
    SelectorPointB.specB env (liftProg fns) Idx.Verifier.Multilinear.SelectorPoint
      Needs.Verifier.Multilinear.SelectorPoint :=
  SelectorPointB.total env _ _ Verifier.Multilinear.SelectorPoint.link Verifier.Multilinear.SelectorPoint.tmpl_eq
    Verifier.Multilinear.SelectorPoint.wf (by decide) (by decide) (by decide) (allocW env hnext)
    (reserveW env hres hnext) (RuntimeT.handleError env)

theorem selectorPointW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.SelectorPoint Needs.Verifier.Multilinear.SelectorPoint
      (SelectorPointB.PreB env)
      (fun regs m r' m' => SelectorPointT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SelectorPointB.spBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := SelectorPointB.PreB) (B := SelectorPointB.spBudget) (selectorPointB env hnext hres)
    (fun hE => selectorPointB (env.lowerHeap hE) hnext hres) fun _ _ _ _ _ h hE => SelectorPointB.preB_lower h hE

theorem eqAboveB (hd : FieldT.ClmulTable env) :
    EqAboveB.specB env (liftProg fns) Idx.Verifier.Multilinear.Placement.EqAbove
      Needs.Verifier.Multilinear.Placement.EqAbove :=
  EqAboveB.total env _ _ _ Verifier.Multilinear.Placement.EqAbove.tmpl_eq Verifier.Multilinear.Placement.EqAbove.wf
    (by decide) (by decide) (by decide) (selectorPointB env hnext hres) (BoolB1b.eqEvalB env hd)
    (RuntimeT.sliceIndexFail env)

theorem eqAboveW (hd : FieldT.ClmulTable env) (pt : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Placement.EqAbove Needs.Verifier.Multilinear.Placement.EqAbove
      (EqAboveB.PreB env pt)
      (fun regs m r' m' => Spec.Multilinear.EqAbove.Post pt regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + EqAboveB.eqAboveBudget regs m) :=
  HoldsT.within (Pre := fun e => EqAboveB.PreB e pt) (B := EqAboveB.eqAboveBudget) (eqAboveB env hnext hres hd pt)
    (fun hE => eqAboveB (env.lowerHeap hE) hnext hres hd pt) fun _ _ _ _ _ h hE => EqAboveB.preB_lower h hE

end

section
variable
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hfe : ∀ e : Env, VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e.nextAddr →
    FromElemSpecB e (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal)
  (hres : ∀ e : Env, VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e.nextAddr →
    Proof.Runtime.ReserveB.ReserveSpecB e 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve Needs.Alloc.Vec.VecE.Reserve)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env)
include hdiv hfe hres hnext hd

theorem multilinearEvalKB :
    MultilinearEvalKB.specB env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalK
      Needs.Verifier.Multilinear.MultilinearEvalK :=
  MultilinearEvalKB.total env _ _ _ Verifier.Multilinear.MultilinearEvalK.tmpl_eq
    Verifier.Multilinear.MultilinearEvalK.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (allocW env hnext) (reserveW env hres hnext) (scalerNewB env hdiv hfe hnext) (BoolB1b.scalerMulSafeB env hd)
    (RuntimeT.handleError env)

theorem multilinearEvalKW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalK Needs.Verifier.Multilinear.MultilinearEvalK
      (MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + MultilinearEvalKB.mlkBudget)
      (Spec.Whir.SretOut 24) :=
  HoldsT.within (Pre := MultilinearEvalKB.PreB) (B := fun _ _ => MultilinearEvalKB.mlkBudget)
    (multilinearEvalKB env hdiv hfe hres hnext hd)
    (fun hE => multilinearEvalKB (env.lowerHeap hE) hdiv hfe hres hnext hd)
    fun _ _ _ _ _ h hE => MultilinearEvalKB.preB_lower h hE

theorem multilinearEvalEB :
    MultilinearEvalEB.specB env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  MultilinearEvalEB.total env _ _ _ Verifier.Multilinear.MultilinearEvalE.tmpl_eq
    Verifier.Multilinear.MultilinearEvalE.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (allocW env hnext) (reserveW env hres hnext) (scalerNewW env hdiv hfe hnext) (BoolB1b.scalerMulSafeW env hd)
    (RuntimeT.panicBoundsCheck env) (RuntimeT.handleError env)

theorem multilinearEvalEW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE Needs.Verifier.Multilinear.MultilinearEvalE
      (MultilinearEvalEB.PreBP env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + MultilinearEvalEB.mleBudget regs m)
      (Spec.Whir.SretOut 24) :=
  HoldsT.within (Pre := MultilinearEvalEB.PreBP) (B := MultilinearEvalEB.mleBudget)
    (MultilinearEvalEB.totalP (multilinearEvalEB env hdiv hfe hres hnext hd))
    (fun hE => MultilinearEvalEB.totalP (multilinearEvalEB (env.lowerHeap hE) hdiv hfe hres hnext hd))
    fun _ _ _ _ _ h hE => MultilinearEvalEB.preB_lower h hE

end

end Rv64mc.Table.BoolB1b2

/-- info: 'Rv64mc.Table.BoolB1b2.scaledNewB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scaledNewB

/-- info: 'Rv64mc.Table.BoolB1b2.scaledNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scaledNewW

/-- info: 'Rv64mc.Table.BoolB1b2.scalerNewB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scalerNewB

/-- info: 'Rv64mc.Table.BoolB1b2.scalerNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scalerNewW

/-- info: 'Rv64mc.Table.BoolB1b2.fromElemW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.fromElemW

/-- info: 'Rv64mc.Table.BoolB1b2.eqKernelB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.eqKernelB

/-- info: 'Rv64mc.Table.BoolB1b2.eqKernelW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.eqKernelW

/-- info: 'Rv64mc.Table.BoolB1b2.allocW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.allocW

/-- info: 'Rv64mc.Table.BoolB1b2.reserveW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.reserveW

/-- info: 'Rv64mc.Table.BoolB1b2.selectorPointB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.selectorPointB

/-- info: 'Rv64mc.Table.BoolB1b2.selectorPointW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.selectorPointW

/-- info: 'Rv64mc.Table.BoolB1b2.eqAboveB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.eqAboveB

/-- info: 'Rv64mc.Table.BoolB1b2.eqAboveW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.eqAboveW

/-- info: 'Rv64mc.Table.BoolB1b2.multilinearEvalKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.multilinearEvalKB

/-- info: 'Rv64mc.Table.BoolB1b2.multilinearEvalKW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.multilinearEvalKW

/-- info: 'Rv64mc.Table.BoolB1b2.multilinearEvalEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.multilinearEvalEB

/-- info: 'Rv64mc.Table.BoolB1b2.multilinearEvalEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.multilinearEvalEW
