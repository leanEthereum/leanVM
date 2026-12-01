/-
  Rv64mc.Table.BoolB1e

  `MainSpecB`'s second contracts of wave 8's track B1e (the layout leaves) at the image (`liftProg Gen.fns`), each over
  every `env` with environment facts that do not read the heap's end, and each with its `within` corollary (its heap
  use, what a caller's heap accounting reads):

  * `nConstraintsB`, `nConstraintsW`, `countColumnsB`, `countColumnsW`, `countColumnsWinB`, `countColumnsWinW`:
    `Table::n_constraints` and `Table::count_columns` with no abort on an opcode below six; `NEXT` kept.
  * `keccakShapeB`, `keccakShapeW`: `keccak_shape` with no abort on at least six heights; `NEXT` kept.
  * `jumpConstraintsB`, `jumpConstraintsW`, `constraintsB`, `constraintsW`: `jump_constraints` and
    `Table::constraints` with no abort on at least fourteen columns (for the jump table), budget `39`.
  * `termB`, `termW`, `constantB`, `constantW`, `colB`, `colW`, `prodB`, `prodW`: the `Form` builders with no abort,
    budgets `47`, `47`, `62`, `70`; `gpowW`, `gpow`'s heap use (`NEXT` kept), which `col` and `prod` take.
  * `eSumFormB`, `eSumFormW`, `formEvaluateB`, `formEvaluateW`: `Form::evaluate` and its sum with no abort on
    monomial indices below the column's length, the form's value in the postcondition; `NEXT` kept.
  * `stackOffsetsB`, `stackOffsetsW`: `stack_offsets` with no abort, budget `8 n + 7`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.LayoutT
import Rv64mc.Table.BoolB1a
import Rv64mc.Table.BoolB1a2
import Rv64mc.Proof.Layout.TableB
import Rv64mc.Proof.Layout.KeccakShapeB
import Rv64mc.Proof.Layout.ConstraintsB
import Rv64mc.Proof.Layout.ConstantB
import Rv64mc.Proof.Layout.ColB
import Rv64mc.Proof.Layout.ProdB
import Rv64mc.Proof.Layout.FormEvaluateB
import Rv64mc.Proof.Multilinear.StackOffsetsB
import Rv64mc.Gen.Link.Verifier.Multilinear

namespace Rv64mc.Table.BoolB1e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

variable (env : Env)

theorem nConstraintsB (hd : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)]) :
    TableB.nConstraintsSpecB env (liftProg fns) Idx.Verifier.Layout.Table.NConstraints
      Needs.Verifier.Layout.Table.NConstraints :=
  TableB.nConstraints_total env _ _ _ Verifier.Layout.Table.NConstraints.tmpl_eq hd
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide)) Verifier.Layout.Table.NConstraints.wf

theorem nConstraintsW (hd : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)]) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Table.NConstraints Needs.Verifier.Layout.Table.NConstraints
      TableB.OpPre (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ => TableB.OpPre) (B := fun _ _ => 0) (nConstraintsB env hd)
    (fun hE => nConstraintsB (env.lowerHeap hE) hd) fun _ _ _ _ _ ⟨⟨_, _, _, _, h, _⟩, _⟩ _ => h

theorem countColumnsB (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1) :
    TableB.countColumnsSpecB env (liftProg fns) Idx.Verifier.Layout.Table.CountColumns
      Needs.Verifier.Layout.Table.CountColumns :=
  TableB.countColumns_total env _ _ _ Verifier.Layout.Table.CountColumns.tmpl_eq hin hd
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide)) Verifier.Layout.Table.CountColumns.wf

theorem countColumnsW (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Table.CountColumns Needs.Verifier.Layout.Table.CountColumns
      TableB.OpPre (fun r m r' m' => Spec.Layout.Table.CountColumnsPost env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ => TableB.OpPre) (B := fun _ _ => 0) (countColumnsB env hin hd)
    (fun hE => countColumnsB (env.lowerHeap hE) hin hd) fun _ _ _ _ _ ⟨⟨_, _, _, _, h, _⟩, _⟩ _ => h

theorem countColumnsWinB (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hcc : CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1) :
    TableB.countColumnsWinSpecB env (liftProg fns) Idx.Verifier.Layout.Table.CountColumns
      Needs.Verifier.Layout.Table.CountColumns :=
  TableB.countColumnsWin_total env _ _ _ Verifier.Layout.Table.CountColumns.tmpl_eq hin hd hcc
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide)) Verifier.Layout.Table.CountColumns.wf

theorem countColumnsWinW (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hcc : CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Table.CountColumns Needs.Verifier.Layout.Table.CountColumns
      TableB.OpPre (fun r m r' m' => (Spec.Layout.Table.CountColumnsPost env r m r' m' ∧
        CountColumnsWinT.SliceIn r m r' m') ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ => TableB.OpPre) (B := fun _ _ => 0) (countColumnsWinB env hin hd hcc)
    (fun hE => countColumnsWinB (env.lowerHeap hE) hin hd hcc) fun _ _ _ _ _ ⟨⟨_, _, _, _, h, _⟩, _⟩ _ => h

theorem keccakShapeB :
    KeccakShapeB.specB env (liftProg fns) Idx.Verifier.Layout.KeccakShape Needs.Verifier.Layout.KeccakShape :=
  KeccakShapeB.total env _ _ _ Verifier.Layout.KeccakShape.tmpl_eq Verifier.Layout.KeccakShape.wf
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

theorem keccakShapeW (hs : List Nat) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.KeccakShape Needs.Verifier.Layout.KeccakShape
      (KeccakShapeB.PreB env hs) (fun r m r' m' => Spec.Layout.KeccakShape.Post hs r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => KeccakShapeB.PreB e hs) (B := fun _ _ => 0) (keccakShapeB env hs)
    (fun hE => keccakShapeB (env.lowerHeap hE) hs)
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, h, _⟩, _⟩ hE => KeccakShapeB.preB_lower h hn (by omega)

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env)
include hnext

theorem jumpConstraintsB (hd : FieldT.ClmulTable env) :
    JumpConstraintsB.SpecB env (liftProg fns) Idx.Verifier.Layout.JumpConstraints
      Needs.Verifier.Layout.JumpConstraints :=
  JumpConstraintsB.total env _ _ Verifier.Layout.JumpConstraints.link Verifier.Layout.JumpConstraints.tmpl_eq
    Verifier.Layout.JumpConstraints.wf (by decide) (by decide) (by decide) (by decide)
    (BoolB0.allocB env hnext) (FieldT.eMul env hd) (RuntimeT.panicNounwindFmt env)
    (RuntimeT.panicBoundsCheck env)

theorem jumpConstraintsW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.JumpConstraints Needs.Verifier.Layout.JumpConstraints
      (JumpConstraintsB.PreB env) (fun regs m r' m' => JumpConstraintsT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + JumpConstraintsB.jcBudget regs m) Spec.Runtime.SretVecOut :=
  JumpConstraintsB.within (jumpConstraintsB env hnext hd) fun hE => jumpConstraintsB (env.lowerHeap hE) hnext hd

theorem constraintsB (hd : FieldT.ClmulTable env) :
    ConstraintsB.SpecB env (liftProg fns) Idx.Verifier.Layout.Table.Constraints
      Needs.Verifier.Layout.Table.Constraints :=
  ConstraintsB.total env _ _ Verifier.Layout.Table.Constraints.link Verifier.Layout.Table.Constraints.tmpl_eq
    Verifier.Layout.Table.Constraints.wf ((jumpConstraintsB env hnext hd).mono_need (by decide))

theorem constraintsW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Table.Constraints Needs.Verifier.Layout.Table.Constraints
      (ConstraintsB.PreB env) (fun regs m r' m' => ConstraintsT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + JumpConstraintsB.jcBudget regs m) Spec.Runtime.SretVecOut :=
  ConstraintsB.within (constraintsB env hnext hd) fun hE => constraintsB (env.lowerHeap hE) hnext hd

theorem termB : TermB.specB env (liftProg fns) Idx.Verifier.Layout.Form.Term :=
  TermB.total env _ _ _ Verifier.Layout.Form.Term.tmpl_eq Verifier.Layout.Form.Term.wf (BoolB0.allocB env hnext)
    (RuntimeT.panicNounwindFmt env)

theorem termW (ms : List Nat) (c : LeanVM.Parameters.E) (lo q : Word) (cap : Nat) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.Term Spec.Layout.Term.need (TermB.PreB env ms c lo q cap)
      (fun regs m r' m' => Spec.Layout.Term.Post env ms c lo regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + TermB.termBudget regs m) Spec.Layout.Term.Out :=
  TermB.within (termB env hnext) (fun hE => termB (env.lowerHeap hE) hnext) ms c lo q cap

theorem constantB : ConstantB.specB env (liftProg fns) Idx.Verifier.Layout.Constant :=
  ConstantB.total env _ _ _ Verifier.Layout.Constant.tmpl_eq Verifier.Layout.Constant.wf (termB env hnext)

theorem constantW (value : LeanVM.Parameters.E) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Constant Spec.Layout.Constant.need (ConstantB.PreB env value)
      (fun regs m r' m' => Spec.Layout.Constant.Post env (Model.constantRust value) regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + TermB.termBudget regs m) Spec.Layout.Term.Out :=
  ConstantB.within (constantB env hnext) (fun hE => constantB (env.lowerHeap hE) hnext) value

omit hnext in
theorem gpowW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Gpow Needs.Verifier.Layout.Gpow (fun _ _ => True)
      (fun regs m r' m' => Spec.Layout.Gpow.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (LayoutT.gpow env hd)
    (fun hE => LayoutT.gpow (env.lowerHeap hE) hd) fun _ _ _ _ _ _ _ => trivial

theorem colB (hd : FieldT.ClmulTable env) :
    ColB.colSpecB env (liftProg fns) Idx.Verifier.Layout.Col Needs.Verifier.Layout.Col :=
  ColB.total env _ _ _ _ _ Verifier.Layout.Col.tmpl_eq Verifier.Layout.Col.wf (BoolB1a.allocW env hnext)
    (gpowW env hd) (termB env hnext) (RuntimeT.panicNounwindFmt env) (by decide) (by decide)

theorem colW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Col Needs.Verifier.Layout.Col (ColB.ColPreB env)
      (fun regs m r' m' => Spec.Layout.Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat)
        regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + ColB.colBudget regs m) Spec.Layout.Term.Out :=
  ColB.within (colB env hnext hd) fun hE => colB (env.lowerHeap hE) hnext hd

theorem prodB (hd : FieldT.ClmulTable env) :
    ProdB.prodSpecB env (liftProg fns) Idx.Verifier.Layout.Prod Needs.Verifier.Layout.Prod :=
  ProdB.total env _ _ _ _ _ Verifier.Layout.Prod.tmpl_eq Verifier.Layout.Prod.wf (BoolB1a.allocW env hnext)
    (gpowW env hd) (termB env hnext) (RuntimeT.panicNounwindFmt env) (by decide) (by decide)

theorem prodW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Prod Needs.Verifier.Layout.Prod (ProdB.ProdPreB env)
      (fun regs m r' m' =>
        Spec.Layout.Constant.Post env (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat)
          regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + ProdB.prodBudget regs m) Spec.Layout.Term.Out :=
  ProdB.within (prodB env hnext hd) fun hE => prodB (env.lowerHeap hE) hnext hd

theorem stackOffsetsB :
    Proof.Multilinear.StackOffsetsB.SpecB env (liftProg fns) Idx.Verifier.Multilinear.StackOffsets
      Needs.Verifier.Multilinear.StackOffsets :=
  Proof.Multilinear.StackOffsetsB.total env _ _ Verifier.Multilinear.StackOffsets.link
    Verifier.Multilinear.StackOffsets.tmpl_eq Verifier.Multilinear.StackOffsets.wf (by decide) (by decide) (by decide)
    (BoolB1a2.tryAllocateInB env hnext) (RuntimeT.panicBoundsCheck env) (RuntimeT.handleError env)

theorem stackOffsetsW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.StackOffsets Needs.Verifier.Multilinear.StackOffsets
      (Proof.Multilinear.StackOffsetsB.PreB env) (fun regs m r' m' => CloneT.ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Proof.Multilinear.StackOffsetsB.soBudget regs m)
      (Spec.Whir.SretOut 32) :=
  Proof.Multilinear.StackOffsetsB.within (stackOffsetsB env hnext) fun hE => stackOffsetsB (env.lowerHeap hE) hnext

end

section
variable (hd : FieldT.ClmulTable env)
include hd

theorem eSumFormB : Proof.Field.ESumFormB.SumSpecB env (liftProg fns)
    Idx.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0
    Needs.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 :=
  Proof.Field.ESumFormB.total env _ _ _ Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0.tmpl_eq
    Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0.wf (by decide) (by decide)
    (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env)

theorem eSumFormW (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0
      Needs.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 (Proof.Field.ESumFormB.PreB env ts cs)
      (fun r m r' m' => Proof.Field.ESumFormW.PostF ts cs r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => Proof.Field.ESumFormB.PreB e ts cs) (B := fun _ _ => 0) (eSumFormB env hd ts cs)
    (fun hE => eSumFormB (env.lowerHeap hE) hd ts cs)
    fun _ _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, h, _⟩, _⟩ hE =>
      Proof.Field.ESumFormB.preB_lower h (by rw [ht]; omega) hn (by omega)

theorem formEvaluateB :
    FormEvaluateB.EvalB env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate Needs.Verifier.Layout.Form.Evaluate :=
  FormEvaluateB.total env _ _ _ Verifier.Layout.Form.Evaluate.tmpl_eq Verifier.Layout.Form.Evaluate.wf (by decide)
    (eSumFormB env hd)

theorem formEvaluateW (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate Needs.Verifier.Layout.Form.Evaluate
      (FormEvaluateB.PreB env ts cs) (fun r m r' m' => FormEvaluateW.PostF ts cs r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => FormEvaluateB.PreB e ts cs) (B := fun _ _ => 0) (formEvaluateB env hd ts cs)
    (fun hE => formEvaluateB (env.lowerHeap hE) hd ts cs)
    fun _ _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, h, _⟩, _⟩ hE => FormEvaluateB.preB_lower h (by rw [ht]; omega) hn (by omega)

end

end Rv64mc.Table.BoolB1e

/-- info: 'Rv64mc.Table.BoolB1e.nConstraintsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.nConstraintsB

/-- info: 'Rv64mc.Table.BoolB1e.nConstraintsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.nConstraintsW

/-- info: 'Rv64mc.Table.BoolB1e.countColumnsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.countColumnsB

/-- info: 'Rv64mc.Table.BoolB1e.countColumnsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.countColumnsW

/-- info: 'Rv64mc.Table.BoolB1e.countColumnsWinB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.countColumnsWinB

/-- info: 'Rv64mc.Table.BoolB1e.countColumnsWinW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.countColumnsWinW

/-- info: 'Rv64mc.Table.BoolB1e.keccakShapeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.keccakShapeB

/-- info: 'Rv64mc.Table.BoolB1e.keccakShapeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.keccakShapeW

/-- info: 'Rv64mc.Table.BoolB1e.jumpConstraintsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.jumpConstraintsB

/-- info: 'Rv64mc.Table.BoolB1e.jumpConstraintsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.jumpConstraintsW

/-- info: 'Rv64mc.Table.BoolB1e.constraintsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.constraintsB

/-- info: 'Rv64mc.Table.BoolB1e.constraintsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.constraintsW

/-- info: 'Rv64mc.Table.BoolB1e.termB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.termB

/-- info: 'Rv64mc.Table.BoolB1e.termW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.termW

/-- info: 'Rv64mc.Table.BoolB1e.constantB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.constantB

/-- info: 'Rv64mc.Table.BoolB1e.constantW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.constantW

/-- info: 'Rv64mc.Table.BoolB1e.gpowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.gpowW

/-- info: 'Rv64mc.Table.BoolB1e.colB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.colB

/-- info: 'Rv64mc.Table.BoolB1e.colW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.colW

/-- info: 'Rv64mc.Table.BoolB1e.prodB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.prodB

/-- info: 'Rv64mc.Table.BoolB1e.prodW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.prodW

/-- info: 'Rv64mc.Table.BoolB1e.stackOffsetsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.stackOffsetsB

/-- info: 'Rv64mc.Table.BoolB1e.stackOffsetsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.stackOffsetsW

/-- info: 'Rv64mc.Table.BoolB1e.eSumFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.eSumFormB

/-- info: 'Rv64mc.Table.BoolB1e.eSumFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.eSumFormW

/-- info: 'Rv64mc.Table.BoolB1e.formEvaluateB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.formEvaluateB

/-- info: 'Rv64mc.Table.BoolB1e.formEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e.formEvaluateW
