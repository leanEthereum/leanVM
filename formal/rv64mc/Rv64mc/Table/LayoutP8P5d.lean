/-
  Rv64mc.Table.LayoutP8P5d

  Functional contracts at the image (wave 8, track P5, batch 4): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `termSelfF`, `termSelfW`: `Form::term` returns a `self` value for `add_scaled` (`AddScaledVals.SelfV`)
  * `constantSelfF`, `constantSelfW`, `colSelfF`, `colSelfW`, `prodSelfF`, `prodSelfW`: `constant`, `col`, `prod`
    return their `Model` forms as `self` values (`col`, `prod` given `clmul_low`'s constant)
  * `sumArr3F`, `sumArr3W`: `<Form>::sum::<[Form; 3]>` computes `Model.formSumRust` (given `clmul_low`'s constant)
  * `sumMapF`, `sumMapW`: the sum over the mapped triples computes `Model.formSumRust` of `SumMapF.mapF` (given
    `clmul_low`'s constant and the map's two tables)
-/

import Rv64mc.Table.LayoutT
import Rv64mc.Proof.Layout.ColF
import Rv64mc.Proof.Layout.ProdF
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Proof.Layout.SumArr3F
import Rv64mc.Proof.Layout.SumMapF
import Rv64mc.Table.FormT6e

namespace Rv64mc.Table.LayoutP8P5d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.ConstantT (SretWin)

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `Form::term` (function 167) returns a `self` value, total. -/
theorem termSelfF : TermF.specF env (liftProg fns) Idx.Verifier.Layout.Form.Term :=
  TermF.totalF env _ _ _ Verifier.Layout.Form.Term.tmpl_eq Verifier.Layout.Form.Term.wf
    (Table.RuntimeT.alloc env hnext hend) (Table.RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract.** -/
theorem termSelfW (ms : List Nat) (c : LeanVM.Parameters.E) (lo q : Word) (cap : Nat) (hidx : ∀ x ∈ ms, x < 2 ^ 64) :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.Form.Term Term.need
      (fun regs m => Term.Pre env ms c lo q cap regs m ∧ TermT.TermWin env regs m)
      (fun regs _ _ m' => SelfV env lo (regs .x10) m' [(ms, c)]) Term.Out :=
  (termSelfF env hnext hend ms c lo q cap hidx).holds_abort_code

/-- `constant` (function 162) returns `Model.constantRust value` as a `self` value, total. -/
theorem constantSelfF : ColF.constantSpecF env (liftProg fns) Idx.Verifier.Layout.Constant :=
  ColF.constantF (Table.LayoutT.constant env hnext hend)

/-- **Its windowed partial contract.** -/
theorem constantSelfW (value : LeanVM.Parameters.E) :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.Constant Constant.need
      (fun regs m => Constant.Pre env value regs m ∧ SretWin env regs m)
      (fun regs m _ m' => SelfV env (env.next m) (regs .x10) m' (Model.constantRust value).terms) Term.Out :=
  (constantSelfF env hnext hend value).holds_abort_code

/-- `col` (function 179) returns `Model.colRust` as a `self` value, total, given `clmul_low`'s constant. -/
theorem colSelfF (hd : FieldT.ClmulTable env) :
    ColF.colSpecF env (liftProg fns) Idx.Verifier.Layout.Col Needs.Verifier.Layout.Col :=
  ColF.colF env _ _ _ _ _ Verifier.Layout.Col.tmpl_eq Verifier.Layout.Col.wf (Table.RuntimeT.alloc env hnext hend)
    (Table.LayoutT.gpow env hd) (termSelfF env hnext hend) (Table.RuntimeT.panicNounwindFmt env) (by decide)
    (by decide)

/-- **Its windowed partial contract.** -/
theorem colSelfW (hd : FieldT.ClmulTable env) :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.Col Needs.Verifier.Layout.Col
      (fun regs m => Constant.ColPre env regs m ∧ SretWin env regs m)
      (fun regs m _ m' => SelfV env (env.next m) (regs .x10) m'
        (Model.colRust (regs .x11).toNat (regs .x12).toNat).terms) Term.Out :=
  (colSelfF env hnext hend hd).holds_abort_code

/-- `prod` (function 192) returns `Model.prodRust` as a `self` value, total, given `clmul_low`'s constant. -/
theorem prodSelfF (hd : FieldT.ClmulTable env) :
    ProdF.prodSpecF env (liftProg fns) Idx.Verifier.Layout.Prod Needs.Verifier.Layout.Prod :=
  ProdF.prodF env _ _ _ _ _ Verifier.Layout.Prod.tmpl_eq Verifier.Layout.Prod.wf (Table.RuntimeT.alloc env hnext hend)
    (Table.LayoutT.gpow env hd) (termSelfF env hnext hend) (Table.RuntimeT.panicNounwindFmt env) (by decide)
    (by decide)

/-- **Its windowed partial contract.** -/
theorem prodSelfW (hd : FieldT.ClmulTable env) :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.Prod Needs.Verifier.Layout.Prod
      (fun regs m => Constant.ColPre env regs m ∧ SretWin env regs m)
      (fun regs m _ m' => SelfV env (env.next m) (regs .x10) m'
        (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat).terms) Term.Out :=
  (prodSelfF env hnext hend hd).holds_abort_code

/-- `<Form>::sum::<[Form; 3]>` (function 204) computes `Model.formSumRust`, total, given `clmul_low`'s constant. -/
theorem sumArr3F (hd : FieldT.ClmulTable env) :
    SumArr3F.SpecF env (liftProg fns) Idx.Verifier.Layout.Form.SumArrFormN3 Needs.Verifier.Layout.Form.SumArrFormN3 :=
  SumArr3F.totalF env _ _ _ Verifier.Layout.Form.SumArrFormN3.tmpl_eq Verifier.Layout.Form.SumArrFormN3.wf
    (by decide) (Table.LayoutP8P5c.formAddF env hnext hend hd)

/-- **Its windowed partial contract.** -/
theorem sumArr3W (hd : FieldT.ClmulTable env) :
    SumArr3F.specW env (liftProg fns) Idx.Verifier.Layout.Form.SumArrFormN3 Needs.Verifier.Layout.Form.SumArrFormN3 :=
  SumArr3F.ofF (sumArr3F env hnext hend hd)

/-- The sum over `iter().map(|&(a, b, k)| prod(T0[a], T1[b], k))` (function 207) computes `Model.formSumRust` of
    the mapped triples, total, given `clmul_low`'s constant and its two tables in the static data. -/
theorem sumMapF (hd : FieldT.ClmulTable env)
    (hd0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)]) :
    SumMapF.SpecF env (liftProg fns) Idx.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64
      Needs.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 :=
  SumMapF.totalF env _ _ _ Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.tmpl_eq
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.wf hd0 hd1 (by decide) (by decide) (by decide)
    (Table.FormT6e.prodAl env hnext hend hd) (Table.LayoutP8P5c.formAddF env hnext hend hd)
    (Table.RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem sumMapW (hd : FieldT.ClmulTable env)
    (hd0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)]) :
    SumMapF.specW env (liftProg fns) Idx.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64
      Needs.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 :=
  SumMapF.ofF (sumMapF env hnext hend hd hd0 hd1)

end Rv64mc.Table.LayoutP8P5d

/-- info: 'Rv64mc.Table.LayoutP8P5d.termSelfF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.termSelfF

/-- info: 'Rv64mc.Table.LayoutP8P5d.termSelfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.termSelfW

/-- info: 'Rv64mc.Table.LayoutP8P5d.constantSelfF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.constantSelfF

/-- info: 'Rv64mc.Table.LayoutP8P5d.constantSelfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.constantSelfW

/-- info: 'Rv64mc.Table.LayoutP8P5d.colSelfF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.colSelfF

/-- info: 'Rv64mc.Table.LayoutP8P5d.colSelfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.colSelfW

/-- info: 'Rv64mc.Table.LayoutP8P5d.prodSelfF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.prodSelfF

/-- info: 'Rv64mc.Table.LayoutP8P5d.prodSelfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.prodSelfW

/-- info: 'Rv64mc.Table.LayoutP8P5d.sumArr3F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.sumArr3F

/-- info: 'Rv64mc.Table.LayoutP8P5d.sumArr3W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.sumArr3W

/-- info: 'Rv64mc.Table.LayoutP8P5d.sumMapF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.sumMapF

/-- info: 'Rv64mc.Table.LayoutP8P5d.sumMapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5d.sumMapW
