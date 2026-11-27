/-
  Rv64mc.Table.FormT7a

  The `Form::sum` family at the image (`liftProg Gen.fns`): `<Form>::sum` over the mapped triples (`SumMapT`), over
  `prod`'s aligned contract and `add` (`FormT6e`), and over the flattened option (`SumFlatT`), over `memcpy` and
  `add`. Left as hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`), `clmul_low`'s constant
  (`FieldT.ClmulTable`, through `prod` and `add`), and the two tables the map reads (`DataRef.InData`).

  ## Main results

  * `sumMap`, `sumFlat`, `sumChain`
-/

import Rv64mc.Table.FormT6g
import Rv64mc.Proof.Layout.SumMapT
import Rv64mc.Proof.Layout.SumFlatT
import Rv64mc.Proof.Layout.SumChainT

namespace Rv64mc.Table.FormT7a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`<Form>::sum` over `iter().map(|&(a, b, k)| prod(T0[a], T1[b], k))` at the image** (function 207), given its
    two tables in the static data. -/
theorem sumMap (hd : FieldT.ClmulTable env)
    (hd0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)]) :
    SumMapT.SpecT env (liftProg fns) Idx.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64
      Needs.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 :=
  SumMapT.total env _ _ _ Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.tmpl_eq
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.wf hd0 hd1 (by decide) (by decide) (by decide)
    (FormT6e.prodAl env hnext hend hd) (FormT6e.formAdd env hnext hend hd) (RuntimeT.panicBoundsCheck env)

/-- **`<Form>::sum` over the flattened `Option<[Option<Form>; 3]>` at the image** (function 211). -/
theorem sumFlat (hd : FieldT.ClmulTable env) :
    SumFlatT.SpecT env (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 :=
  SumFlatT.total env _ _ _ Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.tmpl_eq
    Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.wf (needA := Needs.Verifier.Layout.Form.AsAdd.Add)
    (needM := Needs.Memcpy) (by decide) (by decide) (RuntimeT.memcpy env (MemT.memcpyT env))
    (FormT6e.formAdd env hnext hend hd)

/-- **`<Form>::sum` over the chained `array::IntoIter<Form, 3>` and `array::IntoIter<Form, 2>` at the image**
    (function 203). -/
theorem sumChain (hd : FieldT.ClmulTable env) :
    SumChainPartsT.SpecT env (liftProg fns) Idx.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      Needs.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 :=
  SumChainT.total env _ _ _ Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2.tmpl_eq
    Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2.wf (needA := Needs.Verifier.Layout.Form.AsAdd.Add)
    (needM := Needs.Memcpy) (by decide) (by decide) (RuntimeT.memcpy env (MemT.memcpyT env))
    (FormT6e.formAdd env hnext hend hd)
    (Rv64mc.Proof.Runtime.DropT.partialDropForm_total env _ _ _
      Core.Array.Iter.IterInner.SliceMaybeUninitForm.AsPartialDrop.PartialDrop.tmpl_eq 0)

end Rv64mc.Table.FormT7a

/-- info: 'Rv64mc.Table.FormT7a.sumMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FormT7a.sumMap

/-- info: 'Rv64mc.Table.FormT7a.sumFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FormT7a.sumFlat

/-- info: 'Rv64mc.Table.FormT7a.sumChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FormT7a.sumChain
