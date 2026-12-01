/-
  Rv64mc.Final.MainSpecTProof

  `MainSpecT` at the image (`mainSpecT_image`): `Table.MainT7.main`, `main`'s total contract at its own stack bound,
  raised to `Final`'s `need` (`HoldsT.mono_need`), at the image's environment `env`, whose two allocator facts hold by
  definition. Then `rv64_haltsSafely`: `HaltsSafely image` (`rv64_halts_of_main`) without `MainSpecT` as a
  hypothesis. Left as hypotheses: `walk`'s environment facts at `env` (the static data's words and tables,
  `Table.WalkT6`), each a fact about the image to be checked by evaluation.

  ## Main results

  * `mainSpecT_image`, `rv64_haltsSafely`
-/

import Rv64mc.Final.EndT
import Rv64mc.Table.MainT7

namespace Rv64mc

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Table

variable (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdata : DataRef.InData env (Layout.BuildLayoutT.tables Verifier.Layout.BuildLayout.link))
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hm0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hm1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
    (ha0 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
      Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
    (ha1 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
      Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
    (ha2 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
      Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
    (ha3 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)])
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
    (hck : DataRef.InData env [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
      Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
    (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hcd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hcc : Layout.CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)])
    (hpr : Field.ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link)
    (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
      Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
    (hlc : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
      Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)])
    (hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
      Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
    (hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
      Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
    (hrho : Keccak.LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
    (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
      Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)])
    (hq : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hmt : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
    (hst : DataRef.InData env (Whir.SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
include hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc
  hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst

/-- **`MainSpecT` at the image**, over `walk`'s environment facts. -/
theorem mainSpecT_image : MainSpecT env (liftProg fns) Start.link.main.idx need := fun words hlen =>
  HoldsT.mono_need (MainT7.main env rfl rfl hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3
    hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst words hlen) (by decide)

/-- **Every run of the image on an input of fewer than `2^16` words ends at a verdict**, over `walk`'s environment
    facts. -/
theorem rv64_haltsSafely : HaltsSafely image :=
  rv64_halts_of_main (mainSpecT_image hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv
    hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst)

end Rv64mc

/-- info: 'Rv64mc.mainSpecT_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.mainSpecT_image

/-- info: 'Rv64mc.rv64_haltsSafely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_haltsSafely
