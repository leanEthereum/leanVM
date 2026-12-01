/-
  Rv64mc.Table.MainP8P12

  `main` (function 7) functionally at the image (`liftProg Gen.fns`), on the headline's inputs (`MainSpecWR`), given
  `verify_execution`'s combined contract (`WalkC.specAlCWB`, track P11's statement). On an input of fewer than
  `maxInputWords` words that decodes, `MainWR.totalWR` with the combined parts of `Proof/MainWR/`, their callees by
  their no-abort `Table` theorems (as `Table.BoolB3h`), `verify_execution` by `BoolB3d.verifyExecutionB` joined with
  the hypothesis; on one that does not decode, `MainW.totalW` with `Proof/MainW/`'s parts, their callees by their total
  or functional `Table` theorems, and `MainWR.sFinWN`, which never calls `verify_execution`. Left as hypotheses:
  `walk`'s environment facts, and the combined contract of `verify_execution`. The decodable branch alone, with its
  no-abort and two-sided post (`a0 = 0` exactly where the Model accepts), is exported as `mainWRT`.

  ## Main results

  * `mainWRT`, `mainWR`
-/

import Rv64mc.Proof.MainWR.Total
import Rv64mc.Proof.MainWR.S14
import Rv64mc.Proof.MainWR.S28B
import Rv64mc.Proof.MainWR.S64
import Rv64mc.Proof.MainWR.SCp
import Rv64mc.Proof.MainWR.S93
import Rv64mc.Proof.MainWR.SPh
import Rv64mc.Proof.MainWR.SPa
import Rv64mc.Proof.MainWR.SLf
import Rv64mc.Proof.MainWR.SLe
import Rv64mc.Proof.MainWR.SSb
import Rv64mc.Proof.MainWR.SPs
import Rv64mc.Proof.MainWR.SPe
import Rv64mc.Proof.MainWR.SFin
import Rv64mc.Proof.MainWR.SFinN
import Rv64mc.Proof.MainW.Total
import Rv64mc.Proof.MainW.S14
import Rv64mc.Proof.MainW.S28B
import Rv64mc.Proof.MainW.S64
import Rv64mc.Proof.MainW.SCp
import Rv64mc.Proof.MainW.S93
import Rv64mc.Proof.MainW.SPh
import Rv64mc.Proof.MainW.SPa
import Rv64mc.Proof.MainW.SLf
import Rv64mc.Proof.MainW.SLe
import Rv64mc.Proof.MainW.SSb
import Rv64mc.Proof.MainW.SPs
import Rv64mc.Proof.MainW.SPe
import Rv64mc.Table.WalkT6
import Rv64mc.Table.BoolB3h

namespace Rv64mc.Table.MainP8P12

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64) (hlo : 0x78000000 ≤ env.staticLo.toNat)
include hnext hend hlo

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

/-- **`main` on a decodable input of fewer than `maxInputWords` words** at the image (function 7), given
    `verify_execution`'s combined contract: it returns, never aborts (no stopping set), with `a0` equal to `0` or `1`
    (`MainPostT`), and `a0 = 0` exactly where the input decodes and the Model accepts (`MainW.MainAcc`). -/
theorem mainWRT (hve : WalkC.specAlCWB env (liftProg fns) Idx.Verifier.VerifyExecution
      Needs.Verifier.VerifyExecution) (words : List Word) (hlen : words.length < maxInputWords)
    (hd : decodeInput words ≠ none) :
    HoldsT env (liftProg fns) Idx.Main Needs.Main (MainPre env words) (MainW.MainPostW words)
      (Stop := fun _ _ _ _ => False) := by
  have hveB := BoolB3d.verifyExecutionB env hnext hend hlo hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf
    hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst
  have hnb := BoolB1d4.bytecodeNewW env hnext hk
  have hnf := BytecodeP8P3o2.bytecodeNewF env hnext hend hk
  have hdgB := BoolB3a.inputDigestW env
  have htaB := BoolB1a2.tryAllocateInRv64W env hnext
  have hcpB := BoolB0.memcpyW env
  have hL := Main.wf
  have hp := Main.tmpl_eq
  exact MainWR.totalWR env _ _ Main.link hp (by decide) hend words hlen hd
    (MainWR.s14WR _ _ _ hp hL (by decide) (by decide) hnb hnf words)
    (MainWR.s28WR _ _ _ hp hL (by decide) (by decide) hdgB htaB words)
    (MainWR.s64WR _ _ _ hp (by decide) words) (MainWR.sCpWR _ _ _ hp (by decide) words)
    (MainWR.s93WR _ _ _ hp hL (by decide) htaB words) (MainWR.sPhWR _ _ _ hp hL (by decide) htaB words)
    (MainWR.sPaWR _ _ _ hp hL (by decide) htaB words) (MainWR.sLfWR _ _ _ hp (by decide) words)
    (MainWR.sLeWR _ _ _ hp hL (by decide) htaB words)
    (MainWR.sSbWR _ _ _ hp hL (by decide) (by decide) hdgB hcpB words)
    (MainWR.sPsWR _ _ _ hp (by decide) words) (MainWR.sPeWR _ _ _ hp (by decide) words)
    (MainWR.sFinWR _ _ _ hp hL (by decide) hveB hve words)

/-- **`main` keeps `MainSpecWR`** at the image (function 7), given `verify_execution`'s combined contract. -/
theorem mainWR (hve : WalkC.specAlCWB env (liftProg fns) Idx.Verifier.VerifyExecution
      Needs.Verifier.VerifyExecution) :
    MainSpecWR env (liftProg fns) Idx.Main Needs.Main := by
  have hveT := WalkT6.verifyExecution env hnext hend hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1
    hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst
  have hnf := BytecodeP8P3o2.bytecodeNewF env hnext hend hk
  have hdg := BoolB3a.inputDigestBS env
  have hta := AllocT.tryAllocateInRv64 env hnext hend
  have hhe := RuntimeT.handleError env
  have hha := RuntimeT.halt env
  have hcp := CopyUseT.memcpy env
  have hL := Main.wf
  have hp := Main.tmpl_eq
  refine MainWR.mainSpecWR_of (mainWRT env hnext hend hlo hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd
    hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst hve)
    fun words _ hnd => MainW.totalW env _ _ Main.link hp (by decide) hend words
      (MainW.s14W _ _ _ hp hL (by decide) hnf hha words)
      (MainW.s28W _ _ _ hp hL (by decide) (by decide) (by decide) hdg hta hha hhe words)
      (MainW.s64W _ _ _ hp hL (by decide) hha words) (MainW.sCpW _ _ _ hp hL (by decide) hha words)
      (MainW.s93W _ _ _ hp hL (by decide) (by decide) hta hhe words)
      (MainW.sPhW _ _ _ hp hL (by decide) (by decide) hta hhe hha words)
      (MainW.sPaW _ _ _ hp hL (by decide) hta hhe hha words) (MainW.sLfW _ _ _ hp (by decide) words)
      (MainW.sLeW _ _ _ hp hL (by decide) hta hhe hha words)
      (MainW.sSbW _ _ _ hp hL (by decide) (by decide) hdg hcp words)
      (MainW.sPsW _ _ _ hp (by decide) words) (MainW.sPeW _ _ _ hp (by decide) words)
      (MainWR.sFinWN _ _ _ hp hL (by decide) hveT hha words hnd)

end Rv64mc.Table.MainP8P12

/-- info: 'Rv64mc.Table.MainP8P12.mainWRT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MainP8P12.mainWRT

/-- info: 'Rv64mc.Table.MainP8P12.mainWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MainP8P12.mainWR
