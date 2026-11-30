/-
  Rv64mc.Table.KeccakP8P2n

  Wave 8's track P2n at the image (`liftProg Gen.fns`): `keccak::verify_layer` (function 138) computes
  `Model.verifyLayerRust` (`verifyLayerF`, `VerifyLayerW.FnTP`: the step below `2^63`, the claim's point not empty and
  its weights `1600` long, as `verify_keccak`'s claims are) and its windowed partial contract (`verifyLayerW`), over its
  callees' functional `Table` theorems. The static `&[None; 11]` the second `sumcheck` reads lies between the heap's
  end and `NEXT`'s address (`staticNones`, by `decide` from `NEXT`'s address and the heap's end); its `33` zero words
  are the data hypothesis `hz` (`DataRef.InData`, as every table of the static data). Open hypotheses: `keccak_f`'s
  constant tables, the carry-less multiplication table, the static data's tables named below, the allocator's two
  facts.

  ## Main results

  * `rodataNones`, `staticNones`, `verifyLayerF`, `verifyLayerW`
-/

import Rv64mc.Table.FieldP8P3
import Rv64mc.Table.KeccakP8P2i
import Rv64mc.Table.KeccakP8P2j
import Rv64mc.Table.KeccakT
import Rv64mc.Table.MultilinearP8P2l
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Table.TranscriptP8P3m
import Rv64mc.Table.TranscriptP8P2h
import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.TranscriptT
import Rv64mc.Table.Field
import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Keccak.VerifyLayerW.Total
import Rv64mc.Gen.Link.Verifier.Keccak
import Rv64mc.Gen.Link.Verifier.Bus

namespace Rv64mc.Table.KeccakP8P2n

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak Rv64mc.Proof.Transcript
open Rv64mc.Proof.Field

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
  (hz : DataRef.InData env [(Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d,
    Verifier.Keccak.VerifyLayer.d_c264_44b8aa4d_words)])
include hnext hend hz

omit hnext hend hz in
/-- **The three `&[None; n]` tables of `.rodata` are zero words**: `verify_layer`'s (`33` words, site 224),
    `verify_bus_balance`'s and `verify_keccak`'s (`12` words each, sites 288 and 450), what
    `VerifyLayerW.optionsAt_nones` asks of each. -/
theorem rodataNones :
    (33 ≤ Verifier.Keccak.VerifyLayer.d_c264_44b8aa4d_words.length ∧
      ∀ k < 33, Verifier.Keccak.VerifyLayer.d_c264_44b8aa4d_words.getD k 0 = 0#64) ∧
    (12 ≤ Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words.length ∧
      ∀ k < 12, Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words.getD k 0 = 0#64) ∧
    (12 ≤ Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words.length ∧
      ∀ k < 12, Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words.getD k 0 = 0#64) := by
  decide

/-- **The static `&[None; 11]` at the image**: between the heap's end and `NEXT`'s address, its words in the static
    data. -/
theorem staticNones : VerifyLayerW.StaticNones env Verifier.Keccak.VerifyLayer.link := by
  refine ⟨?_, hz⟩
  unfold Spec.Transcript.InStatic
  rw [hend, ← hnext]
  decide

variable (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
  (hpr : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
    Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
  (hfo : DataRef.InData env
    [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
      Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
  (hlc : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
    Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)])
  (hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
    Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
  (hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
    Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
  (hrho : LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
  (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
    Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)])
include hk hc hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic

/-- **`keccak::verify_layer` at the image** (function 138): the mirror's `verify_layer`. -/
theorem verifyLayerF :
    VerifyLayerW.FnTP env (liftProg fns) Idx.Verifier.Keccak.VerifyLayer Needs.Verifier.Keccak.VerifyLayer :=
  have hrc : VerifyLayerT.RcTab env Verifier.Keccak.VerifyLayer.link := by
    intro t ht k hk'
    rw [List.mem_singleton] at ht
    subst ht
    have e1 : Verifier.Keccak.VerifyLayer.link.d_c192_f8e6964a.hi + Verifier.Keccak.VerifyLayer.link.d_c192_f8e6964a.lo
        = Verifier.Hash.KeccakF.link.d_c192_f8e6964a.hi + Verifier.Hash.KeccakF.link.d_c192_f8e6964a.lo := by decide
    have e2 : Verifier.Keccak.VerifyLayer.d_c192_f8e6964a_words = Verifier.Hash.KeccakF.d_c192_f8e6964a_words := by
      decide
    simp only [e1, e2] at hk' ⊢
    exact hk _ List.mem_cons_self k hk'
  VerifyLayerW.totalP env _ _ _ Verifier.Keccak.VerifyLayer.tmpl_eq Verifier.Keccak.VerifyLayer.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (TranscriptT4.nextScalars env hk hnext hend) (TranscriptP8P2h.nextScalars env hk hnext hend)
    (FieldP8P3.eSumRangeF env hc hpr) (MultilinearP8P2l.eqKernelF env hc hdiv hnext hend)
    (RuntimeT.sliceIndexFail env) (RuntimeT.panicBoundsCheck env) (FieldP8P3.eSumRcBitsF env)
    (FieldT.eMul env hc) (TranscriptT7b.eSumCopiedSafe env) (Field.eSumCopied env)
    (TranscriptT.grindingBits env)
    (SumcheckRoundPolyW.gcF_of (TranscriptT3.grindCheck env hk) (TranscriptP8P2b.grindCheck env hk))
    (SumcheckW.smF_of (TranscriptT3.sample env hk) (TranscriptP8P2b.sample env hk))
    (KeccakP8P2i.instanceWeightsF env hc hemb hnext hend) (MultilinearT6e.polyEvalOwn env hc)
    (KeccakP8P2j.pointSomeF env hnext hend hfo) (TranscriptP8P3m.sumcheckF env hk hc hnext hend)
    (FieldP8P3.eSumLaneF env hc) (KeccakP8P2j.laneWeightsF env hc hlc) (KeccakP8P2j.nextWeightsF env hnext hend hc)
    (KeccakT.linearTranspose env hnext hend hpi hrhoD hrho hmagic) hrc
    (by
      rw [show Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.hi +
        Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.lo = Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.addr
        by decide]
      exact TranscriptT7b.eqFactorsStatic.2.2)
    (staticNones env hnext hend hz)

/-- `keccak::verify_layer`'s windowed partial contract at the image. -/
theorem verifyLayerW :
    VerifyLayerW.specWP env (liftProg fns) Idx.Verifier.Keccak.VerifyLayer Needs.Verifier.Keccak.VerifyLayer :=
  VerifyLayerW.ofTP (verifyLayerF env hnext hend hz hk hc hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic)

end Rv64mc.Table.KeccakP8P2n

/-- info: 'Rv64mc.Table.KeccakP8P2n.rodataNones' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2n.rodataNones

/-- info: 'Rv64mc.Table.KeccakP8P2n.staticNones' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2n.staticNones

/-- info: 'Rv64mc.Table.KeccakP8P2n.verifyLayerF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2n.verifyLayerF

/-- info: 'Rv64mc.Table.KeccakP8P2n.verifyLayerW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2n.verifyLayerW
