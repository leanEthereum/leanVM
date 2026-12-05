/-
  Rv64mcFaithful.ProofF.Walk.TotalImage

  **`verifier::walk` of the faithful image meets `WalkC`**: `total` (`Walk/Total.lean`) at the image's link
  (`tmpl_eq`, `wf`, `ALLOCATOR` and `ALLOCATOR_1` at `0xa0002008`), every frozen callee of `Callees` discharged by its
  image theorem at its generated stack need, which fits below `walk`'s frame (`0x620 + n ≤ 36272`).

  The two helpers no other track owns, the tables' fold (`FoldTablesC`) and the public claims' `Zip::next`
  (`ZipNextC`), enter `total_image_of` as hypotheses at their generated need `0`. `total_image` discharges them by
  `Walk/Helpers/Fold.lean`'s and `Walk/Helpers/ZipNext.lean`'s image theorems; the fold's `N_CONSTRAINTS` words are
  `hdN`, the same words `table_sumcheck` reads (`foldData`).

  ## Main results

  * `callees_image_of`: `Callees` at the image, given the two helpers
  * `total_image_of`: `WalkC` at the image, given the two helpers
  * `foldData`: the fold's data hypothesis from `hdN`
  * `total_image`: `WalkC` at the image, from environment facts only
-/

import Rv64mcFaithful.ProofF.Walk.Total
import Rv64mcFaithful.ProofF.Walk.Helpers.Fold
import Rv64mcFaithful.ProofF.Walk.Helpers.ZipNext
import Rv64mcFaithful.ProofF.Layout.BuildLayout.Total
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalImage
import Rv64mcFaithful.ProofF.Bus.TableSumcheck
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccakImage
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Image
import Rv64mcFaithful.ProofF.Whir.ReadOod.Image
import Rv64mcFaithful.ProofF.RingSwitch2.RingSwitchImage
import Rv64mcFaithful.ProofF.Hash.KeccakFImage
import Rv64mcFaithful.ProofF.Transcript.NextScalarsImage
import Rv64mcFaithful.ProofF.Transcript.GrindCheckImage
import Rv64mcFaithful.ProofF.Transcript.SampleImage
import Rv64mcFaithful.ProofF.Field.PowersImage
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaimsImage
import Rv64mcFaithful.ProofF.Runtime.FromElemE.FromElemEImage
import Rv64mcFaithful.ProofF.Runtime.CloneE.CloneEImage
import Rv64mcFaithful.ProofF.Runtime.BoxNewUninit.BoxNewUninitImage
import Rv64mcFaithful.ProofF.Runtime.DropGlueRingWeight.DropGlueRingWeightImage
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mcFaithful.ProofF.Drop.DropGlueBusImage
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormImage
import Rv64mcFaithful.ProofF.Drop.DropGlueLayoutImage
import Rv64mcFaithful.ProofF.Drop.DropGlueVecPairsImage
import Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaimsImage
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Mem.Memset
import Rv64mc.GenF.Link.Verifier

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Walk.Helpers (ZipNextC FoldTablesC)
open GenF.Verifier.Layout.BuildLayout (d_c8_14ca7de5_words d_c69_18e75470_words d_c96_da3654e1_words
  d_c48_a47cc263_words d_c32_26fb1651_words d_c32_20f51232_words d_c32_f1efd351_words d_c216_55964384_words)

/-- **The callees of the faithful image at their contracts**, each at its generated need, within `walk`'s frame at
every `need` from `walk`'s generated one, given the tables' fold and the public claims' `Zip::next` at the image. The
environment facts are the callees' image theorems' (see `total_image_of`). -/
theorem callees_image_of (env : EnvH) (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hda : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) (hT : TablesData env)
    (dDB : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c8_14ca7de5.addr d_c8_14ca7de5_words)
    (dDT : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c69_18e75470.addr d_c69_18e75470_words)
    (dCC : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c96_da3654e1.addr
      (d_c96_da3654e1_words GenF.Verifier.Layout.BuildLayout.link))
    (dW : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c48_a47cc263.addr d_c48_a47cc263_words)
    (dC0 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_26fb1651.addr d_c32_26fb1651_words)
    (dC3 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_20f51232.addr d_c32_20f51232_words)
    (dC4 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_f1efd351.addr d_c32_f1efd351_words)
    (dC5 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c216_55964384.addr d_c216_55964384_words)
    (hd16 : DataWords env 0xa0000420#64 GenF.Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)
    (hd96 : DataWords env 0xa00012b8#64 GenF.Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)
    (hdN : DataWords env 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words)
    (hlt : Keccak.LinearTranspose.LtData env) (hVD : Keccak.VerifyLayer.VlData env)
    (htabS : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), Whir.SampleQueries.tabW[k]) ∈ env.data)
    (htabM : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), Transcript.Merkle.tabW[k]) ∈ env.data)
    (hcfg : ∀ q ∈ Whir.DeriveConfig.data, q ∈ env.data)
    (hfold : FoldTablesC env (liftProg GenF.fns)
      GenF.Idx.Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa 0)
    (hnext : ZipNextC env (liftProg GenF.fns)
      GenF.Idx.Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next 0)
    {need : Nat} (hn : GenF.Needs.Verifier.Walk ≤ need) :
    Callees env (liftProg GenF.fns) GenF.Verifier.Walk.link need := by
  unfold GenF.Needs.Verifier.Walk at hn
  have hd5 : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data := hT.2.2.2.2.2.2.2.2.2
  have dC2 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c16_493630ab.addr
      GenF.Verifier.Layout.BuildLayout.d_c16_493630ab_words := hT.2.2.2.2.2.2.2.1
  have hmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data := dDB 0 (by decide)
  obtain ⟨-, -, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  obtain ⟨-, -, -, -, -, -, hGC, hGG, hR⟩ := hG 224 le_rfl
  have hcpy := Mem.Closure.memcpy_image env (need := 16) le_rfl
  exact
    { aff := Alloc.AllocateFirstFit.total_image env
      dealloc := ⟨80, Alloc.Deallocate.total_image env le_rfl, by omega⟩
      reserve := ⟨224, hR, by omega⟩
      growCC := ⟨224, hGC, by omega⟩
      growGC := ⟨224, hGG, by omega⟩
      memcpy := ⟨16, hcpy, by omega⟩
      memset := ⟨0, Mem.Memset.memset_image env 0, by omega⟩
      keccakF := ⟨656, Hash.KeccakF.keccakF_image hdata hsl hcpy (Mem.Memset.memset_image env 0) le_rfl, by omega⟩
      nextScalars := ⟨1040, Transcript.NextScalars.total_image hae hdata hsl le_rfl, by omega⟩
      buildLayout := ⟨3648, Layout.BuildLayout.total_image env hae dDB dDT dCC dW dC0 dC2 dC3 dC4 dC5 hT hdata hsl
        hd8 hda le_rfl, by omega⟩
      readOod := ⟨1024, Whir.ReadOod.total_image hae hdata hsl le_rfl, by omega⟩
      vbb := ⟨2864, Bus.VerifyBusBalance.total_image env hae hdata hsl hd8 hd5 hda hd16 hd96 le_rfl, by omega⟩
      fold := ⟨0, hfold, by omega⟩
      grind := ⟨928, Transcript.GrindCheck.grindCheck_image hdata hsl le_rfl, by omega⟩
      sample := ⟨896, Transcript.Sample.sample_image hdata hsl le_rfl, by omega⟩
      powers := ⟨384, Field.Powers.total_image env hae hd8 le_rfl, by omega⟩
      dot := ⟨288, Multilinear.Dot.total_image env hd8 le_rfl, by omega⟩
      ts := ⟨1952, Bus.TableSumcheck.total_image env hae hdata hsl hd8 hd5 dW hdN le_rfl, by omega⟩
      fromElem := ⟨80, Runtime.FromElemE.total_image env hae le_rfl, by omega⟩
      next := ⟨0, hnext, by omega⟩
      clone := ⟨96, Runtime.CloneE.total_image env hae le_rfl, by omega⟩
      mleK := ⟨240, Multilinear.MultilinearEvalK.total_image env hd8 le_rfl, by omega⟩
      vk := ⟨34704, Keccak.VerifyKeccak.total_image env hae hd8 hlt hdata hsl hVD hd96 le_rfl, by omega⟩
      ring := ⟨1584, RingSwitch2.total_image hae hdata hsl hd8 hda le_rfl, by omega⟩
      box := ⟨48, Runtime.BoxNewUninit.total_image env hae le_rfl, by omega⟩
      extend := ⟨592, Multilinear.ExtendClaims.closed_image env hae le_rfl, by omega⟩
      vso := ⟨2432, Whir.StackedOpening.total_image hae hdata hsl hd8 hmul htabS htabM hcfg hd5 hda le_rfl,
        by omega⟩
      dropCC := ⟨144, Drop.Bus.columnClaims_image env hae le_rfl, by omega⟩
      dropVVF := ⟨128 + 80, Drop.VecVecForm.total_image env hae, by omega⟩
      dropLay := ⟨272, Drop.VecVecForm.layout_total_image env hae le_rfl, by omega⟩
      dropRW := ⟨112, Runtime.DropGlueRingWeight.total_image env hae le_rfl, by omega⟩
      dropEvs := ⟨144, Drop.VecPairs.contract_image env hae le_rfl, by omega⟩
      dropSC := ⟨160, Drop.StackClaims.contract_image env hae le_rfl, by omega⟩
      sliceIndexFail := Runtime.Panics.sliceIndexFail_image env 0
      panicFmt := Alloc.Halt.panic_fmt_image env 0
      panicBoundsCheck := Runtime.Panics.panicBoundsCheck_image env 0
      halt := Alloc.Halt.halt_image env }

/-- **`walk` of the faithful image meets `WalkC`**, for every `need` at least its generated need, from environment
facts and the two helpers' image contracts. The hypotheses, by where they come from:

* `hae`: the image's allocator (every allocating callee).
* `hdata` (`KeccakFData`), `hsl` (an 8-aligned stack limit): `keccak_f` and every transcript callee.
* `hd8` (the class mask `0x8888…`, `ClassMaskData`), `hda` (`pow`'s mask `0xaaaa…`, `MaskAData`): the field
  arithmetic of `build_layout`, `verify_bus_balance`, `powers`, `dot`, `table_sumcheck`, `multilinear_eval::<K>`,
  `verify_keccak`, `ring_switch`, `verify_stacked_opening`.
* `hT` (`TablesData`): `build_layout`'s `tables`; it also holds the `Option` niche bound `0x0555…`
  (`verify_bus_balance`, `table_sumcheck`, `verify_stacked_opening`) and `flushes_arith`'s array `d_c16_493630ab`
  (`build_layout`).
* `dDB` to `dC5`: `build_layout`'s constant arrays (`Layout.BuildLayout.total_image`); `dDB` is also
  `verify_stacked_opening`'s de Bruijn multiplier, `dW` (`TABLE_WIDTHS`) also `table_sumcheck`'s.
* `hd16`, `hd96`: `verify_bus_balance`'s count weights and zero block; `hd96` is also `verify_keccak`'s.
* `hdN`: `N_CONSTRAINTS` (`d_c48_401b839e`), `table_sumcheck`'s; the tables' fold reads the same words.
* `hlt` (`LtData`), `hVD` (`VlData`): `verify_keccak`'s `linear_transpose` and `verify_layer`.
* `htabS`, `htabM`, `hcfg`: `verify_stacked_opening`'s `sample_queries` and Merkle tables and `WHIR_QUERIES`.
* `hfold`, `hnext`: the tables' fold and the public claims' `Zip::next` at the image (`Walk/Helpers`). -/
theorem total_image_of (env : EnvH) (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hda : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) (hT : TablesData env)
    (dDB : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c8_14ca7de5.addr d_c8_14ca7de5_words)
    (dDT : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c69_18e75470.addr d_c69_18e75470_words)
    (dCC : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c96_da3654e1.addr
      (d_c96_da3654e1_words GenF.Verifier.Layout.BuildLayout.link))
    (dW : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c48_a47cc263.addr d_c48_a47cc263_words)
    (dC0 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_26fb1651.addr d_c32_26fb1651_words)
    (dC3 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_20f51232.addr d_c32_20f51232_words)
    (dC4 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_f1efd351.addr d_c32_f1efd351_words)
    (dC5 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c216_55964384.addr d_c216_55964384_words)
    (hd16 : DataWords env 0xa0000420#64 GenF.Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)
    (hd96 : DataWords env 0xa00012b8#64 GenF.Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)
    (hdN : DataWords env 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words)
    (hlt : Keccak.LinearTranspose.LtData env) (hVD : Keccak.VerifyLayer.VlData env)
    (htabS : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), Whir.SampleQueries.tabW[k]) ∈ env.data)
    (htabM : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), Transcript.Merkle.tabW[k]) ∈ env.data)
    (hcfg : ∀ q ∈ Whir.DeriveConfig.data, q ∈ env.data)
    (hfold : FoldTablesC env (liftProg GenF.fns)
      GenF.Idx.Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa 0)
    (hnext : ZipNextC env (liftProg GenF.fns)
      GenF.Idx.Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next 0)
    {need : Nat} (hn : GenF.Needs.Verifier.Walk ≤ need) :
    WalkC env (liftProg GenF.fns) GenF.Idx.Verifier.Walk need :=
  total GenF.Verifier.Walk.tmpl_eq GenF.Verifier.Walk.wf hae (GenF.Verifier.Walk.wf_d_ALLOCATOR.trans rfl)
    (GenF.Verifier.Walk.wf_d_ALLOCATOR_1.trans rfl) hn
    (callees_image_of env hae hdata hsl hd8 hda hT dDB dDT dCC dW dC0 dC3 dC4 dC5 hd16 hd96 hdN hlt hVD htabS htabM
      hcfg hfold hnext hn)

/-- **The tables' fold's data** from `hdN`: word `k` of `N_CONSTRAINTS` is `nConstraintsRust`'s entry `k`. -/
theorem foldData {env : EnvH}
    (hdN : DataWords env 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words) :
    ∀ k, k < 6 → (0xa0000a08#64 + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data := by
  intro k hk
  have h := hdN k (by simp [GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words]; omega)
  interval_cases k <;> exact h

/-- **`verifier::walk` of the faithful image meets `WalkC`** from environment facts only: `total_image_of` with the
two helpers' image theorems (`Helpers.Fold.total_image` over `foldData`, `Helpers.ZipNext.total_image`). The
hypotheses are `total_image_of`'s without `hfold` and `hnext`. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hda : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) (hT : TablesData env)
    (dDB : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c8_14ca7de5.addr d_c8_14ca7de5_words)
    (dDT : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c69_18e75470.addr d_c69_18e75470_words)
    (dCC : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c96_da3654e1.addr
      (d_c96_da3654e1_words GenF.Verifier.Layout.BuildLayout.link))
    (dW : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c48_a47cc263.addr d_c48_a47cc263_words)
    (dC0 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_26fb1651.addr d_c32_26fb1651_words)
    (dC3 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_20f51232.addr d_c32_20f51232_words)
    (dC4 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_f1efd351.addr d_c32_f1efd351_words)
    (dC5 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c216_55964384.addr d_c216_55964384_words)
    (hd16 : DataWords env 0xa0000420#64 GenF.Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)
    (hd96 : DataWords env 0xa00012b8#64 GenF.Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)
    (hdN : DataWords env 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words)
    (hlt : Keccak.LinearTranspose.LtData env) (hVD : Keccak.VerifyLayer.VlData env)
    (htabS : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), Whir.SampleQueries.tabW[k]) ∈ env.data)
    (htabM : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), Transcript.Merkle.tabW[k]) ∈ env.data)
    (hcfg : ∀ q ∈ Whir.DeriveConfig.data, q ∈ env.data)
    {need : Nat} (hn : GenF.Needs.Verifier.Walk ≤ need) :
    WalkC env (liftProg GenF.fns) GenF.Idx.Verifier.Walk need :=
  total_image_of env hae hdata hsl hd8 hda hT dDB dDT dCC dW dC0 dC3 dC4 dC5 hd16 hd96 hdN hlt hVD htabS htabM hcfg
    (Helpers.Fold.total_image env (foldData hdN) 0) (Helpers.ZipNext.total_image env 0) hn

end Rv64mc.ProofF.Walk

/-- info: 'Rv64mc.ProofF.Walk.foldData' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Walk.foldData

/-- info: 'Rv64mc.ProofF.Walk.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Walk.total_image

/-- info: 'Rv64mc.ProofF.Walk.callees_image_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Walk.callees_image_of

/-- info: 'Rv64mc.ProofF.Walk.total_image_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Walk.total_image_of
