/-
  Rv64mc.Final.EnvFacts

  The static-data facts `rv64_haltsSafely` (`Final/MainSpecTProof.lean`) takes, proved at the image's environment
  `env` by the kernel's evaluation of checks on the image (`kernel_eq`). A table's words in the static data
  (`DataRef.InData`, and the `abbrev`s over it) follow from `inDataCheck`: each of its address and word pairs
  (`DataRef.pairs`) is one of `image.data`'s, at an address other than `NEXT`'s, so one of `env.data`'s. The
  `COUNT_COLUMNS` slices (`CountColumnsData`, `CountColumnsIn`) follow from `countColumnsCheck`, which reads each
  slice's pointer and length from the image's data and finds the slice's words there, and `KECCAK_RHO` as `u32`s
  (`RhoAt`) from its doublewords (`hrhoD`) and `rhoCheck`, which splits them into halves.

  ## Main definitions

  * `inEnvData`, `inDataCheck`, `countColumnsCheck`, `rhoCheck`

  ## Main results

  * one theorem per hypothesis of `rv64_haltsSafely`, named as it: `hk` to `hst`
-/

import Rv64mc.Final.MainSpecTProof

namespace Rv64mc.EnvFacts

open RiscvZkvm.Rv64 MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Table Tools.ToLean

/-! ## Words of `env.data` -/

/-- `q` is a word of the image's data at an address other than `NEXT`'s. -/
noncomputable def inEnvData (q : Word × Word) : Bool :=
  image.data.any (fun p => p.1.toNat == q.1.toNat && p.2.toNat == q.2.toNat) && q.1.toNat != nextAddr.toNat

theorem mem_of_inEnvData {q : Word × Word} (h : inEnvData q = true) : q ∈ env.data := by
  simp only [inEnvData, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨p, hp, h1, h2⟩, hn⟩ := h
  have e : p = q := Prod.ext (BitVec.eq_of_toNat_eq h1) (BitVec.eq_of_toNat_eq h2)
  subst e
  exact List.mem_filter.2 ⟨hp, by simpa using fun e => hn (congrArg BitVec.toNat e)⟩

/-- Every address and word pair of the tables `ts` is a word of `env.data`. -/
noncomputable def inDataCheck (ts : List (DataRef × List Word)) : Bool := (DataRef.pairs ts).all inEnvData

theorem inData_of_check {ts : List (DataRef × List Word)} (h : inDataCheck ts = true) : DataRef.InData env ts := by
  intro t ht k hk
  apply mem_of_inEnvData
  refine List.all_eq_true.1 h _ ?_
  simp only [DataRef.pairs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨t, ht, k, hk, by simp [List.getD, List.getElem?_eq_getElem hk]⟩

/-! ## The tables' words -/

kernel_eq hk_check : inDataCheck (Proof.Hash.KeccakFT.tables Verifier.Hash.KeccakF.link) = true

theorem hk : HashT.KeccakTables env :=
  inData_of_check hk_check

kernel_eq hc_check : inDataCheck [(Verifier.Field.ClmulLow.link.d_c8_d07a1b83,
    Verifier.Field.ClmulLow.d_c8_d07a1b83_words)] = true

theorem hc : FieldT.ClmulTable env :=
  inData_of_check hc_check

kernel_eq hdata_check : inDataCheck (Layout.BuildLayoutT.tables Verifier.Layout.BuildLayout.link) = true

theorem hdata : DataRef.InData env (Layout.BuildLayoutT.tables Verifier.Layout.BuildLayout.link) :=
  inData_of_check hdata_check

kernel_eq hdk_check : inDataCheck [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
    Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)] = true

theorem hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
    Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)] :=
  inData_of_check hdk_check

kernel_eq hdb_check : inDataCheck [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)] = true

theorem hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)] :=
  inData_of_check hdb_check

kernel_eq hdc_check : inDataCheck [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)] = true

theorem hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)] :=
  inData_of_check hdc_check

kernel_eq hds_check : inDataCheck
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)] = true

theorem hds : DataRef.InData env
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)] :=
  inData_of_check hds_check

kernel_eq hm0_check : inDataCheck [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)] = true

theorem hm0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)] :=
  inData_of_check hm0_check

kernel_eq hm1_check : inDataCheck [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)] = true

theorem hm1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)] :=
  inData_of_check hm1_check

kernel_eq ha0_check : inDataCheck [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
    Verifier.Layout.FlushesArith.d_c16_493630ab_words)] = true

theorem ha0 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
    Verifier.Layout.FlushesArith.d_c16_493630ab_words)] :=
  inData_of_check ha0_check

kernel_eq ha1_check : inDataCheck [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
    Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)] = true

theorem ha1 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
    Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)] :=
  inData_of_check ha1_check

kernel_eq ha2_check : inDataCheck [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
    Verifier.Layout.FlushesArith.d_c48_d54022a9_words)] = true

theorem ha2 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
    Verifier.Layout.FlushesArith.d_c48_d54022a9_words)] :=
  inData_of_check ha2_check

kernel_eq ha3_check : inDataCheck [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
    Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)] = true

theorem ha3 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
    Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)] :=
  inData_of_check ha3_check

kernel_eq hdf_check : inDataCheck [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
    Verifier.Layout.FlushesSet.d_c16_fd223b85_words)] = true

theorem hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
    Verifier.Layout.FlushesSet.d_c16_fd223b85_words)] :=
  inData_of_check hdf_check

kernel_eq hdd_check : inDataCheck [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
    Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)] = true

theorem hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
    Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)] :=
  inData_of_check hdd_check

kernel_eq hd1_check : inDataCheck [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
    Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)] = true

theorem hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
    Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)] :=
  inData_of_check hd1_check

kernel_eq hd2_check : inDataCheck [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
    Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)] = true

theorem hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
    Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)] :=
  inData_of_check hd2_check

kernel_eq hd3_check : inDataCheck [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)] = true

theorem hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)] :=
  inData_of_check hd3_check

kernel_eq hck_check : inDataCheck [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
    Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)] = true

theorem hck : DataRef.InData env [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
    Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)] :=
  inData_of_check hck_check

kernel_eq hfv_check : inDataCheck [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc,
    Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words), (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d,
    Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)] = true

theorem hfv : DataRef.InData env [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc,
    Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words), (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d,
    Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)] :=
  inData_of_check hfv_check

kernel_eq hin_check : inDataCheck [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
    Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)] = true

theorem hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
    Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)] :=
  inData_of_check hin_check

kernel_eq hdiv_check : inDataCheck [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)] = true

theorem hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)] :=
  inData_of_check hdiv_check

kernel_eq hfd_check : inDataCheck
    [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)] = true

theorem hfd : DataRef.InData env
    [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)] :=
  inData_of_check hfd_check

kernel_eq hfe_check : inDataCheck [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
    Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)] = true

theorem hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
    Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)] :=
  inData_of_check hfe_check

kernel_eq hnc_check : inDataCheck [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
    Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)] = true

theorem hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
    Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)] :=
  inData_of_check hnc_check

kernel_eq hopt_check : inDataCheck [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)] = true

theorem hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)] :=
  inData_of_check hopt_check

kernel_eq hw_check : inDataCheck [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
    Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)] = true

theorem hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
    Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)] :=
  inData_of_check hw_check

kernel_eq hpr_check : inDataCheck [(Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link.d_c128_bf6fc22b,
    Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.d_c128_bf6fc22b_words)] = true

theorem hpr : Field.ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link :=
  inData_of_check hpr_check

kernel_eq hemb_check : inDataCheck [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
    Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)] = true

theorem hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
    Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)] :=
  inData_of_check hemb_check

kernel_eq hlc_check : inDataCheck [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
    Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)] = true

theorem hlc : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
    Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)] :=
  inData_of_check hlc_check

kernel_eq hpi_check : inDataCheck [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
    Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)] = true

theorem hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
    Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)] :=
  inData_of_check hpi_check

kernel_eq hrhoD_check : inDataCheck [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
    Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)] = true

theorem hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
    Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)] :=
  inData_of_check hrhoD_check

kernel_eq hmagic_check : inDataCheck [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
    Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)] = true

theorem hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
    Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)] :=
  inData_of_check hmagic_check

kernel_eq hq_check : inDataCheck (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link) = true

theorem hq : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link) :=
  inData_of_check hq_check

kernel_eq hmt_check : inDataCheck (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link) = true

theorem hmt : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link) :=
  inData_of_check hmt_check

kernel_eq hst_check : inDataCheck (Whir.SampleQueriesT.tables Verifier.Whir.SampleQueries.link) = true

theorem hst : DataRef.InData env (Whir.SampleQueriesT.tables Verifier.Whir.SampleQueries.link) :=
  inData_of_check hst_check
/-! ## `COUNT_COLUMNS` -/

/-- For each table `k < 6`, the pointer `q` and length at `d + 16 k` in `env.data`, the slice not wrapping, and the
    slice's words in `env.data`. -/
noncomputable def countColumnsCheck : Bool :=
  let d := Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1
  let ws := Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link
  (List.range 6).all fun k =>
    let q := ws.getD (2 * k) 0
    let cs := Model.countColumnsRust.getD k []
    inEnvData (d.hi + d.lo + BitVec.ofNat 64 (16 * k), q) &&
      inEnvData (d.hi + d.lo + BitVec.ofNat 64 (16 * k + 8), BitVec.ofNat 64 cs.length) &&
      decide (q.toNat + 8 * cs.length < 2 ^ 64) &&
      (List.range cs.length).all fun j => inEnvData (q + BitVec.ofNat 64 (8 * j), BitVec.ofNat 64 (cs.getD j 0))

kernel_eq countColumns_check : countColumnsCheck = true

theorem countColumns_at {k : Nat} (hk : k < 6) :
    let d := Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1
    let q := (Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words
      Verifier.Layout.Table.CountColumns.link).getD (2 * k) 0
    let cs := Model.countColumnsRust.getD k []
    (d.hi + d.lo + BitVec.ofNat 64 (16 * k), q) ∈ env.data ∧
      (d.hi + d.lo + BitVec.ofNat 64 (16 * k + 8), BitVec.ofNat 64 cs.length) ∈ env.data ∧
      q.toNat + 8 * cs.length < 2 ^ 64 ∧
      ∀ j, j < cs.length → (q + BitVec.ofNat 64 (8 * j), BitVec.ofNat 64 (cs.getD j 0)) ∈ env.data := by
  have h := List.all_eq_true.1 countColumns_check k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨mem_of_inEnvData h1, mem_of_inEnvData h2, h3, fun j hj => mem_of_inEnvData (h4 j hj)⟩

theorem hcd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1 := by
  intro k hk
  obtain ⟨h1, h2, h3, h4⟩ := countColumns_at hk
  refine ⟨_, fun m hs => ⟨env.static_data m hs _ h1, env.static_data m hs _ h2,
    ⟨by simpa using h3, fun j hj => ?_⟩⟩⟩
  rw [List.length_map] at hj
  rw [List.getElem_map, ← List.getD_eq_getElem _ 0 hj]
  exact env.static_data m hs _ (h4 j hj)

theorem hcc : Layout.CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1 := by
  intro k hk m hs j hj
  obtain ⟨h1, -, -, h4⟩ := countColumns_at hk
  exact ⟨_, by rw [env.static_data m hs _ h1]; exact h4 j hj⟩

/-! ## `KECCAK_RHO` as `u32`s -/

/-- `KECCAK_RHO`'s doublewords aligned and not wrapping, and the low and high halves of doubleword `k / 2` entry `k`
    of `KECCAK_RHO`. -/
noncomputable def rhoCheck : Bool :=
  let d := Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc
  let ws := Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words
  decide ((d.hi + d.lo).toNat % 8 = 0) && decide ((d.hi + d.lo).toNat + 8 * ws.length ≤ 2 ^ 64) &&
    (List.range 25).all fun k => decide (k / 2 < ws.length) &&
      extractWord32 (ws.getD (k / 2) 0) (k % 2) == BitVec.ofNat 32 (Model.keccakRhoRust.getD k 0)

kernel_eq rho_check : rhoCheck = true

theorem hrho : Keccak.LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc := by
  intro M hs k hk
  have h := rho_check
  simp only [rhoCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨ha, hn⟩, hall⟩ := h
  obtain ⟨hl, he⟩ := hall k hk
  have := DataRef.Words.load (w := .b4) (hrhoD.words (List.mem_singleton_self _)) hs ⟨ha, hn⟩ (k := k / 2)
    (o := 4 * (k % 2)) (c := 4 * k) (v := Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words.getD (k / 2) 0)
    (by rw [List.getD_eq_getElem _ _ hl, List.getElem?_eq_getElem hl]) (by omega) (by omega) (by decide)
  simp only [Tactic.loadVal, dwLoad] at this
  rw [show 4 * (k % 2) / 4 = k % 2 by omega, he] at this
  have h32 := congrArg BitVec.toNat this
  simp only [BitVec.toNat_setWidth] at h32
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at h32
  exact BitVec.eq_of_toNat_eq h32

end Rv64mc.EnvFacts
