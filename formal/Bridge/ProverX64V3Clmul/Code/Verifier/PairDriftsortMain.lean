module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::slice::sort::stable::driftsort_main::<(usize, u64), <[(usize, u64)]>::sort_by<<alloc::collections::btree::map::BTreeMap<usize, u64> as core::iter::traits::collect::FromIterator<(usize, u64)>>::from_iter<core::iter::adapters::zip::Zip<alloc::vec::into_iter::IntoIter<usize>, alloc::vec::into_iter::IntoIter<u64>>>::{closure#0}>::{closure#0}, alloc::vec::Vec<(usize, u64)>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Verifier.PairDriftsortMain.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Verifier" "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBZ_7sort_byNCINvXs1o_NtNtNtB1b_11collections5btree3mapINtB1X_8BTreeMapjyEINtNtNtNtB8_4iter6traits7collect12FromIteratorBZ_E9from_iterINtNtNtB2U_8adapters3zip3ZipINtNtNtB1b_3vec9into_iter8IntoIterjEIB4e_yEEE0E0INtB4i_3VecBZ_EECs2L9M1WNSt1a_8verifier" "PairDriftsortMain" "PairDriftsortMain"
