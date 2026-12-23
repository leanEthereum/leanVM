module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<alloc::collections::btree::map::BTreeMap<_, _, _> as core::clone::Clone>::clone::clone_subtree::<alloc::vec::Vec<usize>, verifier::field::E, alloc::alloc::Global>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Verifier.FieldEGlobal.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Verifier" "_RINvNvXs0_NtNtNtCsgFX3jaOk65H_5alloc11collections5btree3mapINtB8_8BTreeMappppENtNtCskADBYZwJmSU_4core5clone5Clone5clone13clone_subtreeINtNtBe_3vec3VecjENtNtCs2L9M1WNSt1a_8verifier5field1ENtNtBe_5alloc6GlobalEB2u_" "FieldEGlobal" "FieldEGlobal"
