module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<core::iter::adapters::enumerate::Enumerate<core::iter::adapters::zip::Zip<core::iter::adapters::zip::Zip<core::array::iter::IntoIter<alloc::vec::Vec<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>>, 3>, core::array::iter::IntoIter<alloc::vec::Vec<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>>, 3>>, core::array::iter::IntoIter<alloc::vec::Vec<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>>, 3>>>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Field.Gf264x3F192Enumerate.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Field" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters9enumerate9EnumerateINtNtBG_3zip3ZipIB1m_INtNtNtB4_5array4iter8IntoIterINtNtCsgFX3jaOk65H_5alloc3vec3VecINtNtNtB4_3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EEKj3_EB1G_EB1G_EEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul" "Gf264x3F192Enumerate" "Gf264x3F192Enumerate"
