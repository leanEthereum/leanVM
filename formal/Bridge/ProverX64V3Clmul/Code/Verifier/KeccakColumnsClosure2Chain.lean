module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<core::iter::adapters::chain::Chain<core::iter::adapters::chain::Chain<core::iter::adapters::chain::Chain<core::iter::adapters::chain::Chain<core::iter::adapters::chain::Chain<core::iter::adapters::map::Map<core::slice::iter::Iter<&str>, verifier::layout::keccak_columns::{closure#2}>, core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::layout::keccak_columns::{closure#0}::{closure#0}>>, core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::layout::keccak_columns::{closure#3}>>, core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::layout::keccak_columns::{closure#4}>>, core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::layout::keccak_columns::{closure#1}>>, core::array::iter::IntoIter<alloc::string::String, 1>>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Verifier.KeccakColumnsClosure2Chain.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Verifier" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters5chain5ChainIBC_IBC_IBC_IBC_INtNtBG_3map3MapINtNtNtB4_5slice4iter4IterReENCNvNtCs2L9M1WNSt1a_8verifier6layout14keccak_columnss0_0EIB1u_INtNtNtB4_3ops5range5RangejENCNCB2e_00EEIB1u_B3c_NCB2e_s1_0EEIB1u_B3c_NCB2e_s2_0EEIB1u_B3c_NCB2e_s_0EEINtNtNtB4_5array4iter8IntoIterNtNtCsgFX3jaOk65H_5alloc6string6StringKj1_EEEB2i_" "KeccakColumnsClosure2Chain" "KeccakColumnsClosure2Chain"
