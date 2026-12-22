module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<core::iter::adapters::chain::Chain<core::iter::adapters::chain::Chain<core::iter::adapters::map::Map<core::slice::iter::Iter<&str>, verifier::layout::keccak_columns::{closure#2}>, core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::layout::keccak_columns::{closure#0}::{closure#0}>>, core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::layout::keccak_columns::{closure#3}>> as core::iter::traits::iterator::Iterator>::size_hint`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Verifier" "_RNvXs_NtNtNtCskADBYZwJmSU_4core4iter8adapters5chainINtB4_5ChainIBO_INtNtB6_3map3MapINtNtNtBa_5slice4iter4IterReENCNvNtCs2L9M1WNSt1a_8verifier6layout14keccak_columnss0_0EIB14_INtNtNtBa_3ops5range5RangejENCNCB1O_00EEIB14_B2M_NCB1O_s1_0EENtNtNtB8_6traits8iterator8Iterator9size_hintB1S_" "KeccakColumnsClosure2SizeHint2" "KeccakColumnsClosure2SizeHint2"
