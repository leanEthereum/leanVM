module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<alloc::vec::Vec<verifier::field::K> as alloc::vec::spec_from_iter_nested::SpecFromIterNested<verifier::field::K, core::iter::adapters::take::Take<core::iter::sources::successors::Successors<verifier::field::K, isa::program::g_pow::{closure#0}::{closure#0}::{closure#0}>>>>::from_iter`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Isa.FieldKFromIter.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Isa" "_RNvXNtNtCsgFX3jaOk65H_5alloc3vec21spec_from_iter_nestedINtB4_3VecNtNtCs2L9M1WNSt1a_8verifier5field1KEINtB2_18SpecFromIterNestedB11_INtNtNtNtCskADBYZwJmSU_4core4iter8adapters4take4TakeINtNtNtB2c_7sources10successors10SuccessorsB11_NCNCNCNvNtCsd8h9mZOP97a_3isa7program5g_pow000EEE9from_iterB3Q_" "FieldKFromIter" "FieldKFromIter"
