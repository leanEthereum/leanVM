module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<core::ops::range::Range<u32>, lean_vm_core_x86v3clmul::cpu::execute::walk<lean_vm_core_x86v3clmul::cpu::execute::Mem>::{closure#22}>, core::result::Result<core::convert::Infallible, lean_vm_core_x86v3clmul::cpu::execute::ExecError>> as core::iter::traits::iterator::Iterator>::next`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Execute.ExecuteWalkNext.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Execute" "_RNvXNtNtCskADBYZwJmSU_4core4iter8adaptersINtB2_12GenericShuntINtNtB2_3map3MapINtNtNtB6_3ops5range5RangemENCINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB1K_3MemEsk_0EINtNtB6_6result6ResultNtNtB6_7convert10InfallibleNtB1K_9ExecErrorEENtNtNtB4_6traits8iterator8Iterator4nextB1O_" "ExecuteWalkNext" "ExecuteWalkNext"
