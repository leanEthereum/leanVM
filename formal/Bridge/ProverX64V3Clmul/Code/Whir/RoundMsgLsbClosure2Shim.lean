module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<(primitives_x86v3clmul::field::f192x8::sum::Acc8, primitives_x86v3clmul::field::f192x8::sum::Acc8), parallel::map_reduce<(primitives_x86v3clmul::field::f192x8::sum::Acc8, primitives_x86v3clmul::field::f192x8::sum::Acc8), pcs_x86v3clmul::whir::round_msg_lsb::{closure#2}, pcs_x86v3clmul::whir::round_msg_lsb::{closure#0}, pcs_x86v3clmul::whir::round_msg_lsb::{closure#1}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Whir.RoundMsgLsbClosure2Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Whir" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x83sum4Acc8BP_ENCINvB9_10map_reduceBO_NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir13round_msg_lsbs0_0NCB2n_0NCB2n_s_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB2r_" "RoundMsgLsbClosure2Shim" "RoundMsgLsbClosure2Shim"
