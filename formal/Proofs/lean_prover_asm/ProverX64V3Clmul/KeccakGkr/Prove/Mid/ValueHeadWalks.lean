module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHeadSite
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroWalks
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHeadSite
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroWalks
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: the walks to the pool's test (x86-64)

- `w1394`: from the tags zeroed (`c1394`), the stores `1395`–`1404` (the buffer at code `0` and
  `1032`, `T` at `144`, `48` and `1048`, `1` at `1040`, `&1032` at `192`, `&240` at `200`) and
  `IN_TASK`'s address into R14 (`1405`), to the head (`1406`);
- `wHead`: the head (`valueSite.headS`): `IN_TASK` set (`2385`), `TOPOLOGY` uninitialized
  (`2415`), fewer than two tasks or threads (`1558`, twice), else `POOL`'s test (`1420`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime (untouched)

set_option Elab.async false

public section

/-- The head walk's stops. -/
@[expose] def headCuts : List Nat := [2385, 2415, 1558, 1420]

sym_walk w1394 := run code jt ([1406] ++ stopSites) c1394.i c1394.S
sym_walk wHead := run code jt headCuts valueSite.head valueSite.headS

end

public section

/-- `w1394`'s leaf: RSP, R14 `IN_TASK`'s address, writes in the frame that miss the task count
(code `128`), `IN_TASK`'s address (code `32`) and the first claim's `mu`. -/
theorem w1394_ok : w1394.S0.reg .rsp = some (.ptr 0 16) ∧ w1394.S0.reg .r14 = some (.var 112) ∧
    writesWithin w1394.S0 lim0 = true ∧ writesWithin w1394.S0 [(0, 8, 1576)] = true ∧
    untouched 0 144 8 w1394.S0.mem = true ∧ untouched 0 48 8 w1394.S0.mem = true := by
  heavy_decide

/-- The words `w1394`'s leaf reads at the head: the task count, `IN_TASK`'s address. -/
theorem c1394_words : (⟨0, 144, 8, .var 123⟩ : Write) ∈ c1394.words ∧
    (⟨0, 48, 8, .var 112⟩ : Write) ∈ c1394.words := by
  decide

/-- The head's leaves at the inline path and at `POOL`'s test pass the kit's checks. -/
theorem wHead_ok : leafOk valueSite [] wHead.S2 = true ∧ leafOk valueSite [] wHead.S3 = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
