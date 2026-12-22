module

public import ProverAsm.Keccak.X64.HashMany.TailLoop
public meta import ProverAsm.Keccak.X64.HashMany.TailLoop

/-!
# Word 14 of the tail's loop

The walk of the tail's loop from word 14 (`walkC 14`) and its closed checks (`iterOk`), in a
module of their own: each word's checks take about 6 GB.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

set_option maxHeartbeats 0 in
sym_walk wW14 := run code (jumpTable code) [247, 285] 247 (twC 14).S

public theorem iter_ok14 : ∃ lv, walkC 14 = some lv ∧ iterOk 14 lv = true := ⟨_, wW14, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
