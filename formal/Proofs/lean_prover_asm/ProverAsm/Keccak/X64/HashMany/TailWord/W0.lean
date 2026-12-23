module

public import ProverAsm.Keccak.X64.HashMany.TailLoop
public meta import ProverAsm.Keccak.X64.HashMany.TailLoop

/-!
# Word 0 of the tail's loop

The walk of the tail's loop from word 0 (`walkC 0`) and its closed checks (`iterOk`), in a
module of their own: each word's checks take about 6 GB.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

set_option maxHeartbeats 0 in
sym_walk wW0 := run code (jumpTable code) [247, 285] 247 (twC 0).S

public theorem iter_ok0 : ∃ lv, walkC 0 = some lv ∧ iterOk 0 lv = true := ⟨_, wW0, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
