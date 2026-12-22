module

public import ProverAsm.Keccak.X64.HashMany.TailLoop
public meta import ProverAsm.Keccak.X64.HashMany.TailLoop

/-!
# Word 2 of the tail's loop

The walk of the tail's loop from word 2 (`walkC 2`) and its closed checks (`iterOk`), in a
module of their own: each word's checks take about 6 GB.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

set_option maxHeartbeats 0 in
sym_walk wW2 := run code (jumpTable code) [247, 285] 247 (twC 2).S

public theorem iter_ok2 : ∃ lv, walkC 2 = some lv ∧ iterOk 2 lv = true := ⟨_, wW2, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
