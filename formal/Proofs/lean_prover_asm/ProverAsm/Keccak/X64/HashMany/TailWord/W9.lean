module

public import ProverAsm.Keccak.X64.HashMany.TailLoop
public meta import ProverAsm.Keccak.X64.HashMany.TailLoop

/-!
# Word 9 of the tail's loop

The walk of the tail's loop from word 9 (`walkC 9`) and its closed checks (`iterOk`), in a
module of their own: each word's checks take about 6 GB.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

set_option maxHeartbeats 0 in
sym_walk wW9 := run code (jumpTable code) [247, 285] 247 (twC 9).S

public theorem iter_ok9 : ∃ lv, walkC 9 = some lv ∧ iterOk 9 lv = true := ⟨_, wW9, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
