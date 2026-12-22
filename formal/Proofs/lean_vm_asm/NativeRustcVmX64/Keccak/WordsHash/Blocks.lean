module

public import Elf.X64.Sym
public import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfHashWords
public meta import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfHashWords
public meta import Elf.X64.Sym

/-!
# `keccak256_words::<hash_words's closure>`'s blocks, run by the symbolic executor (x86-64)

The frame: the 232 bytes from 224 below the entry's RSP (`keccak_f`'s return address at 0, the
state's 25 lanes at 16 to 215, the saved RBX at 216, the return address at 224). `b0` (region 0
the 8 words, at RSI; region 1 the frame) pushes RBX, lays out the padded block's state and calls
`keccak_f`; `b1` (region 0 the frame, region 1 `out`, at RBX) stores the first four lanes at `out`,
pops RBX and returns.
-/

namespace NativeRustcVmX64.WordsHash

open NativeRustcX64 NativeRustcX64.Sym Vm.Keccak256WordsOfHashWords

set_option Elab.async false

@[expose] public section

/-- Region 0 the words at RSI, region 1 the frame, RSP at its offset 224. -/
def startA : SState := init [64, 232] [(.rsi, .ptr 0 0), (.rsp, .ptr 1 224)]

/-- Region 0 the frame, RSP at its offset 8; region 1 `out`, at RBX. -/
def startB : SState := init [232, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

end

sym_block run_b0 := exec b0 startA
sym_block run_b1 := exec b1 startB

end NativeRustcVmX64.WordsHash
