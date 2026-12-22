module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfHashWords
public meta import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfHashWords
public meta import Elf.Arm.Sym

/-!
# `keccak256_words::<hash_words's closure>`'s blocks, run by the symbolic executor

The frame: the 224 bytes below the entry's SP (the state's 25 lanes at 8 to 207, the saved X30 at
208 and X19 at 216). `b0` (region 0 the 8 words, at X1; region 1 the frame) saves X30 and X19,
lays out the padded block's state and calls `keccak_f` on it; `b1` (region 0 the frame, region 1
`out`, at X19) stores the first four lanes at `out`, restores X30 and X19 and returns.
-/

namespace NativeRustcVmArm.WordsHash

open NativeRustcArm NativeRustcArm.Sym Vm.Keccak256WordsOfHashWords

set_option Elab.async false

@[expose] public section

/-- Region 0 the words at X1, region 1 the frame, SP its top. -/
def startA : SState := init [(64, false), (224, true)] (.ptr 1 224) [(.X1, .ptr 0 0)]

/-- Region 0 the frame, SP its base; region 1 `out`, at X19. -/
def startB : SState := init [(224, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

sym_block run_b0 := exec b0 startA
sym_block run_b1 := exec b1 startB

end NativeRustcVmArm.WordsHash
