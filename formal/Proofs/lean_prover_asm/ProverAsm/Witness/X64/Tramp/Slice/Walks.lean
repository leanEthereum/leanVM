module

public import ProverAsm.Witness.X64.Transpose.Stage
public meta import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Tramp.Interfaces
public meta import ProverAsm.Witness.X64.Tramp.Interfaces
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The walks of the slice's transpose

`block`'s first loop in `run`'s trampoline (`SliceSpec`) gathers the 64 rows of a lane and word
into the frame's bytes `[256, 768)` and transposes them there, `transpose64` inlined. Its setting
(`runT`): the trampoline's code, its frame of 1312 bytes, its constants `runTables`.

The executor's runs of the transpose between its cuts, each from the stage template `stageS runT`,
checked by the kernel (`sym_walk`):

- `s0` (`161 → 257`): `transpose4` from the rows at `256` into the 16 spilled registers at `768`,
  and the swap loop for `j = 8`, unrolled;
- `s1`, `s2`, `s3` (`257 → 287 → 318 → 346`): the swap loops for `j = 4, 2, 1`;
- `s4` (`346 → 484`): the `vpshufb` fix and `transpose4`, the transposed rows back at `256`.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose

@[expose] public section

/-- **The slice's transpose's setting.** -/
def runT : Setting where
  code := runCode
  frameSize := frameBytes
  tables := runTables

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk s0 := run runT.code (jumpTable runT.code) [257] 161 (stageS runT)

sym_walk s1 := run runT.code (jumpTable runT.code) [287] 257 (stageS runT)

sym_walk s2 := run runT.code (jumpTable runT.code) [318] 287 (stageS runT)

sym_walk s3 := run runT.code (jumpTable runT.code) [346] 318 (stageS runT)

sym_walk s4 := run runT.code (jumpTable runT.code) [484] 346 (stageS runT)

end

end ProverAsm.Witness.X64.Tramp.Slice
