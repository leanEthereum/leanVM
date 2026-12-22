module

public import ProverAsm.Witness.X64.Lanes.Stage
public meta import ProverAsm.Witness.X64.Lanes.Stage
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1

/-!
# The walks of the transpose's stages

The executor's runs of the `lanes` closure's transpose between its cuts (`stageAt`, `commitAt`),
each from the stage template `stageS rc`, checked by the kernel (`sym_walk`): the swap loops for
`j = 8, 4, 2, 1` (`w8`, `w4`, `w2`, `w1`, each unrolled, its counter a literal) and the `vpshufb` fix
with `transpose4` (`wFix`).
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk w8 := run code (jumpTable code) [286] 257 (stageS 960)

sym_walk w4 := run code (jumpTable code) [328] 286 (stageS 832)

sym_walk w2 := run code (jumpTable code) [359] 328 (stageS 768)

sym_walk w1 := run code (jumpTable code) [368] 359 (stageS 736)

sym_walk wFix := run code (jumpTable code) [508] 368 (stageS 1248 16)

end

end ProverAsm.Witness.X64.Lanes
