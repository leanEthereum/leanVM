module

public import ProverAsm.Witness.X64.Lanes.Stage
public meta import ProverAsm.Witness.X64.Lanes.Stage
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1

/-!
# The walks of the transpose, and their checks

The executor's runs of the `lanes` closure's transpose between its cuts (`stageAt`, `commitAt`),
checked by the kernel (`sym_walk`): the gather from the word loop's head (`wG`, from `gS`), the swap
loops for `j = 8, 4, 2, 1` (`w8`, `w4`, `w2`, `w1`, each unrolled, its counter a literal, from the
stage template `stageS rc`) and the `vpshufb` fix with `transpose4` (`wFix`).

The checks of the walks' leaves are here, where the leaves are defined (a check in another module
would need their bodies, which the module system does not export):
- `wG_next`, `w8_next`, ...: each leaf is the next stage's start, its writes in the frame;
- `wG_src`, `w8_src`, ...: each bit of the leaf's frame words has one source bit (`GSrcAll`,
  `Transpose.SrcAll`), and `transpose_ok`: the composed sources are the transpose (`TransposeOk`);
- `wG_regs`, `w8_keeps`, ..., `wFix_regs`: the registers the word loop needs after the transpose.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- The rows' size: 64 rows of a word, `64` bytes apart. -/
def rowsSize : Nat := 4040

/-- The rows' region: after the frame and the constants. -/
def rowsRegion : Nat := 6

/-- **The gather's template**: the stage template's frame and constants (`lanesT`), RAX and R14 the
ghosts 18 and 19, the frame word at `64` the ghost 27, YMM9 the mask, and region 6 the 64 rows,
read only, at the address the code forms (an alias over the three ghosts). -/
def gS : SState :=
  (lanesT.tpl [(.rax, .var 18), (.r14, .var 19)] stageVregs [rowsSize] [(rowsAddr, rowsRegion, 0)]
    [⟨0, 64, 8, .var 27⟩]).S

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wG := run code (jumpTable code) [257] 54 gS

sym_walk w8 := run code (jumpTable code) [286] 257 (stageS 960)

sym_walk w4 := run code (jumpTable code) [328] 286 (stageS 832)

sym_walk w2 := run code (jumpTable code) [359] 328 (stageS 768)

sym_walk w1 := run code (jumpTable code) [368] 359 (stageS 736)

sym_walk wFix := run code (jumpTable code) [508] 368 (stageS 1248 16)

end

@[expose] public section

/-- Every bit of the 64 frame words from `704` in the gather's leaf `S` has a source, a row. -/
def GSrcAll (S : SState) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match srcOf S (704 + 8 * z) c with
    | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
    | none => false

/-- The gather's source of bit `c` of frame word `z` from `704`: a row and a bit. -/
def gatherSrc (S : SState) (z c : Nat) : Nat × Nat :=
  match srcOf S (704 + 8 * z) c with
  | some (_, o', c') => (o' / 64, c')
  | none => (0, 0)

/-- A stage's source, as a word index from `704` and a bit. -/
def srcW (S : SState) (base z c : Nat) : Nat × Nat := Transpose.srcW S base 704 z c

/-- **The composed source** of bit `c` of word `z` at the commit, as a word from `704` at the
swaps' start and a bit. -/
def chainSrc (z c : Nat) : Nat × Nat :=
  let p := srcW wFix.S0 96 z c
  let p := srcW w1.S0 704 p.1 p.2
  let p := srcW w2.S0 704 p.1 p.2
  let p := srcW w4.S0 704 p.1 p.2
  srcW w8.S0 704 p.1 p.2

/-- The composed sources of the gather and the stages are the transpose, and every source is a word
and a bit. -/
def TransposeOk : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    decide ((chainSrc z c).1 < 64) && decide ((chainSrc z c).2 < 64) &&
      gatherSrc wG.S0 (chainSrc z c).1 (chainSrc z c).2 == (c, z)

/-- The registers every stage after the gather keeps. -/
def keepRegs : List Reg64 := [.rax, .rbx, .rsi, .rbp, .r12, .r13, .r14, .r15]

end

public theorem wG_next : NextOk wG.S0 960 0 96 1216 = true := by decide +kernel
public theorem w8_next : NextOk w8.S0 832 0 704 1216 = true := by decide +kernel
public theorem w4_next : NextOk w4.S0 768 0 704 1216 = true := by decide +kernel
public theorem w2_next : NextOk w2.S0 736 0 704 1216 = true := by decide +kernel
public theorem w1_next : NextOk w1.S0 1248 16 704 1216 = true := by decide +kernel
public theorem wFix_end : EndOk wFix.S0 88 1216 = true := by decide +kernel

public theorem wG_src : GSrcAll wG.S0 = true := by decide +kernel
public theorem w8_src : Transpose.SrcAll w8.S0 704 704 = true := by decide +kernel
public theorem w4_src : Transpose.SrcAll w4.S0 704 704 = true := by decide +kernel
public theorem w2_src : Transpose.SrcAll w2.S0 704 704 = true := by decide +kernel
public theorem w1_src : Transpose.SrcAll w1.S0 704 704 = true := by decide +kernel
public theorem wFix_src : Transpose.SrcAll wFix.S0 96 704 = true := by decide +kernel

public theorem transpose_ok : TransposeOk = true := by decide +kernel

/-- The gather's leaf: RAX and R14 the ghosts, RSI `RAX + 1`, the callee-saved rest kept. -/
public theorem wG_regs : wG.S0.reg .rax = some (.var 18) ∧ wG.S0.reg .r14 = some (.var 19) ∧
    wG.S0.reg .rsi = some (.bin .add .W64 (.var 18) (.lit 1)) ∧
    Transpose.Keeps wG.S0 [.rbx, .rbp, .r12, .r13, .r15] = true := by decide +kernel

public theorem w8_keeps : Transpose.Keeps w8.S0 keepRegs = true := by decide +kernel
public theorem w4_keeps : Transpose.Keeps w4.S0 keepRegs = true := by decide +kernel
public theorem w2_keeps : Transpose.Keeps w2.S0 keepRegs = true := by decide +kernel
public theorem w1_keeps : Transpose.Keeps w1.S0 keepRegs = true := by decide +kernel

/-- The fix's leaf: the registers kept, RCX the frame word at `48` (the column's address), RSI
stored at the frame word `88`. -/
public theorem wFix_regs : Transpose.Keeps wFix.S0 keepRegs = true ∧ wFix.S0.reg .rcx = some (.load 0 48 8) ∧
    loadSym wFix.S0.mem 0 88 8 = .reg .rsi := by decide +kernel

end ProverAsm.Witness.X64.Lanes
