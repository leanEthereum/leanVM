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
  `Transpose.SrcAll`), and `transpose_ok`: the composed sources are the transpose (`TransposeOk`).
  One check per leaf (`wG_map`, `w8_map`, ...) gives its sources as a permutation of the bits of
  the index (`Transpose.permW`), and the composition is checked on these maps (`TransposeMap`);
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

/-- `GSrcAll`'s test of bit `c` of frame word `z` from `704`. -/
def gOk (S : SState) (z c : Nat) : Bool :=
  match srcOf S (704 + 8 * z) c with
  | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
  | none => false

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

public theorem wG_next : NextOk wG.S0 960 0 96 1216 = true := by heavy_decide
public theorem w8_next : NextOk w8.S0 832 0 704 1216 = true := by heavy_decide
public theorem w4_next : NextOk w4.S0 768 0 704 1216 = true := by heavy_decide
public theorem w2_next : NextOk w2.S0 736 0 704 1216 = true := by heavy_decide
public theorem w1_next : NextOk w1.S0 1248 16 704 1216 = true := by heavy_decide
public theorem wFix_end : EndOk wFix.S0 88 1216 = true := by heavy_decide

open Transpose (MapOk permW map_ok map_at permW_lt srcOk)

/-! The leaves' maps: where each bit of the index `64 * z + c` comes from. -/

def mapG : List Nat := [1, 2, 4, 8, 16, 32, 1024, 2048, 64, 128, 256, 512]
def map8 : List Nat := [1, 2, 4, 2048, 16, 32, 64, 128, 256, 512, 1024, 8]
def map4 : List Nat := [1, 2, 1024, 8, 16, 32, 64, 128, 256, 512, 4, 2048]
def map2 : List Nat := [1, 512, 4, 8, 16, 32, 64, 128, 256, 2, 1024, 2048]
def map1 : List Nat := [256, 2, 4, 8, 16, 32, 64, 128, 1, 512, 1024, 2048]
def mapFix : List Nat := [1, 2, 4, 8, 64, 128, 256, 512, 1024, 2048, 16, 32]

theorem wG_map : MapOk (gOk wG.S0) (gatherSrc wG.S0) mapG = true := by heavy_decide
theorem w8_map : MapOk (srcOk w8.S0 704 704) (srcW w8.S0 704) map8 = true := by heavy_decide
theorem w4_map : MapOk (srcOk w4.S0 704 704) (srcW w4.S0 704) map4 = true := by heavy_decide
theorem w2_map : MapOk (srcOk w2.S0 704 704) (srcW w2.S0 704) map2 = true := by heavy_decide
theorem w1_map : MapOk (srcOk w1.S0 704 704) (srcW w1.S0 704) map1 = true := by heavy_decide
theorem wFix_map : MapOk (srcOk wFix.S0 96 704) (srcW wFix.S0 96) mapFix = true := by heavy_decide

public theorem wG_src : GSrcAll wG.S0 = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (map_ok wG_map (List.mem_range.mp hz) (List.mem_range.mp hc)).1
public theorem w8_src : Transpose.SrcAll w8.S0 704 704 = true := Transpose.srcAll_of_map w8_map
public theorem w4_src : Transpose.SrcAll w4.S0 704 704 = true := Transpose.srcAll_of_map w4_map
public theorem w2_src : Transpose.SrcAll w2.S0 704 704 = true := Transpose.srcAll_of_map w2_map
public theorem w1_src : Transpose.SrcAll w1.S0 704 704 = true := Transpose.srcAll_of_map w1_map
public theorem wFix_src : Transpose.SrcAll wFix.S0 96 704 = true := Transpose.srcAll_of_map wFix_map

/-- `chainSrc` on the leaves' maps. -/
def chainMap (z c : Nat) : Nat × Nat :=
  let p := permW mapFix z c
  let p := permW map1 p.1 p.2
  let p := permW map2 p.1 p.2
  let p := permW map4 p.1 p.2
  permW map8 p.1 p.2

theorem chainMap_lt (z c : Nat) : (chainMap z c).1 < 64 ∧ (chainMap z c).2 < 64 := permW_lt _ _ _

theorem chainSrc_map {z c : Nat} (hz : z < 64) (hc : c < 64) : chainSrc z c = chainMap z c := by
  simp only [chainSrc, chainMap]
  rw [(map_ok wFix_map hz hc).2, map_at w1_map (permW_lt _ _ _), map_at w2_map (permW_lt _ _ _),
    map_at w4_map (permW_lt _ _ _), map_at w8_map (permW_lt _ _ _)]

/-- The maps of the gather and the stages compose to the transpose. -/
def TransposeMap : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    permW mapG (chainMap z c).1 (chainMap z c).2 == (c, z)

theorem transposeMap_ok : TransposeMap = true := by heavy_decide

public theorem transpose_ok : TransposeOk = true :=
  List.all_eq_true.mpr fun z hz ↦ List.all_eq_true.mpr fun c hc ↦ by
    have h : (permW mapG (chainMap z c).1 (chainMap z c).2 == (c, z)) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp transposeMap_ok z hz) c hc
    have hb := chainMap_lt z c
    show (decide ((chainSrc z c).1 < 64) && decide ((chainSrc z c).2 < 64) &&
      gatherSrc wG.S0 (chainSrc z c).1 (chainSrc z c).2 == (c, z)) = true
    rw [chainSrc_map (List.mem_range.mp hz) (List.mem_range.mp hc), map_at wG_map hb, h,
      decide_eq_true hb.1, decide_eq_true hb.2]
    rfl

/-- The gather's leaf: RAX and R14 the ghosts, RSI `RAX + 1`, the callee-saved rest kept. -/
public theorem wG_regs : wG.S0.reg .rax = some (.var 18) ∧ wG.S0.reg .r14 = some (.var 19) ∧
    wG.S0.reg .rsi = some (.bin .add .W64 (.var 18) (.lit 1)) ∧
    Transpose.Keeps wG.S0 [.rbx, .rbp, .r12, .r13, .r15] = true := by heavy_decide

public theorem w8_keeps : Transpose.Keeps w8.S0 keepRegs = true := by heavy_decide
public theorem w4_keeps : Transpose.Keeps w4.S0 keepRegs = true := by heavy_decide
public theorem w2_keeps : Transpose.Keeps w2.S0 keepRegs = true := by heavy_decide
public theorem w1_keeps : Transpose.Keeps w1.S0 keepRegs = true := by heavy_decide

/-- The fix's leaf: the registers kept, RCX the frame word at `48` (the column's address), RSI
stored at the frame word `88`. -/
public theorem wFix_regs : Transpose.Keeps wFix.S0 keepRegs = true ∧ wFix.S0.reg .rcx = some (.load 0 48 8) ∧
    loadSym wFix.S0.mem 0 88 8 = .reg .rsi := by heavy_decide

end ProverAsm.Witness.X64.Lanes
