module

public import ProverX64V3Clmul.Ntt.HandOver.Site
public import ProverX64V3Clmul.Ntt.Transform.Sites
public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Ntt.HandOver.Site
public meta import ProverX64V3Clmul.Ntt.Transform.Sites
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# `transform`'s copy of `hand_over`'s task loop: the walks

`transform` inlines `hand_over`'s closure on its inline path (`hoK`, directives 1356 to 1413): from
the inline path's head (1356, RSP the kit's frame's `16`), no task to the clear (1414), else RBX the
environment's words (the frame's word at the kit's `184`, `168(%rsp)`), R15 the task `0`, to the
loop's head (1362). The loop is `HoSite`'s (`inlSite`): the task R15, the claim's end R14, the
environment's words RBX, the task incremented after the sink's call (1411); the chunk `0`'s panic at
1903; after the last task the clear (1414, `hiClr`, the kit's `clrS`) to the dispatch's end (1417).

The loop's frame region is the kit's frame from its `8`, `16` bytes: the sink's call's return address
at its `0`, and the word the panic's block reads at RSP (1905, the kit's `16`). The loop (1362 to 1413)
makes no RSP-relative access; the captures in `transform`'s frame (from the kit's `96`) are the job's
regions, apart from this region.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.Transform (hoK jt stopSites)
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

set_option Elab.async false

@[expose] public section

/-- `transform`'s copy of the loop. -/
def inlSite : HoSite where
  head := 1362
  d64 := 1375
  d32 := 1393
  ret := 1411
  exit := 1414
  panic := 1903
  panicRet := 1907
  fsz := 16
  cR := .r15
  bR := .r14
  eR := .rbx
  inc := false

/-- The loop's walks' cuts: its head, the panic's block and the clear. -/
def inlCuts : List Nat := [1362, 1903, 1414]

/-- The clear's walk's cuts: the dispatch's end, the stop sites, the slow paths' blocks. -/
def clrCuts : List Nat := [1417] ++ stopSites ++ (jt.map Prod.snd).filter (1497 ≤ ·)

end

public section

theorem code_1375 : AdditiveNttF64Transform.code[1375]? = some (divDir .W64 .r8) := by decide +kernel
theorem code_1393 : AdditiveNttF64Transform.code[1393]? = some (divDir .W32 .r8) := by decide +kernel

end

sym_walk hiEntry := run code jt inlCuts 1356 (inlS 640)
sym_walk hiHead := run code jt inlCuts 1362 inlSite.headS
sym_walk hiD64 := run code jt inlCuts 1376 (afterDiv 0 1 hiHead.S2)
sym_walk hiD32 := run code jt inlCuts 1394 (afterDiv 0 1 hiHead.S1)
sym_walk hiRet := run code jt inlCuts 1411 inlSite.retS
sym_walk hiPanic := run code jt inlCuts 1903 inlSite.retS
sym_walk hiClr := run code jt clrCuts 1414 (clrS hoK [])

public section

/-- **The loop's walks in `transform`.** -/
def inlCode : HoCode code inlSite where
  jt := jt
  cuts := inlCuts
  sP := hiHead.S0
  s32 := hiHead.S1
  s64 := hiHead.S2
  wH := hiHead
  okH := by decide +kernel
  c64 := code_1375
  c32 := code_1393
  lv64 := (run code jt inlCuts 1376 (afterDiv 0 1 hiHead.S2)).getD []
  w64 := hiD64.trans (by rw [hiD64]; rfl)
  ok64 := by rw [hiD64]; decide +kernel
  lv32 := (run code jt inlCuts 1394 (afterDiv 0 1 hiHead.S1)).getD []
  w32 := hiD32.trans (by rw [hiD32]; rfl)
  ok32 := by rw [hiD32]; decide +kernel
  lvR := (run code jt inlCuts 1411 inlSite.retS).getD []
  wR := hiRet.trans (by rw [hiRet]; rfl)
  okR := by rw [hiRet]; decide +kernel
  lvP := (run code jt inlCuts 1903 inlSite.retS).getD []
  wP := hiPanic.trans (by rw [hiPanic]; rfl)
  okP := by rw [hiPanic]; decide +kernel
  okS := by decide

/-- The inline path's head: no write, RSP the frame's `16`, RBP and R14 kept; to the loop's head
RBX the frame's word at `184`, R15 `0`. -/
theorem inlEntry_ok : hiEntry.S0.mem = [] ∧ hiEntry.S0.reg .rsp = some (.ptr 0 16) ∧
    hiEntry.S1.mem = [] ∧ hiEntry.S1.reg .rsp = some (.ptr 0 16) ∧
    hiEntry.S1.reg .rbx = some (.load 0 184 8) ∧ hiEntry.S1.reg .r15 = some (.lit 0) ∧
    hiEntry.S1.reg .r14 = some (.reg .r14) ∧ hiEntry.S0.reg .rbp = some (.reg .rbp) ∧
    hiEntry.S1.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- The clear's walk: the kit's checks, RBP kept. -/
theorem clr_ok : clrOk hoK [(.rbp, .kept .rbp)] ((run code jt clrCuts 1414 (clrS hoK [])).getD []) = true := by
  rw [hiClr]; decide +kernel

end

end ProverX64V3Clmul.Ntt.HandOver
