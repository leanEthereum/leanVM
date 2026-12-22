module

public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1
public import ProverAsm.Runtime.Sites.MleEvalParSite

/-!
# The trampoline's blocks, run by the symbolic executor (x86-64)

`mle_eval_par`'s trampoline (`Closure0Closure1`), its blocks, each from a fresh environment of the
machine state at its start. Region 0 is the frame: the 152 bytes below the entry's RSP and the
return address, its base 16-aligned (the entry's RSP is 8 modulo 16), so that the `vmovaps` spills
at RSP and RSP + 64 are aligned (`alignFact`).

- `b0` (`e0`): the six pushes and the 88 bytes of locals, `stop` in RBX, `start` in R15, the
  environment in R14, its first word (the slots' view `s`) in R12, then the call of
  `__tls_get_addr` with the `tls_index` of `WORKER_ID` in RDI. Region 1 the environment's two
  words.
- After the call (`backS`): region 2 the view `s` (its base, width and length), region 3 the
  thread's `WORKER_ID` (at RAX + `WORKER_ID@DTPOFF`), region 4 the closures' word `cl`, region 5
  the worker's slot. `b1` (`p1`): the worker's chunk of the slots, empty to the panic (`L10`);
  `b2` (`p2`): the slot taken (its tag word in RBP, its value in XMM0 and R13, the tag cleared),
  the captures `mc` in R14, `start ≥ stop` to the epilogue (`L9`); `b3` (`p3`): `start + 1`
  spilled, the tag's low bit; `b4` (`p4`, tag set) and `b7` (`p7`, tag clear): the call of the
  row evaluation on row `start`, its output at RSP + 16 or RSP + 64.
- After a call (`frS`): `b5` (`q5`) and `b8` (`q8`) fold the first row's value into the slot's,
  or take it; `b6` (`q6`) jumps to the epilogue; `b9` (`q9`) spills R12, R15 the output's slot;
  `b10` (`q10`, the loop's head) calls the evaluation on the next row; `b11` (`q11`) folds its
  value and loops; `b12` (`q12`) reloads R12.
- `b13` (`q13`, `exitS`): the slot put back, the pops, `ret`.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure1
open ProverAsm.Runtime (mleWorkerDtpoff)

@[expose] public section

/-- At the entry: region 0 the frame (RSP at its offset 152), region 1 the environment's two
words. -/
def entryS : SState := initRo [1] [160, 16] [(.rsp, .ptr 0 152), (.rdi, .ptr 1 0)]

/-- The slot's address, as `b2` computes it: the slots' base plus `WORKER_ID · width · 128`. -/
def slotA : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)) (.lit 7))

/-- After `__tls_get_addr`: the frame (RSP at 16, 16-aligned), the environment (R14), the view
(R12), `WORKER_ID` at RAX plus its `@DTPOFF`, the word `cl`, the slot. -/
def backS : SState :=
  initRo [1, 2, 3, 4] [160, 16, 24, 8, 8, 32] [(.rsp, .ptr 0 16), (.r14, .ptr 1 0), (.r12, .ptr 2 0)]
    [] [alignFact 0 16]
    [(.bin .add .W64 (.reg .rax) (.label mleWorkerDtpoff), 3, 0), (.load 1 8 8, 4, 0), (slotA, 5, 0)]

/-- After a call of the row evaluation: the frame, RSP at 16. -/
def frS : SState := init [160] [(.rsp, .ptr 0 16)] [] [alignFact 0 16]

/-- At the loop's head (`L7`): the frame, R15 the output's slot, XMM0's lanes its atoms. -/
def loopS : SState :=
  (init [160] [(.rsp, .ptr 0 16), (.r15, .ptr 0 32)] [] [alignFact 0 16]).setVReg .mm0
    (mkLanes 8 (.vreg .mm0))

/-- At the epilogue (`L9`): the frame, region 1 the slot (R12), XMM0's lanes its atoms. -/
def exitS : SState :=
  (init [160, 32] [(.rsp, .ptr 0 16), (.r12, .ptr 1 0)]).setVReg .mm0 (mkLanes 8 (.vreg .mm0))

/-- No region. -/
def noneS : SState := init []

end

set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part p1 := exec b1 backS
sym_part p2 := exec b2 p1.out
sym_part p3 := exec b3 p2.out
sym_part p4 := exec b4 p3.out
sym_part p7 := exec b7 p3.out
sym_part q5 := exec b5 frS
sym_part q6 := exec b6 noneS
sym_part q8 := exec b8 frS
sym_part q9 := exec b9 frS
sym_part q10 := exec b10 loopS
sym_part q11 := exec b11 frS
sym_part q12 := exec b12 frS
sym_part q13 := exec b13 exitS

end ProverX64V3Clmul.Pool.MleEvalPar
