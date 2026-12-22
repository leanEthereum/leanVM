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

@[expose] public section

/-- `WORKER_ID · width`, the remaining slots `len - WORKER_ID · width`, and the chunk's length
`min (len - WORKER_ID · width) width`, as `b1` computes them. -/
def prodS : Sym := .bin .mul .W64 (.load 3 0 8) (.load 2 8 8)
def remS : Sym := .bin .sub .W64 (.load 2 16 8) prodS
def minS : Sym := .ite (.not (.cmp .ult .W64 remS (.load 2 8 8))) (.load 2 8 8) remS

/-- The registers every part keeps but where it says otherwise. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

end

public section

theorem e0_out : e0.exit = .call "__tls_get_addr@PLT" ∧ e0.out.reg .rbx = some (.reg .rdx) ∧
    e0.out.reg .rdi = some (.label ProverAsm.Runtime.mleTlsIndex) ∧ e0.out.reg .rsp = some (.ptr 0 8) ∧
    e0.out.reg .r12 = some (.load 1 0 8) ∧ e0.out.reg .r14 = some (.ptr 1 0) ∧
    e0.out.reg .r15 = some (.reg .rsi) ∧ keepsAll e0.out [.rbp, .r13] = true ∧
    e0.out.mem = [⟨0, 8, 8, .retAddr⟩, ⟨0, 104, 8, .reg .rbx⟩, ⟨0, 112, 8, .reg .r12⟩,
      ⟨0, 120, 8, .reg .r13⟩, ⟨0, 128, 8, .reg .r14⟩, ⟨0, 136, 8, .reg .r15⟩,
      ⟨0, 144, 8, .reg .rbp⟩] := by decide +kernel

theorem p1_out : p1.exit = .cond (.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)) label_10 ∧
    p1.out.reg .rax = some prodS ∧ keepsAll p1.out [.rbx, .rbp, .r13, .r15] = true ∧
    p1.out.reg .rsp = some (.ptr 0 16) ∧ p1.out.reg .r12 = some (.ptr 2 0) ∧
    p1.out.reg .r14 = some (.ptr 1 0) ∧ p1.out.mem = [] := by decide +kernel

theorem p2_exit : p2.exit = .cond (.not (.cmp .ult .W64 (.reg .r15) (.reg .rbx))) label_9 := by
  decide +kernel

theorem p3_exit : p3.exit =
    .cond (.cmp .eq .W8 (.bin .and .W8 (.load 5 0 8) (.lit 1)) (.lit 0)) label_3 := by
  decide +kernel

theorem p4_out : p4.exit = .call ProverAsm.Runtime.mleEval ∧ p4.out.reg .rdx = some (.reg .r15) ∧
    p4.out.reg .rsi = some (.load 4 0 8) ∧ p4.out.reg .rdi = some (.ptr 0 32) ∧
    p4.out.reg .rsp = some (.ptr 0 8) ∧ p4.out.reg .rbp = some (.load 5 0 8) ∧
    p4.out.reg .r12 = some slotA ∧ p4.out.reg .r13 = some (.load 5 24 8) ∧
    p4.out.reg .r14 = some (.load 4 0 8) ∧ keepsAll p4.out [.rbx, .r15] = true ∧
    p4.out.mem = [⟨0, 8, 8, .retAddr⟩, ⟨0, 24, 8, .load 5 16 8⟩, ⟨0, 16, 8, .load 5 8 8⟩,
      ⟨0, 72, 8, .bin .add .W64 (.reg .r15) (.lit 1)⟩, ⟨5, 0, 8, .lit 0⟩] := by decide +kernel

theorem p7_out : p7.exit = .call ProverAsm.Runtime.mleEval ∧ p7.out.reg .rdx = some (.reg .r15) ∧
    p7.out.reg .rsi = some (.load 4 0 8) ∧ p7.out.reg .rdi = some (.ptr 0 80) ∧
    p7.out.reg .rsp = some (.ptr 0 8) ∧ p7.out.reg .rbp = some (.load 5 0 8) ∧
    p7.out.reg .r12 = some slotA ∧ p7.out.reg .r13 = some (.load 5 24 8) ∧
    p7.out.reg .r14 = some (.load 4 0 8) ∧ keepsAll p7.out [.rbx, .r15] = true ∧
    p7.out.mem = [⟨0, 8, 8, .retAddr⟩, ⟨0, 72, 8, .bin .add .W64 (.reg .r15) (.lit 1)⟩,
      ⟨5, 0, 8, .lit 0⟩] := by decide +kernel

theorem q5_out : q5.exit = .cond (.not (.cmp .eq .W64 (.load 0 72 8) (.reg .rbx))) label_6 ∧
    q5.out.reg .rdx = some (.load 0 72 8) ∧ q5.out.reg .rsp = some (.ptr 0 16) ∧
    q5.out.reg .rbp = some (.lit 1) ∧
    q5.out.reg .r13 = some (.bin .xor .W64 (.reg .r13) (.load 0 48 8)) ∧
    keepsAll q5.out [.rbx, .r12, .r14, .r15] = true ∧ q5.out.mem = [] ∧
    q5.out.vreg .mm0 = some [.bin .xor .W64 (.load 0 16 8) (.load 0 32 8),
      .bin .xor .W64 (.load 0 24 8) (.load 0 40 8)] := by decide +kernel

theorem q6_out : q6.exit = .jump label_9 ∧ q6.out = noneS := by decide +kernel

theorem q8_out : q8.exit = .cond (.cmp .eq .W64 (.load 0 72 8) (.reg .rbx)) label_9 ∧
    q8.out.reg .rdx = some (.load 0 72 8) ∧ q8.out.reg .rsp = some (.ptr 0 16) ∧
    q8.out.reg .rbp = some (.lit 1) ∧ q8.out.reg .r13 = some (.load 0 96 8) ∧
    keepsAll q8.out [.rbx, .r12, .r14, .r15] = true ∧ q8.out.mem = [] ∧
    q8.out.vreg .mm0 = some [.load 0 80 8, .load 0 88 8] := by decide +kernel

theorem q9_out : q9.exit = .fall ∧ q9.out.reg .rsp = some (.ptr 0 16) ∧
    q9.out.reg .r15 = some (.ptr 0 32) ∧
    keepsAll q9.out [.rdx, .rbx, .rbp, .r12, .r13, .r14] = true ∧
    q9.out.mem = [⟨0, 64, 8, .reg .r12⟩] ∧ q9.out.vregs = [] := by decide +kernel

theorem q10_out : q10.exit = .call ProverAsm.Runtime.mleEval ∧ q10.out.reg .rsi = some (.reg .r14) ∧
    q10.out.reg .rdi = some (.ptr 0 32) ∧ q10.out.reg .rsp = some (.ptr 0 8) ∧
    q10.out.reg .r12 = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧ q10.out.reg .r15 = some (.ptr 0 32) ∧
    keepsAll q10.out [.rdx, .rbx, .rbp, .r13, .r14] = true ∧
    q10.out.mem = [⟨0, 8, 8, .retAddr⟩, ⟨0, 24, 8, .vreg .mm0 1⟩, ⟨0, 16, 8, .vreg .mm0 0⟩] := by
  decide +kernel

theorem q11_out : q11.exit = .cond (.not (.cmp .eq .W64 (.reg .rbx) (.reg .r12))) label_7 ∧
    q11.out.reg .rdx = some (.reg .r12) ∧ q11.out.reg .rsp = some (.ptr 0 16) ∧
    q11.out.reg .r13 = some (.bin .xor .W64 (.reg .r13) (.load 0 48 8)) ∧
    keepsAll q11.out [.rbx, .rbp, .r12, .r14, .r15] = true ∧ q11.out.mem = [] ∧
    q11.out.vreg .mm0 = some [.bin .xor .W64 (.load 0 16 8) (.load 0 32 8),
      .bin .xor .W64 (.load 0 24 8) (.load 0 40 8)] := by decide +kernel

theorem q12_out : q12.exit = .fall ∧ q12.out.reg .rsp = some (.ptr 0 16) ∧
    q12.out.reg .r12 = some (.load 0 64 8) ∧ keepsAll q12.out [.rbx, .rbp, .r13, .r14, .r15] = true ∧
    q12.out.mem = [] ∧ q12.out.vregs = [] := by decide +kernel

theorem q13_out : q13.exit = .ret (.load 0 152 8) ∧ q13.out.reg .rbx = some (.load 0 104 8) ∧
    q13.out.reg .rsp = some (.ptr 0 160) ∧ q13.out.reg .rbp = some (.load 0 144 8) ∧
    q13.out.reg .r12 = some (.load 0 112 8) ∧ q13.out.reg .r13 = some (.load 0 120 8) ∧
    q13.out.reg .r14 = some (.load 0 128 8) ∧ q13.out.reg .r15 = some (.load 0 136 8) ∧
    q13.out.mem = [⟨1, 24, 8, .reg .r13⟩, ⟨1, 16, 8, .vreg .mm0 1⟩, ⟨1, 8, 8, .vreg .mm0 0⟩,
      ⟨1, 0, 8, .reg .rbp⟩] := by decide +kernel

end

end ProverX64V3Clmul.Pool.MleEvalPar
