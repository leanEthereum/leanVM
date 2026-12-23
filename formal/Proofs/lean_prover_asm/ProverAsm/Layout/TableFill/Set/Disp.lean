module

public import ProverAsm.Layout.TableFill.Set.Cuts
public meta import ProverAsm.Layout.TableFill.Set.Cuts
public import ProverX64V3Clmul.Runtime.DispKit.Spec
public meta import ProverX64V3Clmul.Runtime.DispKit.Spec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill

/-!
# `SetTable::fill`'s dispatch: the kit's site

`SET`'s dispatch (`FillCtx::runs`' inlined `parallel::for_each_chunk`, directives 266 to 400) as lane B's kit's site
(`DispSite`, `ProverX64V3Clmul.DispKit`): the head at `IN_TASK`'s test (266, RSP 16 into the kit's frame, which runs
from 16 bytes below RSP to the return address, `2368` bytes), the task count in R15 and the height in R14, which the
inline path tests (390); `IN_TASK`'s address in RBP from the head to the clear (399); the dispatch lock's address at
RSP + 8 (the kit's `24`), the poison flag at RSP (`16`); the job's environment at RSP + 40 (`56`).

The walks and their checks: the head's (`setH`), the wake loop's through `syscall`'s GOT slot (`setW`), the inline
path's and the clear's (`setI`).
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.WakeLoop
open ProverX64V3Clmul.Witness.TableFill (code)

set_option Elab.async false

@[expose] public section

/-- **`SET`'s dispatch site.** -/
def setK : DispSite where
  head := 266
  inl := 390
  back := 322
  tback := 398
  clear := 398
  done := 400
  fsz := 2368
  itS := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)
  nS := .reg .r15
  data := 56
  vt := ProverAsm.Statement.Build.X64.setFillVtableLabel
  tramp := (ProverAsm.Statement.Build.X64.tableFillVtables.getD 1 default).2
  slots := [(24, 8, .lock), (16, 4, .zero)]
  hslots := []
  callRegs := [(.rbp, .it)]
  outRegs := []
  headRegs := []
  itO := 0
  itRegs := [.rbp]
  cI := .cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)
  zR := [(.r14, .reg .r14)]

/-- The head's registers at the inline path and the pool: the count, the height, `IN_TASK`'s address. -/
def setRs : List (Reg64 × Sym) := [(.r15, .reg .r15), (.r14, .reg .r14), (.rbp, setK.itS)]

/-- The wake loop's registers: the counter RBX, the workers' bytes R15, the workers R13, the `Pool` R14 and
`IN_TASK`'s address RBP kept. -/
def setR : WakeRegs := ⟨.rbx, .r15, .r13, .rbp, [.r14, .rbp]⟩

/-- The walks' cuts: the site's, the stops and the slow paths. -/
abbrev dCuts (l : List Nat) : List Nat := l ++ stops ++ (jt.map Prod.snd).filter (439 ≤ ·)

sym_walk dHead := run code jt (dCuts [390, 280]) 266 setK.headS
sym_walk dWHead := run code jt (dCuts [419, 318, 426]) 419 setR.wakeS
sym_walk dWPark := run code jt (dCuts [419, 318, 426]) 426 setR.parkSG
sym_walk dWBack := run code jt (dCuts [419, 318, 426]) 438 (init [])
sym_walk dInl := run code jt (dCuts [398, 400]) 390 (inlS 2368)
sym_walk dClr := run code jt (dCuts [398, 400]) 398 (clrS setK [.rbp])

variable [Kraken.Labels]

/-- **The head's walk.** -/
def setH : HeadCode code setK setRs where
  jt := jt
  cuts := dCuts [390, 280]
  sIT := 462
  sTopo := 468
  pool := 280
  cN := .cmp .ult .W64 (.reg .r15) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := dHead.S0
  s1 := dHead.S1
  s2 := dHead.S2
  s3 := dHead.S3
  s4 := dHead.S3
  wH := dHead
  cN_eval := fun env n hn h ↦ by
    show CmpOp.apply .ult .W64 ((Sym.reg .r15).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.reg .r15).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]
  cT_eval := fun env perf eff hp he ↦ by
    have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
        BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
      show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
      rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      simp
    show (CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 _ (BitVec.ofNat 64 1)) = _
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  ok := by decide +kernel

/-- **The wake loop**, through `syscall`'s GOT slot. -/
def setW : WakeCodeG code setR where
  jt := jt
  cuts := dCuts [419, 318, 426]
  head := 419
  park := 426
  back := 438
  done := 318
  h0 := dWHead.S0
  h1 := dWHead.S1
  h2 := dWHead.S2
  wH_eq := dWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := dWPark.S0
  p1 := dWPark.S1
  wP_eq := dWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := dWBack.S0
  wO_eq := dWBack
  o0_S := by decide +kernel
  saved := by decide

/-- A walk's leaves. -/
def lvOf : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

/-- **The inline path and the clear.** -/
def setI : InlCode code setK setRs where
  jt := jt
  cuts := dCuts [398, 400]
  tr := [(.rbp, .it), (.r14, .kept .r14), (.r15, .kept .r15)]
  itR := [.rbp]
  lvI := lvOf (run code jt (dCuts [398, 400]) 390 (inlS 2368))
  wI := dInl.trans (by rw [dInl]; rfl)
  okI := by rw [dInl]; decide +kernel
  lvT := lvOf (run code jt (dCuts [398, 400]) 398 (clrS setK [.rbp]))
  wT := dClr.trans (by rw [dClr]; rfl)
  okT := by rw [dClr]; decide +kernel
  lvE := lvOf (run code jt (dCuts [398, 400]) 398 (clrS setK [.rbp]))
  wE := dClr.trans (by rw [dClr]; rfl)
  okE := by rw [dClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverAsm.Layout.TableFill.Set
