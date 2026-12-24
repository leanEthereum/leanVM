module

public import ProverAsm.Layout.TableFill.Jump.Cuts
public meta import ProverAsm.Layout.TableFill.Jump.Cuts
public import ProverX64V3Clmul.Runtime.DispKit.Spec
public meta import ProverX64V3Clmul.Runtime.DispKit.Spec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3

/-!
# `JumpTable::fill`'s dispatch: the kit's site

`JUMP`'s dispatch (`FillCtx::runs`' inlined `parallel::for_each_chunk`, directives 356 to 487) as lane B's kit's
site (`DispSite`, `ProverX64V3Clmul.DispKit`), as `SET`'s (`Set.setK`) but for its frame and its slots: the head at
`IN_TASK`'s test (356, RSP 16 into the kit's frame, which runs from 16 bytes below RSP to the return address, `7680`
bytes), the task count in R15 and the height in R14, which the inline path tests (478); `IN_TASK`'s address in RBP
from the head to the clear (485); the dispatch lock's address at RSP + 16 (the kit's `32`), the poison flag at
RSP + 8 (`24`); the job's environment at RSP + 4024 (`4040`), which the pool path publishes from R12
(`dataR`).

The walks and their checks: the head's (`jumpH`), the wake loop's through `syscall`'s GOT slot (`jumpW`), the inline
path's and the clear's (`jumpI`), the pool path's (`jumpD`, the kit's `DispCode`).
-/

namespace ProverAsm.Layout.TableFill.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.WakeLoop
open ProverX64V3Clmul.Witness.TableFill3 (code)

set_option Elab.async false

@[expose] public section

/-- **`JUMP`'s dispatch site.** -/
def jumpK : DispSite where
  head := 356
  inl := 478
  back := 410
  tback := 485
  clear := 485
  done := 487
  fsz := 7680
  itS := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)
  nS := .reg .r15
  data := 4040
  dataR := some .r12
  vt := ProverAsm.Statement.Build.X64.jumpFillVtableLabel
  tramp := (ProverAsm.Statement.Build.X64.tableFillVtables.getD 3 default).2
  slots := [(32, 8, .lock), (24, 4, .zero)]
  hslots := []
  callRegs := [(.rbp, .it)]
  outRegs := []
  headRegs := [(.r12, .lea 4040)]
  itO := 0
  itRegs := [.rbp]
  cI := .cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)
  zR := [(.r14, .reg .r14)]

/-- The head's registers at the inline path and the pool: the count, the height, `IN_TASK`'s address. -/
def jumpRs : List (Reg64 × Sym) := [(.r15, .reg .r15), (.r14, .reg .r14), (.rbp, jumpK.itS)]

/-- The wake loop's registers: the counter RBX, the workers' bytes R15, the workers R13, the `Pool` R14 and
`IN_TASK`'s address RBP and `CLOSED` R12 kept. -/
def jumpR : WakeRegs := ⟨.rbx, .r15, .r13, .rbp, [.r14, .rbp, .r12]⟩

/-- The pool's panic calls, none reached (the kit's `lockBad`, `unlockBad`): `resume_unwind` (476), the poisoned
locks' `unwrap_failed` (582, 612), no worker's `slice_index_fail` (589). -/
def poolPanics : List Nat := [476, 582, 589, 612]

/-- The walks' cuts: the site's, the panic calls and the slow paths. -/
abbrev dCuts (l : List Nat) : List Nat := l ++ panicCalls ++ poolPanics ++ (jt.map Prod.snd).filter (524 ≤ ·)

sym_walk dHead := run code jt (dCuts [478, 370]) 356 jumpK.headS
sym_walk dWHead := run code jt (dCuts [505, 407, 512]) 505 jumpR.wakeS
sym_walk dWPark := run code jt (dCuts [505, 407, 512]) 512 jumpR.parkSG
sym_walk dWBack := run code jt (dCuts [505, 407, 512]) 523 (init [])
sym_walk dInl := run code jt (dCuts [485, 487]) 478 (inlS 7680)
sym_walk dClr := run code jt (dCuts [485, 487]) 485 (clrS jumpK [.rbp])

/-- The pool path's cuts: the wake loop's setup, `drain`'s call, the wake loop, the join's `CLOSED` loop, its
`exited` wait, the release, the clear. -/
abbrev pCuts : List Nat := dCuts [495, 407, 505, 412, 423, 428, 487]

sym_walk dLock := run code jt pCuts 370 (lockS 7680)
sym_walk dSetup := run code jt pCuts 495 (wake0S .r14)
sym_walk dCall := run code jt pCuts 407 (callS 7680)
sym_walk dJoin := run code jt pCuts 410 (joinS .r14)
sym_walk dClose := run code jt pCuts 412 (joinS .r14)
sym_walk dUn := run code jt pCuts 428 (unS 7680 0 32 .r14 [.rbp] true)

variable [Kraken.Labels]

/-- **The head's walk.** -/
def jumpH : HeadCode code jumpK jumpRs where
  jt := jt
  cuts := dCuts [478, 370]
  sIT := 547
  sTopo := 552
  pool := 370
  cN := .cmp .ult .W64 (.reg .r15) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := dHead.S0
  s1 := dHead.S1
  s2 := dHead.S2
  s3 := dHead.S3
  s4 := dHead.S3
  wH := dHead
  cN_eval := fun _ env n hn h ↦ by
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
def jumpW : WakeCodeG code jumpR where
  jt := jt
  cuts := dCuts [505, 407, 512]
  head := 505
  park := 512
  back := 523
  done := 407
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
def jumpI : InlCode code jumpK jumpRs where
  jt := jt
  cuts := dCuts [485, 487]
  tr := [(.rbp, .it), (.r14, .kept .r14), (.r15, .kept .r15)]
  itR := [.rbp]
  lvI := lvOf (run code jt (dCuts [485, 487]) 478 (inlS 7680))
  wI := dInl.trans (by rw [dInl]; rfl)
  okI := by rw [dInl]; decide +kernel
  lvT := lvOf (run code jt (dCuts [485, 487]) 485 (clrS jumpK [.rbp]))
  wT := dClr.trans (by rw [dClr]; rfl)
  okT := by rw [dClr]; decide +kernel
  lvE := lvOf (run code jt (dCuts [485, 487]) 485 (clrS jumpK [.rbp]))
  wE := dClr.trans (by rw [dClr]; rfl)
  okE := by rw [dClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-- **`JUMP`'s dispatch on the pool's path**: the lock from `POOL`'s test (`370`) to the wake loop's setup (`495`), the
`Pool` in R14, the workers' bytes in R15, `IN_TASK`'s address in RBP kept, `CLOSED` in R12 from the lock on;
`drain`'s call (`407`, back at `410`); the join's `CLOSED` loop (`412`) and the release (`428`), the lock's address in
the frame word at `32`. -/
def jumpD : DispCode code jumpK where
  rs := jumpRs
  H := jumpH
  jt := jt
  cuts := pCuts
  pR := .r14
  lim := .r15
  kr := [.rbp]
  cR := .r12
  cSet := true
  wake0 := 495
  lvL := lvOf (run code jt pCuts 370 (lockS 7680))
  wL := dLock.trans (by rw [dLock]; rfl)
  okL := by rw [dLock]; decide +kernel
  R := jumpR
  Wk := .got jumpW
  lvS := lvOf (run code jt pCuts 495 (wake0S .r14))
  wS := dSetup.trans (by rw [dSetup]; rfl)
  okS := by rw [dSetup]; decide +kernel
  okKr := by decide
  lvC := lvOf (run code jt pCuts 407 (callS 7680))
  wC := dCall.trans (by rw [dCall]; rfl)
  okC := by rw [dCall]; decide +kernel
  cl := 412
  un := 428
  lockO := 32
  lvJ := lvOf (run code jt pCuts 410 (joinS .r14))
  wJ := dJoin.trans (by rw [dJoin]; rfl)
  okJ := by rw [dJoin]; decide +kernel
  lvCl := lvOf (run code jt pCuts 412 (joinS .r14))
  wCl := dClose.trans (by rw [dClose]; rfl)
  okCl := by rw [dClose]; decide +kernel
  lvU := lvOf (run code jt pCuts 428 (unS 7680 0 32 .r14 [.rbp] true))
  wU := dUn.trans (by rw [dUn]; rfl)
  okU := by rw [dUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide
  okCR2 := by decide

end

end ProverAsm.Layout.TableFill.Jump
