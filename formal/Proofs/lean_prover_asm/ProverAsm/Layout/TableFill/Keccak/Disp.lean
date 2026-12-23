module

public import ProverAsm.Layout.TableFill.Keccak.Cuts
public meta import ProverAsm.Layout.TableFill.Keccak.Cuts
public import ProverX64V3Clmul.Runtime.DispKit.Spec
public meta import ProverX64V3Clmul.Runtime.DispKit.Spec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4

/-!
# `KeccakTable::fill`'s dispatch: the kit's site

`KECCAK`'s dispatch (`FillCtx::runs`' inlined `parallel::for_each_chunk`, directives 105 to 236) as lane B's kit's
site (`DispSite`, `ProverX64V3Clmul.DispKit`): the head at `IN_TASK`'s test (105, RSP 16 into the kit's frame, which
runs from 16 bytes below RSP to the return address, `72480` bytes), the task count in R15 and the height in R13, which
the inline path tests (227); `IN_TASK`'s address in RBP from the head to the clear (235); the dispatch lock's address
at RSP + 8 (the kit's `24`), the poison flag at RSP + 4 (`20`); the job's environment at RSP + 2264 (`2280`).

The walks and their checks: the head's (`keccakH`), the wake loop's through `syscall`'s GOT slot (`keccakW`), the
inline path's and the clear's (`keccakI`), the pool path's (`keccakD`, the kit's `DispCode`).
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.WakeLoop
open ProverX64V3Clmul.Witness.TableFill4 (code)

set_option Elab.async false

@[expose] public section

/-- **`KECCAK`'s dispatch site.** -/
def keccakK : DispSite where
  head := 105
  inl := 227
  back := 159
  tback := 234
  clear := 234
  done := 236
  fsz := 72480
  itS := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)
  nS := .reg .r15
  data := 2280
  vt := ProverAsm.Statement.Build.X64.keccakFillVtableLabel
  tramp := (ProverAsm.Statement.Build.X64.tableFillVtables.getD 4 default).2
  slots := [(24, 8, .lock), (20, 4, .zero)]
  hslots := []
  callRegs := [(.rbp, .it)]
  outRegs := []
  headRegs := []
  itO := 0
  itRegs := [.rbp]
  cI := .cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)
  zR := [(.r13, .reg .r13)]

/-- The head's registers at the inline path and the pool: the count, the height (R13), `IN_TASK`'s address. -/
def keccakRs : List (Reg64 × Sym) := [(.r15, .reg .r15), (.r13, .reg .r13), (.rbp, keccakK.itS)]

/-- The wake loop's registers: the counter RBX, the workers' bytes R15, the workers R13, the `Pool` R14 and
`IN_TASK`'s address RBP and `CLOSED` R12 kept. -/
def keccakR : WakeRegs := ⟨.rbx, .r15, .r13, .rbp, [.r14, .rbp, .r12]⟩

/-- The walks' cuts: the site's, the stops, `resume_unwind`'s call (225) and the slow paths. -/
abbrev dCuts (l : List Nat) : List Nat := l ++ stops ++ [225] ++ (jt.map Prod.snd).filter (273 ≤ ·)

sym_walk dHead := run code jt (dCuts [227, 119]) 105 keccakK.headS
sym_walk dWHead := run code jt (dCuts [254, 156, 261]) 254 keccakR.wakeS
sym_walk dWPark := run code jt (dCuts [254, 156, 261]) 261 keccakR.parkSG
sym_walk dWBack := run code jt (dCuts [254, 156, 261]) 272 (init [])
sym_walk dInl := run code jt (dCuts [234, 236]) 227 (inlS 72480)
sym_walk dClr := run code jt (dCuts [234, 236]) 234 (clrS keccakK [.rbp])

/-- The pool path's cuts: the wake loop's setup, `drain`'s call, the wake loop, the join's `CLOSED` loop, its
`exited` wait, the release, the clear. -/
abbrev pCuts : List Nat := dCuts [244, 156, 254, 161, 172, 177, 236]

sym_walk dLock := run code jt pCuts 119 (lockS 72480)
sym_walk dSetup := run code jt pCuts 244 (wake0S .r14)
sym_walk dCall := run code jt pCuts 156 (callS 72480)
sym_walk dJoin := run code jt pCuts 159 (joinS .r14)
sym_walk dClose := run code jt pCuts 161 (joinS .r14)
sym_walk dUn := run code jt pCuts 177 (unS 72480 0 24 .r14 [.rbp] true)

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The head's leaves at the inline path and `POOL`'s test. -/
theorem dHead_ok : leafOk keccakK keccakRs dHead.S2 = true ∧ leafOk keccakK keccakRs dHead.S3 = true ∧
    leafOk keccakK keccakRs dHead.S3 = true := by
  decide +kernel

/-- **The head's walk.** -/
def keccakH : HeadCode code keccakK keccakRs where
  jt := jt
  cuts := dCuts [227, 119]
  sIT := 296
  sTopo := 301
  pool := 119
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
  ok := dHead_ok

/-- **The wake loop**, through `syscall`'s GOT slot. -/
def keccakW : WakeCodeG code keccakR where
  jt := jt
  cuts := dCuts [254, 156, 261]
  head := 254
  park := 261
  back := 272
  done := 156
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
def keccakI : InlCode code keccakK keccakRs where
  jt := jt
  cuts := dCuts [234, 236]
  tr := [(.rbp, .it), (.r13, .kept .r13), (.r15, .kept .r15)]
  itR := [.rbp]
  lvI := lvOf (run code jt (dCuts [234, 236]) 227 (inlS 72480))
  wI := dInl.trans (by rw [dInl]; rfl)
  okI := by rw [dInl]; decide +kernel
  lvT := lvOf (run code jt (dCuts [234, 236]) 234 (clrS keccakK [.rbp]))
  wT := dClr.trans (by rw [dClr]; rfl)
  okT := by rw [dClr]; decide +kernel
  lvE := lvOf (run code jt (dCuts [234, 236]) 234 (clrS keccakK [.rbp]))
  wE := dClr.trans (by rw [dClr]; rfl)
  okE := by rw [dClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide


end

end ProverAsm.Layout.TableFill.Keccak
