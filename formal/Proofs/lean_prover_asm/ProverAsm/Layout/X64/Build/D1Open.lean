module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `g_powers`' dispatch (D1): the window from the opening to `drain`'s call, and the wait (x86-64)

The certificates of the site in `cpu::prove_execution` that dispatches `g_powers`' job. The site holds the pool in
R13.

- The window: the opening store `movq $0, 256(%r13)` (259), the generation (260), `T` (261 to 267), the wake loop (540
  to 570, the
  read of a worker's flag at 552, its counter RBP up by 24 each round) and `drain`'s call (271). It reads and writes
  no slot of the frame.
- The wait: from `drain`'s return (272), the loop that closes `Pool::entry` (276 to 280), the spin on `Pool::exited`
  (287 to 291), to the locks' release
  (292), its `out`. It reads the frame's word at `192(%rsp)` (the execution's address) into R14.
-/

namespace ProverAsm.Layout.X64.Build.D1

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- **The window's certificate.** -/
def openCert : Open.Cert := ⟨271, 552, [.rbp], [], [], [(".LCpuProveExecution_216", 1341), (".LCpuProveExecution_79",
    540),
  (".LCpuProveExecution_36", 268), (".LCpuProveExecution_80", 547), (".LCpuProveExecution_81", 551)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : Open.St := Open.cutOf openCert code 60 259 (Open.openSt .r13 [] openCert)

/-- The callee-saved registers at `drain`'s call. -/
def openFin : Open.Vals := Open.finalsOf openCert code 60 [] openHead

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 272).take 21

/-- The checker's states of the wait. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .r13 [192] waitCode 20 (Quiet.start [])

/-- What the code after the wait uses, as at the call: RSP, the pool in R13, the buffer in R15. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.r13, .ini .r13 0), (.r15, .ini .r15 0), (.r14,
    .slot 0)]

/-- The site: its call entered at `m`, for the pool at `p`; its slot the frame's word at `192(%rsp)`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r13, [192]⟩

end

public section

/-! ## The window -/

/-- **The check accepts the window.** -/
theorem open_check : Open.check openCert openFin code openHead 60 259 (Open.openSt .r13 [] openCert) = true :=
    by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

/-- At `drain`'s call: R13 the pool, R15 (the buffer) and R12's loop register as the certificate says. -/
theorem open_fin : openFin.regs.lookup .r13 = some (.var 1) ∧ openFin.regs.lookup .r15 = some (.var 35) :=
    by decide +kernel

/-! ## The wait -/

theorem wait_check : Quiet.check .r13 [192] waitCode 20 (Quiet.start []) = true := by decide +kernel

/-- At `out` the wait is over, and those registers are as said. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 20) && (decide (x.1 ≠ 20) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[20 - 1]? = true := by decide +kernel

end

end ProverAsm.Layout.X64.Build.D1

#guard_axioms ProverAsm.Layout.X64.Build.D1.open_check
#guard_axioms ProverAsm.Layout.X64.Build.D1.wait_check
