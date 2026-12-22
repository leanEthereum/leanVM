module

public import Elf.X64.Sym.Cfg.Div

/-!
# Checks of the divisions' rules

`step_divRM` on `divl 8(%rsp)`, the divisor a word the executor reads from region 0; `stFree` of a state
that reads variable 40 and of one that does not; the axioms of `step_divRM`, `Match.vars` and `At2.update`.
-/

namespace NativeRustcX64.Sym.Test.Div

open NativeRustcX64.Sym.Cfg

set_option Elab.async false

/-- info: 'NativeRustcX64.Sym.step_divRM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_divRM

/-- info: 'NativeRustcX64.Sym.Match.vars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Match.vars

/-- info: 'NativeRustcX64.Sym.Cfg.At2.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms At2.update

public section

/-- `divl 8(%rsp)`. -/
abbrev divStk : Directive :=
  .instr (.regular .W64 .W32 (.div (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))

/-- RSP 32 bytes into the 64-byte region 0, whose word at 40 is variable 7. -/
def start : SState := { init [64] [(.rsp, .ptr 0 32)] with known := [⟨0, 40, 8, .var 7⟩] }

/-- `8(%rsp)`, four bytes. -/
abbrev stk8 : RegOrMem .W32 := .mem ⟨some (.reg .rsp), none, .int64 8⟩

/-- The divisor the executor reads at `8(%rsp)`. -/
def divisor : Sym := (start.readRM stk8).getD (.lit 0)

theorem start_read : start.readRM stk8 = some divisor := by decide +kernel

example : stFree (some 40) start = true := by decide +kernel

example : stFree (some 7) start = false := by decide +kernel

/-- **`divl 8(%rsp)` from `start`**: RAX and RDX the variables 40 and 41, given as the quotient and the
remainder of EAX by the divisor read. -/
theorem divStk_step [Host] {k : Nat} {env : Env} {m : MachineData}
    (hk : [divStk].IsInfixAt Host.prog k) (hm : Match env start m) (hwf : env.WFRo)
    (hrdx : low .W32 (m.regs.get64 .rdx) = 0)
    (hb : low .W32 (divisor.eval env)
      ≠ 0)
    (hq : env.vars 40 = udivW .W32 (m.regs.get64 .rax)
      (divisor.eval env))
    (hr : env.vars 41 = umodW .W32 (m.regs.get64 .rax)
      (divisor.eval env)) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧
      Match env (((start.setReg .rax (some (.var 40))).setReg .rdx (some (.var 41))).setFlags unknownFlags)
        st.data) ⟨m, Host.addrOf k⟩ :=
  step_divRM (.inl rfl) hk hm hwf start_read hrdx hb hq hr

end

end NativeRustcX64.Sym.Test.Div
