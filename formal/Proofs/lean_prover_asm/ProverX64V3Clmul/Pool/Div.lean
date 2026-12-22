module

public import Elf.X64.Sym
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# Unsigned division by a register, beside the symbolic executor (x86-64)

The symbolic executor does not follow `div`. `step_div`: at a placed `div r` of width 32 or 64,
with the high half of the dividend (RDX) zero and the divisor nonzero, one step reaches the next
directive, where the state is described by the one before with RAX and RDX the variables `i` and
`j` of the environment, given as the quotient and the remainder, and the flags unknown.
-/

namespace ProverX64V3Clmul.Pool

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `div r` at width `w`, its address size 64. -/
abbrev divDir (w : Width) (r : Reg64) : Directive :=
  .instr (.regular .W64 w (.div (.reg (.low r w))))

/-- The quotient, zero-extended, of the low `w` bits of `a` by those of `b`. -/
def udivW (w : Width) (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((low w a).toNat / (low w b).toNat)

/-- The remainder, zero-extended, of the low `w` bits of `a` by those of `b`. -/
def umodW (w : Width) (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((low w a).toNat % (low w b).toNat)

end

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`div r`**, the high half of the dividend zero and the divisor nonzero: RAX and RDX are the
quotient and the remainder, variables `i` and `j` of the environment. -/
theorem step_div {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {k : Nat}
    (hk : [divDir w r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧
      Match env (((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags)
        st.data) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
      rm = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
      Match env (((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags)
        { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low w (m.regs.get64 .rax)).toNat / (low w (m.regs.get64 r)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low w (m.regs.get64 .rax)).isLt
  have hA := (low w (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low w (m.regs.get64 r)).toNat) hA
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
      Kraken.Effects.All, get_low, hrdx]
  all_goals
    rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
    first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod] | skip

end

end ProverX64V3Clmul.Pool
