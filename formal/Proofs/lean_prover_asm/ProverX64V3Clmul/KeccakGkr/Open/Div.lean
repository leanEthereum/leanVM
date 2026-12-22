module

public import ProverX64V3Clmul.Block

/-!
# `divb`, one step on the machine

The symbolic executor does not run `div`. `step1_divb`: at a placed `divb %r15b`, with the
divisor nonzero and the quotient of AX by it below `256`, one step reaches the next directive with
AX the remainder then the quotient (`AH`, `AL`), every other register, memory and the vector
registers kept, the flags undefined.
-/

namespace ProverX64V3Clmul.KeccakGkr.Open

open NativeRustc

public section

/-- `divb %r15b`. -/
abbrev divbR15 : Directive := .instr (.regular .W8 .W8 (.div (.reg (.low .r15 .W8))))

variable [Host]

/-- **`divb %r15b`, one step.** -/
theorem step1_divb {k : Nat} {p : Program} (hk : (divbR15 :: p).IsInfixAt Host.prog k)
    {s : MachineData} {post : MachineState → Prop}
    (hd : s.regs.get (.low .r15 .W8) ≠ 0)
    (hq : (s.regs.get (.low .rax .W16)).toNat / (s.regs.get (.low .r15 .W8)).toNat < 256)
    (h : ∀ status : StatusFlags, post ⟨{ s with
      regs := s.regs.set (.low .rax .W16)
        (BitVec.ofNat 8 ((s.regs.get (.low .rax .W16)).toNat % (s.regs.get (.low .r15 .W8)).toNat) ++
          BitVec.ofNat 8 ((s.regs.get (.low .rax .W16)).toNat / (s.regs.get (.low .r15 .W8)).toNat)),
      status }, Host.addrOf (k + 1)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp]
  simp only [Kraken.Effects.All]
  have hc : (s.regs.get (.low .r15 .W8) == 0 ||
      (BitVec.ofNat Width.W8.bits ((s.regs.get (.low .rax .W16)).toNat /
        (s.regs.get (.low .r15 .W8)).toNat)).toNat !=
      (s.regs.get (.low .rax .W16)).toNat / (s.regs.get (.low .r15 .W8)).toNat) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    exact ⟨hd, by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hq⟩
  rw [hc]
  exact fun status ↦ h status

end

end ProverX64V3Clmul.KeccakGkr.Open
