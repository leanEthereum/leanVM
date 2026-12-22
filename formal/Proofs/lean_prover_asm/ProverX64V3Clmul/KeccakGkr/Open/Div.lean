module

public import ProverX64V3Clmul.Block
public import Elf.X64.Sym.Lemmas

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

omit [Host] in
/-- Replacing the low 16 bits by `a ++ b` leaves `b` in the low byte. -/
theorem replaceLow_append_low (x : BitVec 64) (a b : BitVec 8) :
    (x.replaceLow (a ++ b)).toNat % 256 = b.toNat := by
  have h : BitVec.setWidth 8 (x.replaceLow (a ++ b)) = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      show i < 64 by omega]
    rw [show (x.drop 16).append (a ++ b) = x.drop 16 ++ (a ++ b) from rfl, BitVec.getLsbD_append,
      BitVec.getLsbD_append]
    simp [show i < 16 by omega, hi]
  have h2 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_setWidth] at h2

open NativeRustcX64.Sym in
/-- **`divb %r15b` beside the symbolic executor**: from a state `S` describes, one step reaches
the next directive, described by `S` with RAX and the flags unknown, AL the quotient. (Until lane
A's `step_div` has a byte case, which replaces it.) -/
theorem step_divb {k : Nat} {p : Program} (hk : (divbR15 :: p).IsInfixAt Host.prog k)
    {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hd : m.regs.get (.low .r15 .W8) ≠ 0)
    (hq : (m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low .r15 .W8)).toNat < 256) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1) ∧
      Match env ((S.setReg .rax none).setFlags unknownFlags) st.data ∧
      (st.data.regs.get64 .rax).toNat % 256 =
        (m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low .r15 .W8)).toNat ∧
      st.data.dmem = m.dmem) ⟨m, Host.addrOf k⟩ := by
  refine step1_divb hk hd hq fun status ↦ ⟨rfl, ?_, ?_, rfl⟩
  · exact (hm.set64 .rax (v := none) (fun _ h ↦ by cases h)).setFlags _ (flagsOk_unknown status)
  · show ((m.regs.set64 .rax ((m.regs.get64 .rax).replaceLow _)).get64 .rax).toNat % 256 = _
    rw [get64_set64_self, replaceLow_append_low, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hq

end

end ProverX64V3Clmul.KeccakGkr.Open
