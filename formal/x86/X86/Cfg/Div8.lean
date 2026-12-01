module

public import X86.Sym.Div
public import X86.Sym.Copy

/-!
# `DIV` of a byte

`divb r` divides AX by `r`'s low byte: AL the quotient, AH the remainder. `div_ok` excludes this width; `div8_ok`
takes the machine past it, from a nonzero divisor and a quotient below `2 ^ 8`, to the machine `div8Regs` describes
(the flags unknown), from which a walk with fresh registers starts.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- The registers after `divb` by `r`: AX `(a % b) * 2 ^ 8 + a / b`. -/
def div8Regs (regs : Reg64s) (r : Reg64) : Reg64s :=
  regs.set (.low .rax .W16) (BitVec.ofNat 16 ((regs.get (.low .rax .W16)).toNat % (regs.get (.low r .W8)).toNat *
    2 ^ 8 + (regs.get (.low .rax .W16)).toNat / (regs.get (.low r .W8)).toNat))

/-- **`divb`**: a nonzero divisor, a quotient that fits a byte, the next directive with `div8Regs`. -/
theorem div8_ok [XHostV] {k : Nat} {p : Program} {r : Reg64} (hdp : (divD .W8 r :: p).IsInfixAt Host.prog k)
    (m : MachineData) (hb : (m.regs.get (.low r .W8)).toNat ≠ 0)
    (hq : (m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low r .W8)).toNat < 2 ^ 8) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 1) ∧
      st.data = { m with regs := div8Regs m.regs r, status := st.data.status }) ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.div (.reg (.low r .W8))) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  simp only [RegOrMem.interp, show (Width.W8 == Width.W8) = true from rfl, ↓reduceIte]
  have hc : ((m.regs.get (.low r .W8)).toNat == 0 || decide ((m.regs.get (.low .rax .W16)).toNat /
      (m.regs.get (.low r .W8)).toNat ≥ 2 ^ Width.W8.bits)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, Nat.not_le]
    exact ⟨hb, hq⟩
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro st
  exact ⟨rfl, rfl⟩

theorem div8_get64_ne (regs : Reg64s) (r : Reg64) {q : Reg64} (hq : q ≠ .rax) :
    (div8Regs regs r).get64 q = regs.get64 q := by
  unfold div8Regs
  exact get64_set64_ne _ _ (Ne.symm hq)

/-- AL after `divb`: the quotient. -/
theorem div8_al (regs : Reg64s) (r : Reg64)
    (hq : (regs.get (.low .rax .W16)).toNat / (regs.get (.low r .W8)).toNat < 2 ^ 8) :
    ((div8Regs regs r).get64 .rax).toNat % 2 ^ 8 =
      (regs.get (.low .rax .W16)).toNat / (regs.get (.low r .W8)).toNat := by
  have e : (div8Regs regs r).get64 .rax = BinOp.apply .merge .W16 (regs.get64 .rax)
      (BitVec.ofNat 64 ((regs.get (.low .rax .W16)).toNat % (regs.get (.low r .W8)).toNat * 2 ^ 8 +
        (regs.get (.low .rax .W16)).toNat / (regs.get (.low r .W8)).toNat)) := by
    unfold div8Regs
    show (regs.set64 .rax _).get64 .rax = _
    rw [get64_set64_self]
    simp only [BinOp.apply]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  have h := congrArg UInt8.toNat (byteOf_merge_lo (regs.get64 .rax) (BitVec.ofNat 64
    ((regs.get (.low .rax .W16)).toNat % (regs.get (.low r .W8)).toNat * 2 ^ 8 +
      (regs.get (.low .rax .W16)).toNat / (regs.get (.low r .W8)).toNat)) .W16 (t := 0) (by decide))
  simp only [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', BitVec.toNat_ofNat] at h
  rw [e]
  simp only [BinOp.apply]
  rw [h]
  clear h e
  have h1 : (regs.get (.low .rax .W16)).toNat < 65536 := Nat.lt_of_lt_of_eq (regs.get (.low .rax .W16)).isLt rfl
  have h2 := Nat.mod_le (regs.get (.low .rax .W16)).toNat (regs.get (.low r .W8)).toNat
  generalize (regs.get (.low .rax .W16)).toNat / (regs.get (.low r .W8)).toNat = a at *
  generalize (regs.get (.low .rax .W16)).toNat % (regs.get (.low r .W8)).toNat = c at *
  omega

end

end X86.Cfg
