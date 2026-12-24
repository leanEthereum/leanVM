module

public import Elf.X64.Sym.Sound
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# Unsigned division by a register, beside the symbolic executor (x86-64)

The symbolic executor does not follow `div`. `step_div`: at a placed `div r` of width 32 or 64,
with the high half of the dividend (RDX) zero and the divisor nonzero, one step reaches the next
directive, where the state is described by the one before with RAX and RDX the variables `i` and
`j` of the environment, given as the quotient and the remainder, and the flags unknown. `step_divRM`
is the same for a divisor the executor reads, a register or memory (`divl 192(%rsp)`), its value
the symbolic value read.

The environment's variables are a cut's ghosts: `Elf.X64.Sym.Cfg.Div` sets two of them to the results.
-/

namespace NativeRustcX64.Sym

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

/-- The state after a division: RAX and RDX the variables `i` and `j`, the flags unknown. A walk goes on
from it. -/
def afterDiv (i j : Nat) (S : SState) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

end

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`div r`**, the high half of the dividend zero and the divisor nonzero: RAX and RDX are the
quotient and the remainder, variables `i` and `j` of the environment. The step accesses no memory,
so it is within any `Rd` and `Wr`. -/
theorem step_divAcc {Rd Wr : BitVec 64 → Prop} {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64}
    {k : Nat} (hk : [divDir w r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually (step1Acc Rd Wr Host.exe)
      (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.accMono (Rd := ({ env with regions := [] } : Env).Rd)
    (Wr := ({ env with regions := [] } : Env).Wr) (fun _ ⟨_, _, _, h, _⟩ => by simp at h)
    (fun _ ⟨_, _, _, h, _⟩ => by simp at h) ?_
  apply Host.eventually_of_interpE hk
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
      rm = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
      Match env (afterDiv i j S) { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low w (m.regs.get64 .rax)).toNat / (low w (m.regs.get64 r)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low w (m.regs.get64 .rax)).isLt
  have hA := (low w (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low w (m.regs.get64 r)).toNat) hA
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
      Kraken.Effects.AllAcc, get_low, hrdx]
  all_goals
    rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
    first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod] | skip

/-- **`div r`**: `step_divAcc` with the access check dropped. -/
theorem step_div {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {k : Nat}
    (hk : [divDir w r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data)
      ⟨m, Host.addrOf k⟩ :=
  (step_divAcc (Rd := fun _ => False) (Wr := fun _ => False) hw hk hm hrdx hb hq hrm).step1

/-- `divb r`, `r` a byte register. -/
abbrev divbDir (r : Reg64) : Directive := divDir .W8 r

omit [Host] in
/-- The low word `a ++ b` written over a register: its bytes, the rest kept. -/
theorem replaceLow16 (x : BitVec 64) (a b : BitVec 8) :
    (x.replaceLow (a ++ b)).setWidth 8 = b ∧ ((x.replaceLow (a ++ b)) >>> 8).setWidth 8 = a ∧
      (x.replaceLow (a ++ b)) >>> 16 = x >>> 16 := by
  have hab : ∀ i, (a ++ b).getLsbD i = if i < 8 then b.getLsbD i else a.getLsbD (i - 8) :=
    fun _ => BitVec.getLsbD_append
  have key : ∀ i, i < 64 → (x.replaceLow (a ++ b)).getLsbD i =
      if i < 16 then (a ++ b).getLsbD i else x.getLsbD i := by
    intro i hi
    simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_append]
    have e : ∀ n (y : BitVec n) (z : BitVec 16), y.append z = y ++ z := fun _ _ _ => rfl
    rw [e, BitVec.getLsbD_append]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceIte]
      exact hab i
    · simp [h16, show i - 16 < 48 by omega,
        show 16 + (i - 16) = i by omega]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [BitVec.getLsbD_setWidth, key i (by omega), hab]
    simp [hi, show i < 16 by omega]
  · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, key _ (by omega), hab]
    simp [hi, show 8 + i < 16 by omega, show ¬ 8 + i < 8 by omega]
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    by_cases h : i + 16 < 64
    · rw [key (16 + i) (by omega)]
      simp [show ¬ 16 + i < 16 by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge x _ (by omega)]

/-- **`divb r8`**, the divisor nonzero and the quotient of AX by it below `256` (else `#DE`): AX
becomes the remainder (`AH`) then the quotient (`AL`), the other bits of RAX kept, every other
register and the memory kept, the flags unknown. RAX is unknown in the description, with the
facts of its bytes. -/
theorem step_divb {r : Reg64} {k : Nat} (hk : [divbDir r].IsInfixAt Host.prog k)
    (hm : Match env S m) (hb : m.regs.get (.low r .W8) ≠ 0)
    (hq : (m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low r .W8)).toNat < 256) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧
      Match env ((S.setReg .rax none).setFlags unknownFlags) st.data ∧
      (st.data.regs.get64 .rax).setWidth 8 =
        BitVec.ofNat 8 ((m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low r .W8)).toNat) ∧
      ((st.data.regs.get64 .rax) >>> 8).setWidth 8 =
        BitVec.ofNat 8 ((m.regs.get (.low .rax .W16)).toNat % (m.regs.get (.low r .W8)).toNat) ∧
      (st.data.regs.get64 .rax) >>> 16 = (m.regs.get64 .rax) >>> 16 ∧
      st.data.dmem = m.dmem) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.All]
  have hc : (m.regs.get (.low r .W8) == 0 ||
      (BitVec.ofNat Width.W8.bits ((m.regs.get (.low .rax .W16)).toNat /
        (m.regs.get (.low r .W8)).toNat)).toNat !=
      (m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low r .W8)).toNat) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    exact ⟨hb, by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hq⟩
  rw [hc]
  intro st
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · exact (hm.set64 .rax (v := none) (fun _ h ↦ by cases h)).setFlags _ (flagsOk_unknown st)
  · exact (replaceLow16 _ _ _).1
  · exact (replaceLow16 _ _ _).2.1
  · exact (replaceLow16 _ _ _).2.2

omit [Host] in
/-- A concrete `divb`: AX `0x0107` (263) by 10 is the quotient 26 (`0x1a`) and the remainder 3, written
as `AH:AL = 0x031a`, the upper bits of RAX kept. -/
example : let rax := 0x1122334455660107#64
    let q := (rax.setWidth 16).toNat / 10
    let rm := (rax.setWidth 16).toNat % 10
    q < 256 ∧ ((({} : Reg64s).set64 .rax rax).set (.low .rax .W16)
      (BitVec.ofNat 8 rm ++ BitVec.ofNat 8 q)).get64 .rax = 0x112233445566031a#64 := by
  decide +kernel

/-- `divw r`, `r` a 16-bit register. -/
abbrev divwDir (r : Reg64) : Directive := divDir .W16 r

/-- `divw`'s dividend: DX:AX, of the registers `rax` and `rdx`. -/
def divwN (rax rdx : BitVec 64) : Nat := (low .W16 rdx).toNat * 2 ^ 16 + (low .W16 rax).toNat

/-- **`divw r16`**, the divisor nonzero and the quotient of DX:AX by it below `2^16` (else `#DE`): AX
the quotient and DX the remainder, the other bits of RAX and RDX kept, every other register and the
memory kept, the flags unknown. RAX and RDX are the variables `i` and `j` of the environment, given as
those values. -/
theorem step_divw {r : Reg64} {k : Nat} (hk : [divwDir r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hb : low .W16 (m.regs.get64 r) ≠ 0)
    (hn : divwN (m.regs.get64 .rax) (m.regs.get64 .rdx) / (low .W16 (m.regs.get64 r)).toNat < 2 ^ 16)
    {i j : Nat}
    (hq : env.vars i = (m.regs.get64 .rax).replaceLow
      (BitVec.ofNat 16 (divwN (m.regs.get64 .rax) (m.regs.get64 .rdx) / (low .W16 (m.regs.get64 r)).toNat)))
    (hrm : env.vars j = (m.regs.get64 .rdx).replaceLow
      (BitVec.ofNat 16 (divwN (m.regs.get64 .rax) (m.regs.get64 .rdx) % (low .W16 (m.regs.get64 r)).toNat))) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, get_low]
  have hc : (low .W16 (m.regs.get64 r) == 0 ||
      (BitVec.ofNat Width.W16.bits (((low .W16 (m.regs.get64 .rdx)).toNat * 2 ^ Width.W16.bits +
        (low .W16 (m.regs.get64 .rax)).toNat) / (low .W16 (m.regs.get64 r)).toNat)).toNat !=
      ((low .W16 (m.regs.get64 .rdx)).toNat * 2 ^ Width.W16.bits + (low .W16 (m.regs.get64 .rax)).toNat) /
        (low .W16 (m.regs.get64 r)).toNat) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    exact ⟨hb, by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn⟩
  rw [hc]
  intro st
  refine ⟨rfl, ((hm.set64 .rax fun u hu ↦ by cases hu; rw [Sym.eval, hq]; rfl).set64 .rdx
    fun u hu ↦ by cases hu; rw [Sym.eval, hrm]; rfl).setFlags _ (flagsOk_unknown st)⟩

/-- **`div` by a register or memory operand the executor reads as `v`**, the high half of the
dividend zero and the divisor nonzero: RAX and RDX are the quotient and the remainder, variables `i`
and `j` of the environment. -/
theorem step_divRM {w : Width} (hw : w = .W32 ∨ w = .W64) {o : RegOrMem w} {k : Nat}
    (hk : [(.instr (.regular .W64 w (.div o)) : Directive)].IsInfixAt Host.prog k) (hm : Match env S m)
    (hwf : env.WFRo) {v : Sym} (hv : S.readRM o = some v)
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (v.eval env) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (v.eval env))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (v.eval env)) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  refine Kraken.Effects.AllAcc.all (Rd := env.Rd) (Wr := env.Wr) ?_
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW w (m.regs.get64 .rax) (v.eval env) →
      rm = umodW w (m.regs.get64 .rax) (v.eval env) →
      Match env (afterDiv i j S) { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low w (m.regs.get64 .rax)).toNat / (low w (v.eval env)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low w (m.regs.get64 .rax)).isLt
  have hA := (low w (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low w (v.eval env)).toNat) hA
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Operation.interp] <;>
    refine hm.readRM hwf hv _ ?_ <;>
    simp only [get_low, hrdx]
  all_goals
    rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
    first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod] | skip

end

end NativeRustcX64.Sym
