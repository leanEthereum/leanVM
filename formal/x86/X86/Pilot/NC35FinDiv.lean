module

public import X86.Sym.Div

/-!
# `DIV` by a register or memory operand

`Sym.div_ok` for any operand (`divq 80(%rsp)` in `New_call_35` at 621): from the divisor's being nonzero and RDX's
low part zero, the machine reaches the next directive in the state `divStateRM` describes.
-/

namespace X86.Pilot.NC35FinDiv

open X86.Sym

@[expose] public section

/-- `DIV` at width `w` by `o`. -/
def divRM (w : Width) (o : RegOrMem w) : Directive := .instr (.regular .W64 w (.div o))

/-- The state after `DIV` by `o`, RDX's low part zero: RAX the quotient, RDX the remainder, the flags unknown. -/
def divStateRM (w : Width) (o : RegOrMem w) (S : SState) : Option SState := do
  let a ← S.getR (.low .rax w)
  let b ← S.readRM o
  let S₁ ← S.setR (.low .rax w) (mkBin .udiv w a b)
  let S₂ ← S₁.setR (.low .rdx w) (mkBin .umod w a b)
  pure (S₂.setFlags ⟨none, none, none, none⟩)

/-- **`DIV` by `o` with RDX zero.** -/
theorem div_okRM [XHostV] {env : Env} {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false)
    {o : RegOrMem w} (hdp : (divRM w o :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData}
    (hwf : env.WF) (hm : Match env S m) (h : divStateRM w o S = some S') {b : Sym} (hb' : S.readRM o = some b)
    (hdx : (m.regs.get (.low .rdx w)).toNat = 0) (hb : (low w (b.eval env)).toNat ≠ 0) :
    Eventually (stepX) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ := by
  simp only [divStateRM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b', hb'', S₁, hS₁, S₂, hS₂, rfl⟩ := h
  rw [hb'] at hb''
  obtain rfl : b = b' := Option.some.inj hb''
  have hA := hm.getR ha
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ w (.div o) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  refine hm.readRM hwf (o := o) hb' _ ?_
  have hlt : (m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (m.regs.get (.low .rax w)).isLt
  simp only [hw, Bool.false_eq_true, ↓reduceIte, hdx, Nat.zero_mul, Nat.zero_add]
  have hc : ((low w (b.eval env)).toNat == 0 ||
      decide ((m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat ≥ 2 ^ w.bits)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, Nat.not_le]
    exact ⟨hb, hlt⟩
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro st
  have h₁ : (mkBin .udiv w a b).eval env = ext w (BitVec.ofNat w.bits
      ((m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat)) := by
    rw [eval_mkBin, hA]
    simp only [BinOp.apply]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hA]; exact hlt)]
  have h₂ : (mkBin .umod w a b).eval env = ext w (BitVec.ofNat w.bits
      ((m.regs.get (.low .rax w)).toNat % (low w (b.eval env)).toNat)) := by
    rw [eval_mkBin, hA]
    simp only [BinOp.apply]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (low w (a.eval env)).isLt)]
  have hf : FlagsOk env ⟨none, none, none, none⟩ st :=
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  exact ⟨((hm.setR hS₁ h₁).setR hS₂ h₂).setFlags _ hf, rfl⟩

end

end X86.Pilot.NC35FinDiv
