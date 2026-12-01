module

public import X86.Sym.Sound
public import X86.Sym.Walk

/-!
# `DIV` with RDX zero

`DIV` faults on a zero divisor, which the executor cannot rule out from the state alone: a walk stops at a `DIV` (a
cut), and `div_ok` takes the machine past it, from the divisor's being nonzero, to the state `divState` describes,
from which the next walk starts.
-/

namespace X86.Sym

@[expose] public section

/-- `DIV` at width `w` by register `r`. -/
def divD (w : Width) (r : Reg64) : Directive := .instr (.regular .W64 w (.div (.reg (.low r w))))

/-- The state after `DIV` by `r`, RDX's low part zero: RAX the quotient, RDX the remainder, the flags unknown. -/
def divState (w : Width) (r : Reg64) (S : SState) : Option SState := do
  let a ← S.getR (.low .rax w)
  let b ← S.getR (.low r w)
  let S₁ ← S.setR (.low .rax w) (mkBin .udiv w a b)
  let S₂ ← S₁.setR (.low .rdx w) (mkBin .umod w a b)
  pure (S₂.setFlags ⟨none, none, none, none⟩)

/-- Leaf `i`'s state of a walk, for a walk that starts there: computed from the walk itself, as a leaf state's
definition cannot be evaluated. -/
def leafState (lv : Option (List Leaf)) (i : Nat) (dflt : SState) : SState :=
  (((lv.getD [])[i]?).map (·.S)).getD dflt

/-- **`DIV` with RDX zero**: from a state at it, a nonzero divisor, the machine reaches the next directive in the
state `divState` describes. -/
theorem div_ok [XHostV] {env : Env} {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false) {r : Reg64}
    (hdp : (divD w r :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : divState w r S = some S') (hdx : (m.regs.get (.low .rdx w)).toNat = 0)
    (hb : (m.regs.get (.low r w)).toNat ≠ 0) :
    Eventually (stepX) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ := by
  simp only [divState, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb', S₁, hS₁, S₂, hS₂, rfl⟩ := h
  have hA := hm.getR ha
  have hB := hm.getR hb'
  rw [hB] at hb
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ w (.div (.reg (.low r w))) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  refine hm.readRM hwf (o := .reg (.low r w)) hb' _ ?_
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

end X86.Sym
