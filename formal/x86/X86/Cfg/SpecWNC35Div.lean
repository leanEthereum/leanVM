module

public import X86.Pilot.NC35FinDiv
public import X86.Cfg.SpecWKit

/-!
# `DIV` by a register or memory operand, its step confined

`NC35FinDiv.div_okRM` over `wstep W`: `DIV` writes no memory, so `W` need only hold the state's writes.
-/

namespace X86.Pilot.NC35FinDiv

open X86.Sym

@[expose] public section

/-- `DIV` writes no memory. -/
theorem divStateRM_mem {w : Width} {o : RegOrMem w} {S S' : SState} (h : divStateRM w o S = some S') :
    S'.mem = S.mem := by
  simp only [divStateRM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, _, b, _, S₁, hS₁, S₂, hS₂, rfl⟩ := h
  exact (setR_mem hS₂).trans (setR_mem hS₁)

/-- **`div_okRM`, its step confined**: where `W` holds the state's writes. -/
theorem div_okRMW [XHostV] {env : Env} {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false)
    {o : RegOrMem w} (hdp : (divRM w o :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData}
    (hwf : env.WF) (hm : Match env S m) (h : divStateRM w o S = some S') {b : Sym} (hb' : S.readRM o = some b)
    (hdx : (m.regs.get (.low .rdx w)).toNat = 0) (hb : (low w (b.eval env)).toNat ≠ 0) {W : BitVec 64 → Prop}
    (hS : ∀ a, Written env S a → W a) :
    Eventually (wstep W) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ := by
  have hS' : ∀ a, Written env S' a → W a := fun a ha => hS a (by unfold Written at ha ⊢; rwa [divStateRM_mem h] at ha)
  refine eventually_of_interpW rfl hdp (nil_stores fun _ _ _ ↦ rfl) ?_
    fun st hq => match_sameOutside hwf hm hq.1 hS hS'
  simp only [divStateRM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b', hb'', S₁, hS₁, S₂, hS₂, rfl⟩ := h
  rw [hb'] at hb''
  obtain rfl : b = b' := Option.some.inj hb''
  have hA := hm.getR ha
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
