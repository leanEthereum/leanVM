module

public import X86.Pilot.FvPGOpEnv

/-!
# `leanvm_fv_prove`'s guest: an instruction's fields in registers

`RegsOp d w`: the registers the store at 119 reads hold the record's words `w` (the tag in CL, the mode or output
cells in R15B, the flags in R11B and R14B, the offsets in EDX, RSI, EDI, R8D, EBX, R10D, R9D), as far as the tag's
`Op` reads them. `regs_of`: from a dispatch leaf at 92 (`regsS`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Pilot.FvPModel X86.Pilot.FvPGOpWalks

@[expose] public section

/-- **The record's fields in registers**, as far as its tag's `Op` reads them. -/
structure RegsOp (d : MachineData) (w : List Nat) : Prop where
  c : (reg d .rcx).toNat % 256 = w.getD 0 0
  dx : (reg d .rdx).toNat % 2 ^ 32 = w.getD 1 0
  si : (reg d .rsi).toNat = w.getD 2 0 + 2 ^ 32 * w.getD 3 0
  di : (reg d .rdi).toNat % 2 ^ 32 = w.getD 4 0
  r8 : w.getD 0 0 = 2 ∨ w.getD 0 0 = 5 → (reg d .r8).toNat % 2 ^ 32 = w.getD 5 0
  b1 : w.getD 0 0 = 3 → (reg d .r15).toNat % 256 = w.getD 4 0
  k5 : w.getD 0 0 = 5 → (reg d .r15).toNat % 256 = w.getD 11 0 ∧
    (reg d .r11).toNat % 256 = (if w.getD 9 0 = 1 then 1 else 0) ∧
    (reg d .r14).toNat % 256 = (if w.getD 10 0 = 1 then 1 else 0) ∧
    (reg d .rbx).toNat % 2 ^ 32 = w.getD 6 0 ∧ (reg d .r10).toNat % 2 ^ 32 = w.getD 7 0 ∧
    (reg d .r9).toNat % 2 ^ 32 = w.getD 8 0

theorem iteT {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem iteF {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]

theorem ev32 {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) : x.toNat % 2 ^ 32 = n := by
  rw [h, BitVec.toNat_ofNat]; omega

theorem ev8 {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 256) : x.toNat % 256 = n := by
  rw [h, BitVec.toNat_ofNat]; omega

theorem evm8 [Labels] {env : Sym.Env} {x : BitVec 64} {r : Reg64} {n : Nat}
    (h : x = (Sym.bin .merge .W8 (.reg r) (.lit n)).eval env) (hn : n < 256) : x.toNat % 256 = n := by
  rw [h]
  show ((env.regs r).replaceLow (low .W8 (BitVec.ofNat 64 n))).toNat % 256 = n
  rw [merge8, BitVec.toNat_ofNat]; omega

/-- **The fields from a dispatch leaf** at 92 in case `(t, v)`. -/
theorem regs_of [Labels] {S : SState} {d : MachineData} {env : Sym.Env} (hm : Match env S d) {t v : Nat}
    (hS : regsS t v S = true) {w : List Nat} (hw : ∀ j, w.getD j 0 < 2 ^ 32)
    (hL : ∀ j < 12, env.load 0 (1936 + 4 * j) 4 = BitVec.ofNat 64 (w.getD j 0))
    (hL8 : env.load 0 1944 8 = BitVec.ofNat 64 (w.getD 2 0 + 2 ^ 32 * w.getD 3 0)) (ht : w.getD 0 0 = t)
    (ht6 : t < 6) (hv3 : t = 3 → v = w.getD 4 0) (hv5 : t = 5 → v = w.getD 11 0) (hv : t = 3 ∨ t = 5 → v < 3) :
    RegsOp d w := by
  have rg : ∀ r s, S.reg r = some s → reg d r = s.eval env := fun r s h => hm.regs r s h
  have l : ∀ j < 12, ∀ s, s = Sym.load 0 (1936 + 4 * j) 4 → s.eval env = BitVec.ofNat 64 (w.getD j 0) :=
    fun j hj s hs => by rw [hs]; exact hL j hj
  have h23 : w.getD 2 0 + 2 ^ 32 * w.getD 3 0 < 2 ^ 64 := by have := hw 2; have := hw 3; omega
  simp only [regsS, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hS
  obtain ⟨⟨⟨⟨⟨⟨hdx, hsi⟩, hcx⟩, hdi⟩, hr8⟩, h15⟩, h5⟩ := hS
  have dx : (reg d .rdx).toNat % 2 ^ 32 = w.getD 1 0 := ev32 ((rg _ _ hdx).trans (l 1 (by decide) _ rfl)) (hw 1)
  have si : (reg d .rsi).toNat = w.getD 2 0 + 2 ^ 32 * w.getD 3 0 := by
    rw [rg _ _ hsi]
    show (env.load 0 1944 8).toNat = _
    rw [hL8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h23]
  have w5 : t = 2 ∨ t = 5 → (reg d .r8).toNat % 2 ^ 32 = w.getD 5 0 := fun h => by
    rw [iteT h] at hr8
    exact ev32 ((rg _ _ hr8).trans (l 5 (by decide) _ rfl)) (hw 5)
  have di : (reg d .rdi).toNat % 2 ^ 32 = w.getD 4 0 := by
    by_cases h3 : t = 3
    · rw [iteT h3] at hdi
      rw [hv3 h3] at hdi
      exact ev32 (rg _ _ hdi) (hw 4)
    · rw [iteF h3] at hdi
      exact ev32 ((rg _ _ hdi).trans (l 4 (by decide) _ rfl)) (hw 4)
  have c : (reg d .rcx).toNat % 256 = w.getD 0 0 := by
    rw [ht, rg _ _ hcx]
    unfold rcxS
    by_cases h0 : t = 0
    · subst h0; simp [Sym.eval]
    · by_cases h5' : t = 5
      · subst h5'; simp [Sym.eval]
      · rw [iteF h0, iteF h5']
        exact evm8 rfl (by omega)
  refine ⟨c, dx, si, di, fun h => w5 (by rw [← ht]; exact h), fun h => ?_, fun h => ?_⟩
  · have h3 : t = 3 := by rw [← ht]; exact h
    have := (h15.resolve_left (by simp [h3]))
    rw [evm8 (rg _ _ this) (by have := hv (.inl h3); omega), hv3 h3]
  · have h5' : t = 5 := by rw [← ht]; exact h
    have hk := h5.resolve_left (by simp [h5'])
    obtain ⟨⟨⟨⟨h11, h14⟩, hbx⟩, h10⟩, h9⟩ := hk
    have r15 := h15.resolve_left (by simp [h5'])
    refine ⟨?_, ?_, ?_, ev32 ((rg _ _ hbx).trans (l 6 (by decide) _ rfl)) (hw 6),
      ev32 ((rg _ _ h10).trans (l 7 (by decide) _ rfl)) (hw 7), ev32 ((rg _ _ h9).trans (l 8 (by decide) _ rfl)) (hw 8)⟩
    · rw [evm8 (rg _ _ r15) (by have := hv (.inr h5'); omega), hv5 h5']
    · rw [rg _ _ h11]; exact flagS_eval (hL 9 (by decide)) (hw 9)
    · rw [rg _ _ h14]; exact flagS_eval (hL 10 (by decide)) (hw 10)

end

end X86.Pilot.FvPG
