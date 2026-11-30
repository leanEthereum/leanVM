module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: the byte comparisons

- `beq8`, `bult8` (`beq8'`): the binary's byte compare (one operand moved into a register's low byte) on two bytes.
- `keyOf_get`: claim `a`'s byte `s`; `le_eq`, `le_diff` (`eq_all`, `eq_diff`): the order (equality) of two claims by
  their first differing byte (`lexLe_at`).
- `load_byte`: a byte region at `cl + 64 a + p` of claims as at the entry holds `keyB m0 a p`.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill

@[expose] public section

theorem low8_byte (u : UInt8) : low .W8 (BitVec.ofNat 64 u.toNat) = BitVec.ofNat 8 u.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := u.toNat_lt
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show u.toNat % 2 ^ 64 % 2 ^ 8 = u.toNat % 2 ^ 8
  omega

theorem low8_merge (r y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 r (UnOp.apply .trunc .W8 y)) = low .W8 y := by
  simp only [BinOp.apply, UnOp.apply, Gf2.low8_replaceLow]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, BitVec.toNat_setWidth, Width.bits]
  omega

theorem ofNat8_inj {u v : UInt8} : BitVec.ofNat 8 u.toNat = BitVec.ofNat 8 v.toNat ↔ u = v := by
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by simpa using hu), Nat.mod_eq_of_lt (by simpa using hv)] at h1
    exact UInt8.toNat_inj.mp h1
  · rintro rfl
    rfl

/-- **The byte compare, equal**. -/
theorem beq8 (u v : UInt8) (r : BitVec 64) :
    CmpOp.apply .eq .W8 (BitVec.ofNat 64 u.toNat) (BinOp.apply .merge .W8 r (UnOp.apply .trunc .W8
      (BitVec.ofNat 64 v.toNat))) = decide (u = v) := by
  simp only [CmpOp.apply, low8_merge, low8_byte]
  by_cases h : u = v
  · subst h
    simp
  · have : BitVec.ofNat 8 u.toNat ≠ BitVec.ofNat 8 v.toNat := fun he => h (ofNat8_inj.mp he)
    rw [beq_eq_false_iff_ne.mpr this, decide_eq_false h]

/-- **The byte compare, equal**, the register's byte first. -/
theorem beq8' (u v : UInt8) (r : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 r (UnOp.apply .trunc .W8 (BitVec.ofNat 64 u.toNat)))
      (BitVec.ofNat 64 v.toNat) = decide (u = v) := by
  simp only [CmpOp.apply, low8_merge, low8_byte]
  by_cases h : u = v
  · subst h
    simp
  · have : BitVec.ofNat 8 u.toNat ≠ BitVec.ofNat 8 v.toNat := fun he => h (ofNat8_inj.mp he)
    rw [beq_eq_false_iff_ne.mpr this, decide_eq_false h]

/-- **The byte compare, below**. -/
theorem bult8 (u v : UInt8) (r : BitVec 64) :
    CmpOp.apply .ult .W8 (BitVec.ofNat 64 u.toNat) (BinOp.apply .merge .W8 r (UnOp.apply .trunc .W8
      (BitVec.ofNat 64 v.toNat))) = decide (u < v) := by
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  simp only [CmpOp.apply, low8_merge, low8_byte, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simpa using hu), Nat.mod_eq_of_lt (by simpa using hv)]
  rfl

/-- Claim `a`'s bytes. -/
theorem keyOf_length (m0 : MachineData) (a : Nat) : (keyOf m0 a).length = 64 := by
  simp [keyOf]

theorem keyOf_get (m0 : MachineData) (a s : Nat) (hs : s < 64) : (keyOf m0 a)[s]'(by rw [keyOf_length]; exact hs) =
    keyB m0 a s := by
  simp [keyOf, keyB]

/-- **Claims that agree** are in order. -/
theorem le_eq {m0 : MachineData} {a b : Nat} (h : ∀ s < 64, keyB m0 a s = keyB m0 b s) : leK m0 a b = true := by
  have e : keyOf m0 a = keyOf m0 b := List.ext_getElem (by rw [keyOf_length, keyOf_length]) fun s h1 h2 => by
    rw [keyOf_length] at h1
    rw [keyOf_get m0 a s h1, keyOf_get m0 b s h1]
    exact h s h1
  unfold leK
  rw [e]
  exact CovModel.lexLe_refl _

/-- **The first differing byte** orders two claims. -/
theorem le_diff {m0 : MachineData} {a b p : Nat} (hp : p < 64) (hag : ∀ s < p, keyB m0 a s = keyB m0 b s)
    (hne : keyB m0 a p ≠ keyB m0 b p) : leK m0 a b = decide (keyB m0 a p < keyB m0 b p) := by
  unfold leK
  have hl : (keyOf m0 a).length = (keyOf m0 b).length := by rw [keyOf_length, keyOf_length]
  rw [CovModel.lexLe_at hl (t := p) (by rw [keyOf_length]; exact hp) (fun s hs => by
      rw [keyOf_get m0 a s (by omega), keyOf_get m0 b s (by omega)]
      exact hag s hs) (by rw [keyOf_get m0 a p hp, keyOf_get m0 b p hp]; exact hne),
    keyOf_get m0 a p hp, keyOf_get m0 b p hp]

/-- **Claims that agree** are equal. -/
theorem eq_all {m0 : MachineData} {a b : Nat} (h : ∀ s < 64, keyB m0 a s = keyB m0 b s) : eqK m0 a b = true := by
  have e : keyOf m0 a = keyOf m0 b := List.ext_getElem (by rw [keyOf_length, keyOf_length]) fun s h1 h2 => by
    rw [keyOf_length] at h1
    rw [keyOf_get m0 a s h1, keyOf_get m0 b s h1]
    exact h s h1
  unfold eqK
  rw [e]
  exact beq_self_eq_true _

/-- **A differing byte**: the claims differ. -/
theorem eq_diff {m0 : MachineData} {a b p : Nat} (hp : p < 64) (hne : keyB m0 a p ≠ keyB m0 b p) :
    eqK m0 a b = false := by
  unfold eqK
  rw [beq_eq_false_iff_ne]
  intro e
  apply hne
  rw [← keyOf_get m0 a p hp, ← keyOf_get m0 b p hp]
  exact List.getElem_of_eq e _

/-- **A byte of a claim** as at the entry. -/
theorem load_byte [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r : Nat} {x : BitVec 64} {m0 : MachineData} (hr : R[r]? = some (x, 1)) {a p : Nat}
    (hx : x.toNat = (clOf m0).toNat + (64 * a + p)) (hp : p < 64) (ha : a < nOf m0)
    (hcl : ClKept m0 d) :
    (Env.ofMachine d R vars ret).load r 0 1 = BitVec.ofNat 64 (keyB m0 a p).toNat := by
  have hb : (Env.ofMachine d R vars ret).base r = x := Env.base_eq hr
  have e : x = clOf m0 + BitVec.ofNat 64 (64 * a + p) := by
    have := x.isLt
    apply BitVec.eq_of_toNat_eq
    rw [hx, toNat_add_ofNat _ _ (by omega)]
  show BitVec.ofInt 64 (Int.ofBytes [(d.dmem.get? ((Env.ofMachine d R vars ret).base r +
    BitVec.ofNat 64 (0 + 0))).getD 0]) = _
  rw [ofBytes_natCast, BitVec.ofInt_natCast, hb, Nat.add_zero, BitVec.add_zero, e, hcl _ (by omega)]
  show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
  rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  rfl

end

end X86.Pilot.CovPass
