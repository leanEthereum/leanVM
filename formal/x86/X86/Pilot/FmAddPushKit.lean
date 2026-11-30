module

public import X86.Pilot.FmAddCap2

/-!
# `leaf::Formula::add`: the merge test's facts

`pushT` appending or merging onto a last term (`pushT_app`, `pushT_merge`); narrow loads of small words (`wordN1s`,
`wordN4s`); the merge test's conditions (`flagT`, `flagZ`, `kindT`, `neT`) and the addresses the binary forms
(`rcx_eval`, `last_eq`, `slot2_eq`, `len5_eq`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)

@[expose] public section

/-! ## The model -/

theorem pushT_app {l : List (Tm × V)} {x : Tm × V} {t : Tm} {u : V}
    (h : ∀ a b, x.1 = .prod a b → t = .prod a b → False) : pushT t u (l ++ [x]) = l ++ [x] ++ [(t, u)] := by
  obtain ⟨xt, xv⟩ := x
  unfold pushT
  rw [List.getLast?_concat]
  cases xt with
  | prod a b =>
    cases t with
    | prod i j =>
      simp only
      split
      · next hh => obtain ⟨rfl, rfl⟩ := hh; exact absurd (h a b rfl rfl) id
      · rfl
    | _ => rfl
  | _ => rfl

theorem pushT_merge {l : List (Tm × V)} {x : Tm × V} {u : V} {a b : Nat} (hx : x.1 = .prod a b) :
    pushT (.prod a b) u (l ++ [x]) = l ++ [(x.1, x.2 ^^^ u)] := by
  obtain ⟨xt, xv⟩ := x
  simp only at hx
  subst hx
  unfold pushT
  rw [List.getLast?_concat]
  simp

theorem tmOf_prod {k i j : BitVec 64} {i' j' : Nat} (h : tmOf k i j = .prod i' j') : k = 1 := by
  unfold tmOf at h
  split at h
  · cases h
  · split at h
    · next h1 => exact h1
    · cases h

theorem tmOf_one (i j : BitVec 64) : tmOf 1 i j = .prod i.toNat j.toNat := rfl

/-! ## Narrow loads -/

theorem wordN1s {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 3)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  have hb : ∀ i < 1, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 256 ^ i)) :=
    fun i hi => by
      have e := byteOf_word hm h (i := i) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
      rw [hy] at e ⊢
      rw [← e]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 1 _ hb, Option.getD_some]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> decide

theorem wordN4s {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 3)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 4 = BitVec.ofNat 64 v := by
  have hb : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 256 ^ i)) :=
    fun i hi => by
      have e := byteOf_word hm h (i := i) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
      rw [hy] at e ⊢
      rw [← e]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 4 _ hb, Option.getD_some]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> decide

/-! ## The conditions -/

section
variable [Labels]

/-- The merge flag's test, `sil` set from a condition that holds. -/
theorem flagT (E : Env) (x : Sym) (c : SBool) (hc : c.eval E = true) {f : Nat} (hf : f < 2)
    (hx : x.eval E = BitVec.ofNat 64 f) :
    (SBool.cmp .eq .W8 (.bin .and .W8 x (.bin .merge .W8 (.reg .rsi) (.ite c (.lit 1) (.lit 0)))) (.lit 0)).eval E =
      decide (f = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, hc, ↓reduceIte, Gf2.low8_replaceLow, hx]
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;> decide

/-- The merge flag's test on an empty vector. -/
theorem flagZ (E : Env) (x : Sym) :
    (SBool.cmp .eq .W8 (.bin .and .W8 x (.bin .merge .W8 (.reg .rsi) (.lit 0))) (.lit 0)).eval E = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  rw [show low .W8 (BitVec.ofNat 64 0) = 0 by decide,
    show ∀ y : BitVec 8, y &&& 0 = 0 from fun _ => BitVec.and_zero]
  decide

theorem kindT (E : Env) (x : Sym) {f : Nat} (hf : f < 3) (hx : x.eval E = BitVec.ofNat 64 f) :
    (SBool.not (.cmp .eq .W32 x (.lit 1))).eval E = !decide (f = 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, hx]
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 by omega) with rfl | rfl | rfl <;> decide

theorem neT (E : Env) (a b : Sym) : (SBool.not (.cmp .eq .W64 a b)).eval E = !decide (a.eval E = b.eval E) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rfl

/-- RCX at the merge, a nonempty vector: the last term's address. -/
theorem rcx_eval (E : Env) (h : E.load 1 16 8 ≠ 0) : rcxS.eval E = lastS.eval E := by
  simp only [rcxS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  have h' : (E.load 1 16 8 == BitVec.ofNat 64 0) = false := by simp only [beq_eq_false_iff_ne]; exact h
  simp only [h', Bool.false_eq_true, ↓reduceIte]

/-- The merge test's condition on RCX. -/
theorem rcx_ne (E : Env) (h : rcxS.eval E ≠ 0) :
    (SBool.not (.cmp .eq .W64 (.bin .and .W64 rcxS rcxS) (.lit 0))).eval E = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  exact h

theorem lastS_eval (E : Env) : lastS.eval E =
    E.load 1 8 8 + (E.load 1 16 8 + E.load 1 16 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 +
      BitVec.ofNat 64 18446744073709551576 := by
  simp only [lastS, slotS, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem slotS_eval (E : Env) : slotS.eval E =
    E.load 1 8 8 + (E.load 1 16 8 + E.load 1 16 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 := by
  simp only [slotS, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem len5S_eval (E : Env) : len5S.eval E = E.load 1 16 8 + E.load 1 16 8 * BitVec.ofNat 64 4 := by
  simp only [len5S, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

/-! ## Addresses -/

theorem len5_eq (L : Nat) :
    BitVec.ofNat 64 L + BitVec.ofNat 64 L * BitVec.ofNat 64 4 = BitVec.ofNat 64 (5 * L) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem mul8_eq (L : Nat) : BitVec.ofNat 64 (5 * L) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (40 * L) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem last_eq (p : BitVec 64) {L : Nat} (hL : 1 ≤ L) (hL' : L < 2 ^ 56) :
    p + BitVec.ofNat 64 (5 * L) * BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551576 = eA p (L - 1) := by
  have e : (BitVec.ofNat 64 18446744073709551576).toNat = 18446744073709551576 := rfl
  have h : BitVec.ofNat 64 (40 * L) + BitVec.ofNat 64 18446744073709551576 = BitVec.ofNat 64 (40 * (L - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 40 * L < 2 ^ 64 by omega),
      show 40 * L + 18446744073709551576 = 40 * (L - 1) + 2 ^ 64 by omega, Nat.add_mod_right]
  unfold eA
  rw [mul8_eq, BitVec.add_assoc, h]

theorem slot2_eq (p : BitVec 64) {L : Nat} (hL : 1 ≤ L) (hL' : L < 2 ^ 56) :
    p + BitVec.ofNat 64 (5 * L) * BitVec.ofNat 64 8 = eA p (L - 1) + BitVec.ofNat 64 40 := by
  have h : BitVec.ofNat 64 (40 * L) = BitVec.ofNat 64 (40 * (L - 1)) + BitVec.ofNat 64 40 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 40 * (L - 1) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (40 : Nat) < 2 ^ 64 by decide),
      show 40 * (L - 1) + 40 = 40 * L by omega]
  unfold eA
  rw [mul8_eq, h, BitVec.add_assoc]

end

end X86.Pilot.FmAdd
