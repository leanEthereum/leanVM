module

public import NativeRustcArm.Spec.WotsLeaf
public import NativeRustcArm.Hasher.Bytes
public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.Bytes

/-!
# `wots_leaf`: where things are

From the entry state `m0` (SP `S0`): the frame `F = S0 - 2336` (2240 bytes of locals, then the 96
bytes of saved registers), the stack below it that the callees use (`wotsLeafStack` bytes below
`S0`), the output, seed, key, message and signature as numbers (`Geo`, `geo_of`), and what the
body's states change (`ChgW`: the output and the stack).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher

@[expose] public section

/-- SP at the entry. -/
def sp0 (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec
/-- The frame's address. -/
def frA (m : MachineData) : BitVec 64 := sp0 m - 2336#64
/-- The output's address. -/
def outA (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- `pk_seed`'s address. -/
def seedA (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
/-- The key's address. -/
def keyA (m : MachineData) : BitVec 64 := m.regs.X2.toBitVec
/-- The message's address. -/
def msgA (m : MachineData) : BitVec 64 := m.regs.X3.toBitVec
/-- The signature's address. -/
def sigA (m : MachineData) : BitVec 64 := m.regs.X5.toBitVec

/-- What the body's states change: the output and the stack. -/
def ChgW (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (outA m0) 61 p ∨ InRange (stackBelow m0 wotsLeafStack) wotsLeafStack p

/-- `WotsLeafPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  s : 2928 ≤ m0.regs.SP.toNat
  al : m0.regs.SP.toNat % 16 = 0
  o : m0.regs.X0.toBitVec.toNat + 61 ≤ 2 ^ 64
  p : m0.regs.X1.toBitVec.toNat + 20 ≤ 2 ^ 64
  k : m0.regs.X2.toBitVec.toNat + 24 ≤ 2 ^ 64
  x : m0.regs.X3.toBitVec.toNat + 20 ≤ 2 ^ 64
  g : m0.regs.X5.toBitVec.toNat + 800 ≤ 2 ^ 64
  os : m0.regs.X0.toBitVec.toNat + 61 ≤ m0.regs.SP.toNat - 2928 ∨ m0.regs.SP.toNat ≤ m0.regs.X0.toBitVec.toNat
  ps : m0.regs.X1.toBitVec.toNat + 20 ≤ m0.regs.SP.toNat - 2928 ∨ m0.regs.SP.toNat ≤ m0.regs.X1.toBitVec.toNat
  ks : m0.regs.X2.toBitVec.toNat + 24 ≤ m0.regs.SP.toNat - 2928 ∨ m0.regs.SP.toNat ≤ m0.regs.X2.toBitVec.toNat
  xs : m0.regs.X3.toBitVec.toNat + 20 ≤ m0.regs.SP.toNat - 2928 ∨ m0.regs.SP.toNat ≤ m0.regs.X3.toBitVec.toNat
  gs : m0.regs.X5.toBitVec.toNat + 800 ≤ m0.regs.SP.toNat - 2928 ∨ m0.regs.SP.toNat ≤ m0.regs.X5.toBitVec.toNat
  op : m0.regs.X0.toBitVec.toNat + 61 ≤ m0.regs.X1.toBitVec.toNat ∨ m0.regs.X1.toBitVec.toNat + 20 ≤ m0.regs.X0.toBitVec.toNat
  ok : m0.regs.X0.toBitVec.toNat + 61 ≤ m0.regs.X2.toBitVec.toNat ∨ m0.regs.X2.toBitVec.toNat + 24 ≤ m0.regs.X0.toBitVec.toNat
  ox : m0.regs.X0.toBitVec.toNat + 61 ≤ m0.regs.X3.toBitVec.toNat ∨ m0.regs.X3.toBitVec.toNat + 20 ≤ m0.regs.X0.toBitVec.toNat
  og : m0.regs.X0.toBitVec.toNat + 61 ≤ m0.regs.X5.toBitVec.toNat ∨ m0.regs.X5.toBitVec.toNat + 800 ≤ m0.regs.X0.toBitVec.toNat
  pk : m0.regs.X1.toBitVec.toNat + 20 ≤ m0.regs.X2.toBitVec.toNat ∨ m0.regs.X2.toBitVec.toNat + 24 ≤ m0.regs.X1.toBitVec.toNat
  px : m0.regs.X1.toBitVec.toNat + 20 ≤ m0.regs.X3.toBitVec.toNat ∨ m0.regs.X3.toBitVec.toNat + 20 ≤ m0.regs.X1.toBitVec.toNat
  kx : m0.regs.X2.toBitVec.toNat + 24 ≤ m0.regs.X3.toBitVec.toNat ∨ m0.regs.X3.toBitVec.toNat + 20 ≤ m0.regs.X2.toBitVec.toNat

theorem toNat_sub_ofNat'' {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  have h2 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h2]
  omega

theorem stackBelow_toNat (m : MachineData) (h : 2928 ≤ m.regs.SP.toNat) :
    (stackBelow m wotsLeafStack).toNat = m.regs.SP.toNat - 2928 :=
  toNat_sub_ofNat'' (n := wotsLeafStack) h

end
public section

theorem geo_of [Kraken.Labels] {m0 : MachineData} (hpre : WotsLeafPre m0) : Geo m0 := by
  obtain ⟨⟨hal, hs, -⟩, -, -, ho, -, hp, -, hk, -, hx, -, hg, hos, hps, hks, hxs, hgs, hop, hok, hox, hog, hpk, hpx, hkx, -⟩ :=
    hpre
  have hs' : 2928 ≤ m0.regs.SP.toNat := hs
  have hb := stackBelow_toNat m0 hs'
  have hu : wotsLeafStack = 2928 := rfl
  unfold Apart at hos hps hks hxs hgs hop hok hox hog hpk hpx hkx
  rw [hb, hu] at hos hps hks hxs hgs
  exact ⟨hs', hal, ho, hp, hk, hx, hg, by omega, by omega, by omega, by omega, by omega, hop, hok, hox, hog, hpk, hpx, hkx⟩

end

public section

theorem frA_toNat {m0 : MachineData} (g : Geo m0) : (frA m0).toNat = m0.regs.SP.toNat - 2336 := by
  have := g.s
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  exact toNat_sub_ofNat'' (a := sp0 m0) (n := 2336) (by unfold sp0; omega)

theorem stk_toNat {m0 : MachineData} (g : Geo m0) :
    (stackBelow m0 wotsLeafStack).toNat = m0.regs.SP.toNat - 2928 :=
  stackBelow_toNat m0 g.s

/-- The frame and the stack below it are mapped at the entry. -/
theorem mapped_frame0 [Kraken.Labels] {m0 : MachineData} (hpre : WotsLeafPre m0) :
    Mapped m0.dmem (frA m0) 2336 := fun i hi => by
  have g := geo_of hpre
  have h := hpre.1.2.2 (592 + i) (by show 592 + i < 2928; omega)
  have e : m0.regs.SP.toBitVec - BitVec.ofNat 64 wotsLeafStack + BitVec.ofNat 64 (592 + i) =
      frA m0 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have h1 := stk_toNat g
    have h2 := frA_toNat g
    have hlt := m0.regs.SP.toBitVec.isLt
    have hs := g.s
    have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
    show (stackBelow m0 wotsLeafStack + BitVec.ofNat 64 (592 + i)).toNat = _
    rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega), h1, h2]
    omega
  rw [e] at h
  exact h

/-- The bytes at `F + j` are not in the `k` bytes below `F`. -/
theorem not_inRange_below {F : BitVec 64} {k j : Nat} (hk : k ≤ F.toNat) (hj : F.toNat + j < 2 ^ 64) :
    ¬InRange (F - BitVec.ofNat 64 k) k (F + BitVec.ofNat 64 j) := by
  have h1 : (F - BitVec.ofNat 64 k).toNat = F.toNat - k := toNat_sub_ofNat'' hk
  rw [inRange_iff (by omega), h1, toNat_add_ofNat' hj]
  omega

/-- **A callee keeps the frame's bytes** outside its output (`o`, `n` in the frame) and the stack
below the frame (`k` bytes). -/
theorem keep_frame {d d' : DataMem} {F : BitVec 64} {o n k c : Nat} {bs : List UInt8}
    (hF : F.toNat + 2336 ≤ 2 ^ 64) (hk : k ≤ F.toNat) (hon : o + n ≤ 2336)
    (hcl : c + bs.length ≤ 2336) (hdisj : c + bs.length ≤ o ∨ o + n ≤ c)
    (hs : SameOutside d d' (fun p ↦ InRange (F + BitVec.ofNat 64 o) n p ∨
      InRange (F - BitVec.ofNat 64 k) k p))
    (h : BytesAt d (F + BitVec.ofNat 64 c) bs) : BytesAt d' (F + BitVec.ofNat 64 c) bs := by
  intro i hi
  have hi' : c + i < 2336 := by omega
  have e : F + BitVec.ofNat 64 c + BitVec.ofNat 64 i = F + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e, hs]
  · rw [← e]; exact h i hi
  · rintro (hr | hr)
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact absurd hr (by simp [InRange])
      · rw [inRange_add_iff (by omega) (by omega) hn] at hr
        omega
    · exact not_inRange_below hk (by omega) hr

theorem inRange_stack {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (stackBelow m0 wotsLeafStack) wotsLeafStack p ↔
      m0.regs.SP.toNat - 2928 ≤ p.toNat ∧ p.toNat < m0.regs.SP.toNat := by
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hu : wotsLeafStack = 2928 := rfl
  have h1 := stk_toNat g
  rw [inRange_iff (by rw [h1, hu]; omega), h1, hu]
  omega

theorem inRange_frame {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (frA m0) 2336 p ↔
      m0.regs.SP.toNat - 2336 ≤ p.toNat ∧ p.toNat < m0.regs.SP.toNat := by
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have h1 := frA_toNat g
  rw [inRange_iff (by omega), h1]
  omega

/-- The frame is among the bytes the body changes. -/
theorem chg_frame {m0 : MachineData} (g : Geo m0) {p : BitVec 64} (h : InRange (frA m0) 2336 p) :
    ChgW m0 p := by
  have hs := g.s
  right
  rw [inRange_stack g]
  rw [inRange_frame g] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1, h2⟩

/-- Bytes of the frame are among the bytes the body changes. -/
theorem chg_sub {m0 : MachineData} (g : Geo m0) {o n : Nat} (hon : o + n ≤ 2336) {p : BitVec 64}
    (h : InRange (frA m0 + BitVec.ofNat 64 o) n p) : ChgW m0 p := by
  apply chg_frame g
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact absurd h (by simp [InRange])
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)] at h
  rw [inRange_frame g]
  omega

/-- The `k ≤ 592` bytes below the frame are among the bytes the body changes. -/
theorem chg_below {m0 : MachineData} (g : Geo m0) {k : Nat} (hk : k ≤ 592) {p : BitVec 64}
    (h : InRange (frA m0 - BitVec.ofNat 64 k) k p) : ChgW m0 p := by
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  right
  have h1 : (frA m0 - BitVec.ofNat 64 k).toNat = m0.regs.SP.toNat - 2336 - k :=
    by rw [toNat_sub_ofNat'' (by omega), hf]
  rw [inRange_iff (by omega), h1] at h
  rw [inRange_stack g]
  omega

end

end NativeRustcArm.WotsLeaf
