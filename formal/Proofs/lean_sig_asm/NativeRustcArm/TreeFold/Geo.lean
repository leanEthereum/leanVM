module

public import NativeRustcArm.Callees
public import NativeRustcArm.Spec.TreeFold
public import NativeRustcArm.LayerRead.Glue
public import NativeRustcArm.TreeFold.Exec

/-!
# `tree_fold`: the geometry

SP at the entry is `S`, the frame (`fAt`) its 624 bytes below SP, and the stack the function and its
callees use the 1200 bytes below SP (`Chg`). `Geo` is `TreeFoldPre`'s addresses as numbers. `Fr m0 m`
says that `m` differs from the entry state `m0` only inside `Chg m0`, and unmaps nothing.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher

set_option linter.unusedSectionVars false

@[expose] public section

/-- SP at the entry. -/
def sp0 (m : MachineData) : Nat := m.regs.SP.toBitVec.toNat

/-- The frame's address. -/
def fAt (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec - BitVec.ofNat 64 624

/-- What the function and its callees may change: the stack below SP. -/
def Chg (m : MachineData) (p : BitVec 64) : Prop := sp0 m - 1200 ≤ p.toNat ∧ p.toNat < sp0 m

/-- `a` and `n` bytes from it are outside the stack. -/
def OutStack (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ sp0 m - 1200 ∨ sp0 m ≤ a.toNat

section
variable [Kraken.Labels]

/-- `TreeFoldPre`'s addresses as numbers. -/
structure Geo (m : MachineData) : Prop where
  n1 : 1 ≤ m.regs.X5.toNat
  nLe : m.regs.X5.toNat ≤ 20
  s : 1200 ≤ sp0 m
  al : sp0 m % 16 = 0
  rcw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rcs : OutStack m rcAddr 192
  ow : m.regs.X0.toBitVec.toNat + 20 ≤ 2 ^ 64
  sw : m.regs.X1.toBitVec.toNat + 20 ≤ 2 ^ 64
  kw : m.regs.X2.toBitVec.toNat + 24 ≤ 2 ^ 64
  lw : m.regs.X3.toBitVec.toNat + 20 ≤ 2 ^ 64
  pw : m.regs.X4.toBitVec.toNat + 20 * m.regs.X5.toNat ≤ 2 ^ 64
  oo : OutStack m m.regs.X0.toBitVec 20
  so : OutStack m m.regs.X1.toBitVec 20
  ko : OutStack m m.regs.X2.toBitVec 24
  lo : OutStack m m.regs.X3.toBitVec 20
  po : OutStack m m.regs.X4.toBitVec (20 * m.regs.X5.toNat)
  os : Apart m.regs.X0.toBitVec 20 m.regs.X1.toBitVec 20
  ok : Apart m.regs.X0.toBitVec 20 m.regs.X2.toBitVec 24
  op : Apart m.regs.X0.toBitVec 20 m.regs.X4.toBitVec (20 * m.regs.X5.toNat)
  lk : Apart m.regs.X3.toBitVec 20 m.regs.X2.toBitVec 24

theorem toNat_sub_ofNat'' {a : BitVec 64} {j : Nat} (h : j ≤ a.toNat) :
    (a - BitVec.ofNat 64 j).toNat = a.toNat - j := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  omega

theorem geo_of {m : MachineData} (hpre : TreeFoldPre m) : Geo m := by
  obtain ⟨h1, h2, ⟨hal, hs, -⟩, ⟨-, hrw, hrs⟩, -, ho, -, hs', -, hk, -, hl, -, hp, hos, hok, hop,
    hoo, hso, hko, hlo, hpo, hlk⟩ := hpre
  have hs'' : 1200 ≤ m.regs.SP.toNat := hs
  have hb : (stackBelow m treeFoldStack).toNat = m.regs.SP.toNat - 1200 :=
    toNat_sub_ofNat'' hs''
  have hu : treeFoldStack = 1200 := rfl
  have e1 : sp0 m = m.regs.SP.toNat := rfl
  unfold Apart at hoo hso hko hlo hpo hrs
  rw [hb] at hoo hso hko hlo hpo hrs
  refine ⟨h1, h2, by rw [e1]; exact hs'', by rw [e1]; exact hal, hrw, ?_, ho, hs', hk, hl, hp,
    ?_, ?_, ?_, ?_, ?_, hos, hok, hop, hlk⟩
  · unfold OutStack; rw [e1]; exact hrs.imp id fun h => by omega
  · unfold OutStack; rw [e1]; exact hoo.imp id fun h => by omega
  · unfold OutStack; rw [e1]; exact hso.imp id fun h => by omega
  · unfold OutStack; rw [e1]; exact hko.imp id fun h => by omega
  · unfold OutStack; rw [e1]; exact hlo.imp id fun h => by omega
  · unfold OutStack; rw [e1]; exact hpo.imp id fun h => by omega

theorem fAt_toNat {m : MachineData} (g : Geo m) : (fAt m).toNat = sp0 m - 624 :=
  toNat_sub_ofNat'' (by have := g.s; unfold sp0 at this; omega)

theorem sp0_lt (m : MachineData) : sp0 m < 2 ^ 64 := m.regs.SP.toBitVec.isLt

/-- An address `n` bytes of the frame in. -/
theorem fAt_add {m : MachineData} (g : Geo m) {i : Nat} (hi : i ≤ 624) :
    (fAt m + BitVec.ofNat 64 i).toNat = sp0 m - 624 + i := by
  have := sp0_lt m; have := g.s
  rw [toNat_add_ofNat' (by rw [fAt_toNat g]; omega), fAt_toNat g]

/-- The addresses in the stack are in `InRange`, as numbers. -/
theorem chg_of_inRange {m : MachineData} {a : BitVec 64} {n : Nat} {p : BitVec 64}
    (h1 : sp0 m - 1200 ≤ a.toNat) (h2 : a.toNat + n ≤ sp0 m) (h3 : InRange a n p) : Chg m p := by
  have := sp0_lt m
  rw [inRange_iff (by omega)] at h3
  exact ⟨by omega, by omega⟩

/-- **After the entry state's changes**: only `Chg m0` differs, and nothing is unmapped. -/
structure Fr (m0 m : MachineData) : Prop where
  same : SameOutside m0.dmem m.dmem (Chg m0)
  kept : Kept m0.dmem m.dmem

theorem Fr.refl (m0 : MachineData) : Fr m0 m0 := ⟨fun _ _ => rfl, fun _ h => h⟩

/-- `Fr` after a step that changes memory only in `R ⊆ Chg m0` and unmaps nothing. -/
theorem Fr.step {m0 m m' : MachineData} (hf : Fr m0 m) {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem R) (hR : ∀ p, R p → Chg m0 p) (hk : Kept m.dmem m'.dmem) :
    Fr m0 m' where
  same p hp := by rw [hs p fun h => hp (hR p h)]; exact hf.same p hp
  kept p hp := hk p (hf.kept p hp)

theorem Fr.call {m0 m m' : MachineData} (hf : Fr m0 m) {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem R) (hR : ∀ p, R p → Chg m0 p) (hsv : Saved m m') :
    Fr m0 m' := hf.step hs hR hsv.2.2

/-- Addresses outside the stack are as at the entry. -/
theorem Fr.get {m0 m : MachineData} (hf : Fr m0 m) {a : BitVec 64} {i n : Nat} (hi : i < n)
    (ho : OutStack m0 a n) (hnw : a.toNat + n ≤ 2 ^ 64) :
    m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  refine hf.same _ fun hc => ?_
  unfold Chg at hc
  rw [toNat_add_ofNat' (by omega)] at hc
  unfold OutStack at ho
  omega

theorem Fr.bytesAt {m0 m : MachineData} (hf : Fr m0 m) {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt m0.dmem a bs) (ho : OutStack m0 a bs.length) (hnw : a.toNat + bs.length ≤ 2 ^ 64) :
    BytesAt m.dmem a bs := fun i hi => by
  rw [hf.get hi ho hnw]; exact h i hi

theorem Fr.bytesOf {m0 m : MachineData} (hf : Fr m0 m) {a : BitVec 64} {n : Nat}
    (ho : OutStack m0 a n) (hnw : a.toNat + n ≤ 2 ^ 64) : bytesOf m.dmem a n = bytesOf m0.dmem a n :=
  bytesOf_congr fun _ hi => hf.get hi ho hnw

/-- A range of the stack is mapped. -/
theorem mapped_stack {m0 : MachineData} (hst : StackOk m0 treeFoldStack)
    {a : BitVec 64} {n : Nat} (h1 : sp0 m0 - 1200 ≤ a.toNat) (h2 : a.toNat + n ≤ sp0 m0) :
    Mapped m0.dmem a n := fun i hi => by
  have := sp0_lt m0
  obtain ⟨-, hle, hmap⟩ := hst
  have hT : treeFoldStack = 1200 := rfl
  rw [hT] at hle hmap
  have hb := toNat_sub_ofNat'' (a := m0.regs.SP.toBitVec) (j := 1200) hle
  have e1 : sp0 m0 = m0.regs.SP.toBitVec.toNat := rfl
  have := hmap (a.toNat - (sp0 m0 - 1200) + i) (by omega)
  rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 1200 + BitVec.ofNat 64 (a.toNat - (sp0 m0 - 1200) + i) =
    a + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega), hb]
      omega] at this

theorem Fr.mapped {m0 m : MachineData} (hf : Fr m0 m) (hst : StackOk m0 treeFoldStack)
    {a : BitVec 64} {n : Nat} (h1 : sp0 m0 - 1200 ≤ a.toNat) (h2 : a.toNat + n ≤ sp0 m0) :
    Mapped m.dmem a n := fun i hi => hf.kept _ (mapped_stack hst h1 h2 i hi)

end

end

end NativeRustcArm.TreeFold
