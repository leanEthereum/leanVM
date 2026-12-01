module

public import X86.Pilot.EqSumsLib
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `blocks` and the slots' block

`s66Ok`: walk `w66` (`n_tasks`, the columns' slice, `blocks` stored; `rows ≤ hi.len()`, so the skip of `malloc` is
refuted) to 81. `s81Ok`: walk `w81` and `malloc(24 blocks)`. `s84Ok`: walk `w84` (the null trap refuted, the slots'
capacity stored) to 88.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

/-! ## Numbers -/

theorem minLit (x : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 c) = true then x else BitVec.ofNat 64 c) = n64 (min x.toNat c) := by
  rw [ultN]
  apply BitVec.eq_of_toNat_eq
  have hc' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  rw [hc']
  by_cases h : x.toNat < c
  · simp only [h, decide_true, ite_true, n64, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, n64, BitVec.toNat_ofNat]
    omega

theorem mulN (a b : Nat) : BinOp.apply .mul .W64 (n64 a) (n64 b) = n64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, n64]
  rw [BitVec.ofNat_mul]

theorem addN (a b : Nat) : BinOp.apply .add .W64 (n64 a) (n64 b) = n64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, n64]
  rw [BitVec.ofNat_add]

theorem truncN {a : Nat} (h : a < 2 ^ 32) : UnOp.apply .trunc .W32 (n64 a) = n64 a := by
  simp only [UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, n64, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]

theorem nT_lt (m : MachineData) (h : nOf m ≤ 58) : nT m < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega))

theorem bk_le (m : MachineData) : bk m ≤ 128 := by unfold bk; omega

theorem bk_pos (m : MachineData) : 1 ≤ bk m := by
  unfold bk
  have := nT_pos m
  omega

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- `lo` and `hi` through a call that allocates `p`. -/
theorem Tabs.keepNew {m : MachineData} {D : Nat} (hs : Stk (fr D) m) {d d' : DataMem} {lo hi p : BitVec 64}
    {n : Nat} (ht : Tabs m d lo hi) (hF : Fresh d d' p n) (hn : 0 < n)
    (hf : SameOutside d d' (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q)) (hk : Kept d d')
    (hl : ∀ q, q ≠ p → live d' q = live d q) : Tabs m d' lo hi := by
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  have ne : ∀ {q : BitVec 64} {k : Nat}, Bk m d q k → 0 < k → q ≠ p := fun {q k} hq hk0 e => by
    have h1 := hq.fresh.2.2.1 0 hk0
    have h2 := hF.2.1 0 hn
    rw [BitVec.add_zero] at h1 h2
    rw [e, h2] at h1
    exact absurd h1 (by decide)
  have nx : ∀ {q : BitVec 64} {k : Nat}, Bk m d q k → ∀ i < k, ¬(InRange p n (q + BitVec.ofNat 64 i) ∨
      Lw D m (q + BitVec.ofNat 64 i) ∨ InRange base size (q + BitVec.ofNat 64 i)) := fun {q k} hq i hi h => by
    rcases h with h | h
    · have e := EqTab.fresh_none hF h
      have := hq.fresh.2.2.1 i hi
      rw [e] at this
      exact absurd this (by decide)
    · exact hq.notCh hs hi (h.elim .inl (.inr ∘ .inl))
  exact ⟨ht.lB.keep hk (hl lo (ne ht.lB (hpos _))), ht.hB.keep hk (hl hi (ne ht.hB (hpos _))), ht.lh,
    tbl_keep hf (fun i hi' => nx ht.lB i hi') ht.lT, tbl_keep hf (fun i hi' => nx ht.hB i hi') ht.hT⟩

omit [XHostV] in
/-- The slots' block through a change in the stack below the return address. -/
theorem Ab.keepW {m : MachineData} {d d' : DataMem} {lo hi a : BitVec 64} (h : Ab m d lo hi a)
    (hk : Kept d d') (hl : ∀ q, live d' q = live d q) : Ab m d' lo hi a :=
  ⟨h.blk.keep hk (hl a), h.apLo, h.apHi⟩

end

end

end X86.Pilot.EqSums
