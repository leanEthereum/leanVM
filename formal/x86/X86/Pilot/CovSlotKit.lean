module

public import X86.Pilot.CovPassKit
public import X86.Pilot.CovSlotWalks

/-!
# `coverage::sorted_firsts`: the slot's facts

- `slot_congr`: the pass, block and slot facts over ghosts that agree on 25 to 44 and memory keeping both blocks'
  words.
- `hel_two`, `pw_two`: two new element regions, each in a heap range, apart.
- `slot_bounds`: the slot's numbers as `Sl` gives them.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill

@[expose] public section

section
variable {m0 : MachineData}

/-- **The pass's facts over agreeing ghosts**. -/
theorem slot_congr {g g' : Nat → BitVec 64} {d d' : MachineData} {ord : List Nat} {t lo : Nat}
    (he : ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j)
    (hw : ∀ (p : BitVec 64) (l : List Nat) (t : Nat), (p = g 25 ∨ p = g 26) → t ≤ nOf m0 → Words d p l t →
      Words d' p l t)
    (hs : Src m0 g d ord) (hb : Blk m0 g t lo) (hl : Sl m0 g d ord lo) :
    Src m0 g' d' ord ∧ Blk m0 g' t lo ∧ Sl m0 g' d' ord lo := by
  have e25 := he 25 (by decide) (by decide)
  have e26 := he 26 (by decide) (by decide)
  have e32 := he 32 (by decide) (by decide)
  have e33 := he 33 (by decide) (by decide)
  have e34 := he 34 (by decide) (by decide)
  have e35 := he 35 (by decide) (by decide)
  have e39 := he 39 (by decide) (by decide)
  have e40 := he 40 (by decide) (by decide)
  have e41 := he 41 (by decide) (by decide)
  have e42 := he 42 (by decide) (by decide)
  have e43 := he 43 (by decide) (by decide)
  have e44 := he 44 (by decide) (by decide)
  obtain ⟨hst, hws⟩ := hs
  obtain ⟨b1, b2, b3, b4⟩ := hb
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hl
  have hsl : slotOf g ≤ nOf m0 := by
    have : (g 42).toNat ≤ nOf m0 := by rw [l3]; exact Nat.min_le_right _ _
    unfold slotOf
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [wOf, slotOf, e25, e26, e32, e33, e34, e35, e39, e40, e41, e42, e43, e44]
  · exact hst
  · exact hw _ _ _ (.inl rfl) (Nat.le_refl _) hws
  all_goals first | assumption | exact hw _ _ _ (.inr rfl) hsl l11

/-- **Two new element regions** each inside its heap range. -/
theorem hel_two {B : Cut2H} {g' : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} {h1 h2 : Nat}
    (hB : B.hregs = [(1, h1), (2, h2)]) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (hr1 : (B.regions g')[1]? = some (b1, n1)) (hr2 : (B.regions g')[2]? = some (b2, n2))
    (hw1 : ∃ x, L[h1]? = some x ∧ Within b1 n1 x.1 x.2) (hw2 : ∃ x, L[h2]? = some x ∧ Within b2 n2 x.1 x.2) :
    ∀ q ∈ B.hregs, ∀ (b : BitVec 64) (n : Nat), (B.regions g')[q.1]? = some (b, n) →
      ∃ x, L[q.2]? = some x ∧ Within b n x.1 x.2 := by
  intro q hq b n hb
  rw [hB] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hw1
  · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hw2

/-- **Two new element regions apart**. -/
theorem pw_two {B : Cut2H} {g' : Nat → BitVec 64} (hlen : B.rs.length = 3) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (hr1 : (B.regions g')[1]? = some (b1, n1)) (hr2 : (B.regions g')[2]? = some (b2, n2))
    (hap : Apart b1 n1 b2 n2) :
    ∀ r1 r2 b1' b2' n1' n2', 1 ≤ r1 → 1 ≤ r2 → r1 ≠ r2 → (B.regions g')[r1]? = some (b1', n1') →
      (B.regions g')[r2]? = some (b2', n2') → Apart b1' n1' b2' n2' := by
  intro r1 r2 b1' b2' n1' n2' h1 h2 hne hb1 hb2
  have l1 := lt_of_region hb1
  have l2 := lt_of_region hb2
  rw [hlen] at l1 l2
  have : (r1 = 1 ∧ r2 = 2) ∨ (r1 = 2 ∧ r2 = 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb1
    rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb1
    obtain ⟨rfl, rfl⟩ := hb2
    exact hap
  · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb1
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb1
    obtain ⟨rfl, rfl⟩ := hb2
    unfold Apart at hap ⊢
    omega

/-- `src[x]`'s address inside the source. -/
theorem srcAt_toNat {g : Nat → BitVec 64} {x : Nat} (hs : (g 25).toNat + nOf m0 * 8 ≤ 2 ^ 64) (hx : x < nOf m0)
    {y : BitVec 64} (hy : y.toNat = x) :
    (BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 y (BitVec.ofNat 64 8))).toNat = (g 25).toNat + 8 * x := by
  rw [add_toNat (by rw [mul8_toNat (by omega)]; omega), mul8_toNat (by omega), hy]
  omega

/-- The slot's numbers. -/
theorem slot_bounds {g : Nat → BitVec 64} {d : MachineData} {ord : List Nat} {lo : Nat} (hl : Sl m0 g d ord lo) :
    (g 42).toNat ≤ nOf m0 ∧ (g 41).toNat ≤ (g 42).toNat ∧ slotOf g = (g 43).toNat + (g 44).toNat - (g 41).toNat ∧
      slotOf g < nOf m0 := by
  have h3 := hl.hi
  have := Nat.min_le_right (lo + 2 * wOf g) (nOf m0)
  have := hl.slt
  have := hl.jmid
  have := hl.jhi
  refine ⟨by omega, by omega, rfl, by omega⟩

theorem cnd_nult {x y : BitVec 64} {v : Bool} (h : (!CmpOp.apply .ult .W64 x y) = v) :
    x.toNat < y.toNat ↔ v = false := by
  rw [← h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]

theorem cnd_neq {x y : BitVec 64} {v : Bool} (h : (!CmpOp.apply .eq .W64 x y) = v) : x = y ↔ v = false := by
  rw [← h]
  simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq]

theorem cnd_le {x y : BitVec 64} {v : Bool} (h : (CmpOp.apply .ult .W64 x y || CmpOp.apply .eq .W64 x y) = v) :
    x.toNat ≤ y.toNat ↔ v = true := by
  rw [← h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h1
    rcases Nat.lt_or_ge x.toNat y.toNat with h2 | h2
    · exact .inl h2
    · exact .inr (BitVec.eq_of_toNat_eq (by omega))
  · rintro (h1 | rfl)
    · omega
    · exact Nat.le_refl _

/-- `infer` keeps ghost `j` (or leaves it). -/
def keeps (L : List (Nat × Sym)) (lo hi : Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun i => L.lookup (lo + i) == some (.var (lo + i)) || L.lookup (lo + i) == none

/-- **The ghosts an edge keeps**. -/
theorem g'_keeps [XHost] {σ0 : List (Nat × Sym)} {A B : Cut2H} {S : SState} {env : Env} {lo hi : Nat}
    (h : keeps (infer σ0 [] A.toCut B.toCut S) lo hi = true) :
    ∀ j, lo ≤ j → j ≤ hi → At2H.g' σ0 A B S env j = env.vars j := by
  intro j h1 h2
  have := List.all_eq_true.mp h (j - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (j - lo) = j by omega] at this
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h3 | h3
  · exact At2H.g'_eq h3
  · exact At2H.g'_keep h3

/-- The source order's entries: `n` of them, distinct, below `n`. -/
theorem ord_facts {w : Nat} {ord : List Nat} (h : St m0 w ord) :
    ord.length = nOf m0 ∧ (∀ i, i < nOf m0 → ord.getD i 0 < nOf m0) ∧
      ∀ i j, i < nOf m0 → j < nOf m0 → i ≠ j → ord.getD i 0 ≠ ord.getD j 0 := by
  have hl : ord.length = nOf m0 := by rw [h.perm.length_eq, List.length_range]
  have hnd : ord.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  refine ⟨hl, fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.mp (h.perm.mem_iff.mp (List.getElem_mem _))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    intro he
    exact hij ((hnd.getElem_inj).mp he)

/-- A claim's address `cl + 64 a`. -/
theorem cla_toNat {cl : BitVec 64} {a n : Nat} (hc : cl.toNat + 64 * n ≤ 2 ^ 64) (ha : a < n) :
    (BinOp.apply .add .W64 cl (BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 6))).toNat =
      cl.toNat + 64 * a := by
  have h1 : (BitVec.ofNat 64 a).toNat = a := lit_toNat (by omega)
  rw [add_toNat (by rw [shl6_toNat (by rw [h1]; omega), h1]; omega), shl6_toNat (by rw [h1]; omega), h1]
  omega

theorem add0_eq (x : BitVec 64) : BinOp.apply .add .W64 x (BitVec.ofNat 64 0) = x := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_zero x

end

end

end X86.Pilot.CovPass
