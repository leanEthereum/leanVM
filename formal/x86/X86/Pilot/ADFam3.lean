module

public import X86.Pilot.ADFam2

/-!
# `aggregate_deferred_claims`'s dot products: `dispatch`'s precondition and the join

`dpre`: `DispatchKit.Pre` at the entry from `DAt`, the stack and the window's apartness; `joined_res`: on the join
every output entry is its row's dot product; `dotC_congr`: the model's sums read only their first `k` words.
-/

namespace X86.Pilot.ADFam

open X86 X86.Model X86.Sym X86.Pilot.DispatchKit X86.Pilot.ADModel X86.Pilot.SampleVecModel

@[expose] public section

theorem dotC_congr {w w' : Nat → V} {row row' : Nat → BitVec 64} {c : Nat} :
    ∀ k, (∀ j < k, w j = w' j) → (∀ j < k, row j = row' j) → dotC w row c k = dotC w' row' c k := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hw hr
    simp only [dotC]
    rw [ih (fun j hj => hw j (by omega)) (fun j hj => hr j (by omega)), hw k (by omega), hr k (by omega)]

theorem word128_agree {d d' : DataMem} {x : BitVec 64} (h : ∀ j < 16, d'.get? (x + BitVec.ofNat 64 j) =
    d.get? (x + BitVec.ofNat 64 j)) : word128 d' x = word128 d x := by
  have e1 : word d' x = word d x := word_congr fun i hi => h i (by omega)
  have e2 : word d' (x + BitVec.ofNat 64 8) = word d (x + BitVec.ofNat 64 8) := word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (8 + i) (by omega)
  unfold word128
  rw [e2, e1]

section
variable [XHostV] {a : Addr} {D : Nat} {m m' : MachineData}

/-- **`dispatch`'s precondition.** -/
theorem dpre (h : DAt a m) (ht : Spec (callOf m) DotRowsTask.Pre DotRowsTask.Post) (hstk : StackOk m (D + 200))
    (hal : (rspOf m).toNat % 16 = 8) (hdf : m.df = false)
    (hap : ∀ p, InRange (X86.End.stackWin (D + 200) m) (D + 200 + 8) p → ¬(RO a p ∨ InRange a.P (16 * a.nr) p)) :
    DispatchKit.Pre D (fam a (dvOf m.dmem a)) m := by
  have hn : DispatchKit.nOf m = a.nr := by
    unfold DispatchKit.nOf; rw [h.n, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.nr; omega)
  have hon := h.oN
  unfold NoWrap at hon
  refine ⟨hstk, hal, hdf, fun p hp hx => hap p hp ?_, fun s e p hs he hp => ?_,
    fun s1 e1 s2 e2 p h1 h12 h2 he hp1 hp2 => ?_,
    tasks h ht⟩
  · rcases hx with hx | hx
    · exact .inl hx
    · refine .inr ?_
      have hx' : InRange (a.P + BitVec.ofNat 64 (16 * 0)) (16 * (DispatchKit.nOf m - 0)) p := hx
      rw [hn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at hx'
      exact hx'
  · rw [hn] at he
    obtain ⟨c1, c2⟩ := out_nat h hs he hp
    refine ⟨?_, fun hr => ?_⟩
    · show InRange (a.P + BitVec.ofNat 64 (16 * 0)) (16 * (DispatchKit.nOf m - 0)) p
      rw [hn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, inRange_iff h.oN]
      omega
    · have oC := h.oC
      have oW := h.oW
      have oH := h.oH
      have oL := h.oL
      have oR := h.oR
      unfold Apart at oC oW oH oL oR
      have hcn := h.cN
      have hwn := h.wN
      have hhn := h.hN
      have hln := h.lN
      have hrn := h.rN
      unfold NoWrap at hcn hwn hhn hln hrn
      rcases hr with hr | hr | hr | hr | hr
      · rw [inRange_iff h.cN] at hr; omega
      · rw [inRange_iff h.wN] at hr; omega
      · rw [inRange_iff h.hN] at hr; omega
      · rw [inRange_iff h.lN] at hr; omega
      · rw [inRange_iff h.rN] at hr; omega
  · rw [hn] at he
    obtain ⟨a1, b1⟩ := out_nat h h1 (by omega) hp1
    obtain ⟨a2, b2⟩ := out_nat h h2 he hp2
    omega

omit [XHostV] in
/-- **On the join**, every output entry is its row's dot product. -/
theorem joined_res (h : DAt a m) {dv : Nat → V} (hj : Joined (fam a dv) m m') :
    ∀ i < a.nr, word128 m'.dmem (a.P + BitVec.ofNat 64 (16 * i)) = dv i := by
  have hn : DispatchKit.nOf m = a.nr := by
    unfold DispatchKit.nOf; rw [h.n, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.nr; omega)
  have hon := h.oN
  unfold NoWrap at hon
  intro i hi
  refine Joined.each hj (Res := fun i d => word128 d (a.P + BitVec.ofNat 64 (16 * i)) = dv i)
    (fun s e m1 m1' hs he _ hout i h1 h2 => hout.1 i h1 h2) (fun s e i d d' h1 h2 he hag hr => ?_) i (by omega)
  rw [hn] at he
  rw [← hr]
  refine word128_agree fun j hj => hag _ ?_
  show InRange (a.P + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) _
  obtain ⟨e1, hnw⟩ := out_sub h (s := s) (e := e) (by omega) he
  rw [inRange_iff hnw, e1, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end X86.Pilot.ADFam
