module

public import X86.Pilot.LeafCoordGP

/-!
# `leaf::coord_at`, `Sum`'s recursive call: its precondition and its value

`SumOk m q cs`: the `Coord` at RDI is `Sum(cs)`, its elements at `q`. The callee at element `j` has the caller's
row, `base` and tables, its stack the caller's below this frame (`recPre`); its value is the caller's model's at
`cs[j]` (`coordAt_congr`: only the tables' first `2^32` powers and the row's words are read).
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt X86.Cfg

@[expose] public section

theorem sumAt_congr {g g' row row' : Nat → BitVec 64} {base : BitVec 64} :
    ∀ (cs : List Coord) (acc : BitVec 64), (∀ i (h : i < cs.length), coordAt g row base cs[i] =
      coordAt g' row' base cs[i]) → sumAt g row base acc cs = sumAt g' row' base acc cs
  | [], _, _ => rfl
  | c :: cs, acc, h => by
    simp only [sumAt]
    rw [show coordAt g row base c = coordAt g' row' base c from h 0 (by simp)]
    exact sumAt_congr cs _ fun i hi => h (i + 1) (by simp; omega)

/-- **The value's congruence**: the tables' powers below `2^32` and the row's words. -/
theorem coordAt_congr {d : DataMem} {Y : BitVec 64 → Prop} {p : BitVec 64} {c : Coord} (h : CoordAt d Y p c)
    {len : Nat} {base : BitVec 64} (hT : TableOk len base c) {g g' row row' : Nat → BitVec 64}
    (hg : ∀ e < 2 ^ 32, g e = g' e) (hr : ∀ i < len, row i = row' i) :
    coordAt g row base c = coordAt g' row' base c := by
  induction h with
  | const => rfl
  | col _ _ _ => cases hT with | col h => exact hr _ h
  | gcol _ hm _ hk =>
    cases hT with
    | gcol h =>
      simp only [coordAt]
      rw [hr _ h, hg _ (by rw [← hk]; exact wordN4_lt (hm.shift (by omega)))]
  | prod _ hm _ _ hk =>
    cases hT with
    | prod h1 h2 =>
      simp only [coordAt]
      rw [hr _ h1, hr _ h2, hg _ (by rw [← hk]; exact wordN4_lt (hm.shift (by omega)))]
  | index => rfl
  | pub => rfl
  | sum _ _ _ _ _ _ _ _ ih =>
    cases hT with
    | sum h => exact sumAt_congr _ _ fun i hi => ih i hi (h i hi)

variable [XHostV]

/-- `Sum(cs)` at RDI, its elements at `q`. -/
structure SumOk (m : MachineData) (q : BitVec 64) (cs : List Coord) : Prop where
  c : cOf m = .sum cs
  lt : cs.length < 2 ^ 59
  nw : NoWrap q (32 * cs.length)
  y : ∀ i < 32 * cs.length, Ym m (q + BitVec.ofNat 64 i)
  ch : ∀ i (h : i < cs.length), CoordAt m.dmem (Ym m) (q + BitVec.ofNat 64 (32 * i)) cs[i]
  ok : ∀ i (h : i < cs.length), TableOk (lenOf m) (baseOf m) cs[i]

omit [XHostV] in
theorem notF8 {m : MachineData} {a : BitVec 64} (h : ¬InRange (F m) (nF m + 8) a) :
    ¬InRange (F m) (nF m) a := fun h' => h (by unfold InRange at h' ⊢; omega)

/-- **The recursive call's precondition**, at element `j`. -/
theorem recPre {m : MachineData} (hpre : Pre m) {q : BitVec 64} {cs : List Coord} (hs : SumOk m q cs) {j : Nat}
    (hj : j < cs.length) {d : MachineData} (hdi : pOf d = q + BitVec.ofNat 64 (32 * j)) (hsi : rowOf d = rowOf m)
    (hdx : d.regs.get64 .rdx = m.regs.get64 .rdx) (hcx : baseOf d = baseOf m) (hsp : rspOf d = B m)
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (F m) (nF m))) :
    cOf d = cs[j] ∧ dOf d < dOf m ∧ Pre d := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have hnFd : nF d = 64 * dOf d + 168 := rfl
  have hlen : lenOf d = lenOf m := by unfold lenOf; rw [hdx]
  have hqw := hs.nw
  unfold NoWrap at hqw
  have hlt := hs.lt
  have hX : ∀ a, Ym m a → (m.dmem.get? a).isSome → ¬InRange (F m) (nF m) a := fun a ha _ => notF8 ha.1
  have hpj : ∀ i < 32, ¬InRange (F m) (nF m) (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 i) := fun i hi => by
    rw [← add_ofNat_add]; exact notF8 (hs.y _ (by omega)).1
  have hch : CoordAt d.dmem (Ym m) (pOf d) cs[j] := by rw [hdi]; exact (hs.ch j hj).congr hf hX hpj
  have hc : cOf d = cs[j] := cOf_eq hch
  have hdd : dOf d < dOf m := by
    unfold dOf; rw [hc, hs.c]; exact Coord.depth_lt cs j hj
  have hFd : F d = F m + BitVec.ofNat 64 (64 * (dOf m - dOf d) - 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [show F d = rspOf d - BitVec.ofNat 64 (nF d) from rfl, hsp, toNat_below (by omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  have hFn : (F d).toNat = (F m).toNat + (64 * (dOf m - dOf d) - 64) := by
    rw [hFd]; exact toNat_add_ofNat _ _ (by omega)
  have hYY : ∀ a, Ym m a → Ym d a := fun a ⟨h1, h2, h3⟩ => ⟨fun h => h1 (by
    rw [hFd] at h
    exact InRange.widen h (by omega) hpre.kNw (by omega)), by rw [hsi, hlen]; exact h2, h3⟩
  have hrk := hpre.rk
  have hjk := hpre.jk
  have hlk := hpre.lk
  have hhk := hpre.hk
  have hmk := hpre.mF
  unfold Apart at hrk hjk hlk hhk hmk
  have hpm : (pOf d).toNat = q.toNat + 32 * j := by rw [hdi]; exact toNat_add_ofNat _ _ (by omega)
  refine ⟨hc, hdd, hc ▸ hch.mono hYY, fun i hi => hYY _ ?_, by unfold NoWrap; omega, hc ▸ hlen ▸ hcx ▸ hs.ok j hj,
    by rw [hsi, hlen]; exact hpre.rMap.of_kept hk, by rw [hsi, hlen]; exact hpre.rNw, by rw [hsp]; omega,
    by rw [hsp]; have := hpre.al; omega, ?_, by unfold NoWrap; omega, by rw [hsi, hlen]; unfold Apart; omega,
    hpre.jMap.of_kept hk, hpre.jNw, fun t ht => ?_, by unfold Apart; omega, by rw [hsi, hlen]; exact hpre.jr,
    hpre.lMap.of_kept hk, hpre.lNw, hpre.hMap.of_kept hk, hpre.hNw, hpre.mAt.of_sameOutside hf fun i hi h => ?_,
    hpre.mNw, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega, hpre.lh⟩
  · rw [hdi, ← add_ofNat_add]; exact hs.y _ (by omega)
  · rw [hFd]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [← hpre.jt t ht]
    exact keepF hpre hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  · have : GPow.mBytes.length = 8 := rfl
    rw [inRange_iff (hpre.kNw.mono (by omega)), toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- **The callee's value** is the caller's model at `cs[j]`. -/
theorem recVal {m : MachineData} (hpre : Pre m) {q : BitVec 64} {cs : List Coord} (hs : SumOk m q cs) {j : Nat}
    (hj : j < cs.length) {d : MachineData} (hc : cOf d = cs[j]) (hsi : rowOf d = rowOf m) (hcx : baseOf d = baseOf m)
    (hf : SameOutside m.dmem d.dmem (InRange (F m) (nF m))) :
    val d = coordAt (gpw m) (rowAt m) (baseOf m) cs[j] := by
  pre_facts hpre
  have hlk := hpre.lk
  have hhk := hpre.hk
  have hrk := hpre.rk
  unfold Apart at hlk hhk hrk
  unfold val
  rw [hc, hcx]
  refine coordAt_congr (hs.ch j hj) (hs.ok j hj) (fun e he => ?_) (fun i hi => ?_)
  · unfold gpw GPow.gLo GPow.gHi
    have hw : ∀ a : BitVec 64, ∀ o < 524288, o % 8 = 0 → (a = GPow.loT ∨ a = GPow.hiT) →
        word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun a o ho _ ha => by
      rcases ha with rfl | rfl <;>
        exact keepF hpre hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
          (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    split
    · exact hw _ _ (by omega) (by omega) (.inl rfl)
    · rw [hw _ _ (by omega) (by omega) (.inl rfl), hw _ _ (by omega) (by omega) (.inr rfl)]
  · unfold rowAt
    rw [hsi]
    exact keepF hpre hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

end

end X86.Pilot.LeafCoord
