module

public import X86.Pilot.NC36Inv

/-!
# The claim blocks task: the slots across a change

`Done.keep`: the slots done so far survive any change confined to the registry, the stack window, bytes that are no
data memory, and the slots not yet written (a walk's frame writes, `eq_part`, the store of the next slot).
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.BasisEq (fresh_out inR_mono)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
theorem Blk.fr {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) : Fresh m.dmem d p n :=
  ⟨h.nw, h.fresh, h.map, h.rg⟩

omit [XHostV] [AllocModel] in
theorem outB {m : MachineData} {i o : Nat} (h1 : sOf m ≤ i) :
    outE m i + BitVec.ofNat 64 o = outE m (sOf m) + BitVec.ofNat 64 (40 * (i - sOf m) + o) := by
  unfold outE
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

omit [XHostV] [AllocModel] in
theorem outE_s {m : MachineData} {b : Nat} (h1 : sOf m ≤ b) :
    outE m b = outE m (sOf m) + BitVec.ofNat 64 (40 * (b - sOf m)) := by
  have h := outB (m := m) (o := 0) h1
  rwa [BitVec.add_zero, Nat.add_zero] at h

/-- A byte of the outputs from `b` on is outside the outputs before `b`. -/
theorem out_tail {m : MachineData} (hpre : Pre m) {b u : Nat} (hsb : sOf m ≤ b) (hu : u < 40 * (b - sOf m)) :
    ¬InRange (outE m b) (40 * (eOf m - b)) (outE m (sOf m) + BitVec.ofNat 64 u) := by
  intro h
  have hn := hpre.oNw
  unfold NoWrap at hn
  by_cases hbe : b < eOf m
  · have hb40 : 40 * (b - sOf m) + 40 * (eOf m - b) = 40 * (eOf m - sOf m) := by omega
    rw [inRange_iff (by rw [outE_nat hpre hsb hbe]; omega_only [hn, hb40]), outE_nat hpre hsb hbe,
      toNat_add_ofNat _ _ (by omega_only [hn, hb40, hu])] at h
    omega_only [h, hu]
  · unfold InRange at h
    omega

/-- A read-only input's words as at the entry. -/
theorem ro_word {m : MachineData} (hpre : Pre m) {d : DataMem} {b : Nat} (hb : b ≤ eOf m)
    (hf : SameOutside m.dmem d (XT m b)) {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with h | h | h | h
  · exact not_inRange_of_apart (hr.o.mono (Nat.le_refl _) (Nat.mul_le_mul_left _ (by omega))) hr.nw
      (hpre.oNw.mono (Nat.mul_le_mul_left _ (by omega))) (by omega) h
  · exact not_inRange_of_apart hr.g hr.nw base_nw (by omega) h
  · exact not_inRange_of_apart (hr.w.mono (Nat.le_refl _) (by omega_only [])) hr.nw
      (hpre.stk.wNw.mono (by omega_only [])) (by omega) h
  · have := hr.map (o + j) (by omega)
    rw [h] at this
    exact absurd this (by decide)

/-- The slots' capacities and pointers survive the changes `Done.keep` allows. -/
theorem pc_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b : Nat} (hkm : Kept m.dmem d)
    (hsb : sOf m ≤ b) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ a, Y a → InRange base size a ∨ InRange (W 488 m) (stack + 496) a ∨ d.get? a = none ∨
      InRange (outE m b) (40 * (eOf m - b)) a) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < b) (hb : b ≤ eOf m) :
    capS m d' i = capS m d i ∧ ptrS m d' i = ptrS m d i := by
  have wN : NoWrap (W 488 m) (stack + 496) := hpre.stk.wNw.mono (by omega_only [])
  have hw : ∀ o, o + 8 ≤ 40 →
      word d' (outE m i + BitVec.ofNat 64 o) = word d (outE m i + BitVec.ofNat 64 o) := by
    intro o ho
    refine hf.word fun j hj hy => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, outB h1] at hy
    have hu : 40 * (i - sOf m) + (o + j) < 40 * (b - sOf m) := by omega
    rcases hY _ hy with h' | h' | h' | h'
    · exact not_inRange_of_apart hpre.oG hpre.oNw base_nw (by omega) h'
    · exact not_inRange_of_apart hpre.oW hpre.oNw wN (by omega) h'
    · have := hkm _ (hpre.oMap (40 * (i - sOf m) + (o + j)) (by omega))
      rw [h'] at this
      exact absurd this (by decide)
    · exact out_tail hpre hsb hu h'
  refine ⟨?_, hw 8 (by decide)⟩
  have e := hw 0 (by decide)
  rw [BitVec.add_zero] at e
  unfold capS
  rw [e]

/-- **The slots done survive a change** confined to the registry, the window, non-data bytes and the slots from `b`. -/
theorem Done.keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b : Nat} (hkm : Kept m.dmem d)
    (h : Done m d b) (hsb : sOf m ≤ b) (hb : b ≤ eOf m) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ a, Y a → InRange base size a ∨ InRange (W 488 m) (stack + 496) a ∨ d.get? a = none ∨
      InRange (outE m b) (40 * (eOf m - b)) a) (hk : Kept d d')
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) : Done m d' b := by
  have hon := hpre.oNw
  have wN : NoWrap (W 488 m) (stack + 496) := hpre.stk.wNw.mono (by omega_only [])
  have wM : Mapped m.dmem (W 488 m) (stack + 488 + 8) := hpre.stk.wMap
  have hbs : 40 * (b - sOf m) ≤ 40 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  have oMb : Mapped m.dmem (outE m b) (40 * (eOf m - b)) := by
    rw [outE_s hsb]
    exact hpre.oMap.shift (by omega)
  have nO : ∀ u, u < 40 * (b - sOf m) → ¬Y (outE m (sOf m) + BitVec.ofNat 64 u) := by
    intro u hu hy
    rcases hY _ hy with h' | h' | h' | h'
    · exact not_inRange_of_apart hpre.oG hpre.oNw base_nw (by omega) h'
    · exact not_inRange_of_apart hpre.oW hpre.oNw wN (by omega) h'
    · have := hkm _ (hpre.oMap u (by omega))
      rw [h'] at this
      exact absurd this (by decide)
    · exact out_tail hpre hsb hu h'
  have nB : ∀ {p : BitVec 64} {n : Nat}, Blk m d p n → ∀ u < n, ¬Y (p + BitVec.ofNat 64 u) := by
    intro p n hB u hu hy
    rcases hY _ hy with h' | h' | h' | h'
    · exact not_inRange_of_apart hB.rg hB.nw base_nw hu h'
    · exact fresh_out hB.fr wM hu (inR_mono h' (by omega_only []))
    · have := hB.map u hu
      rw [h'] at this
      exact absurd this (by decide)
    · exact fresh_out hB.fr oMb hu h'
  have hw : ∀ i, sOf m ≤ i → i < b → ∀ o, o + 8 ≤ 40 →
      word d' (outE m i + BitVec.ofNat 64 o) = word d (outE m i + BitVec.ofNat 64 o) := by
    intro i h1 h2 o ho
    refine hf.word fun j hj hy => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, outB h1] at hy
    exact nO _ (by omega) hy
  have hc : ∀ i, sOf m ≤ i → i < b → capS m d' i = capS m d i ∧ ptrS m d' i = ptrS m d i := by
    intro i h1 h2
    refine ⟨?_, hw i h1 h2 8 (by decide)⟩
    have e := hw i h1 h2 0 (by decide)
    rw [BitVec.add_zero] at e
    unfold capS
    rw [e]
  refine ⟨fun i h1 h2 => ?_, fun i1 i2 h1 h2 h3 => ?_⟩
  · obtain ⟨hcap, hptr⟩ := hc i h1 h2
    have hS := h.slot i h1 h2
    have hB := hS.blk
    have hG := G_pos m
    have hcs := hS.cap
    refine ⟨hcap ▸ hS.cap, hcap ▸ hS.c63, ?_, (hw i h1 h2 16 (by decide)).trans hS.len, ?_,
      (hw i h1 h2 24 (by decide)).trans hS.fst, (hw i h1 h2 32 (by decide)).trans hS.lst⟩
    · rw [hcap, hptr]
      refine ⟨hB.ne, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, ?_⟩
      have h0 := hB.map 0 (by omega)
      rw [BitVec.add_zero] at h0
      rw [hl _ h0]
      exact hB.lv
    · rw [hptr]
      intro t ht
      obtain ⟨t0, t1⟩ := hS.tbl t ht
      have hbw : ∀ o, o + 8 ≤ capS m d i * 16 → word d' (ptrS m d i + BitVec.ofNat 64 o) =
          word d (ptrS m d i + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj hy => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hy
        exact nB hB _ (by omega) hy
      refine ⟨(hbw _ (by omega)).trans t0, ?_⟩
      rw [← add_ofNat_add, hbw _ (by omega), add_ofNat_add]
      exact t1
  · rw [(hc i1 h1 (by omega)).1, (hc i1 h1 (by omega)).2, (hc i2 (by omega) h3).1, (hc i2 (by omega) h3).2]
    exact h.ap i1 i2 h1 h2 h3

end

end

end X86.Pilot.NC36Model
