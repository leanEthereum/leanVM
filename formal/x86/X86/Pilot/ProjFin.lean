module

public import X86.Pilot.ProjS149
public import X86.Code.F.Project_97fe86b2
public import X86.Sym

/-!
# `Terms::project`: the postcondition

From the frees' state after every part (`FS (tot m)`), a run that at most frees the parts' array, writes the stack and
the registry, and restores the callee-saved registers ends in `Post` (`post_of`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The array's bytes. -/
def AB (m : MachineData) (p a : BitVec 64) : Prop := 0 < tot m ∧ InRange p (24 * tot m) a

/-- **The postcondition** from the frees' end. -/
theorem post_of {D k : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {p c q : BitVec 64} {st92 : MachineState}
    (hA : A92 D k X m p c q st92) {d d' : MachineData} (hfs : FS D X m p c q st92.data.dmem (tot m) d)
    (hS : SameOutside d.dmem d'.dmem (fun a => AB m p a ∨ InRange base size a ∨ InRange (K D X m) (Z D X) a))
    (hk : ∀ a, (d.dmem.get? a).isSome → ¬AB m p a → (d'.dmem.get? a).isSome)
    (hl : ∀ a, (0 < tot m → a ≠ p) → live d'.dmem a = live d.dmem a)
    (hsv : ∀ r, calleeSaved r = true → d'.regs.get64 r = m.regs.get64 r) (hdf : d'.df = m.df) : Post D X m d' := by
  have hP := hA.parts
  have hR := hA.rows
  have hw := h.wNw
  unfold NoWrap at hw
  -- A byte none at the entry is no stack byte.
  have nK : ∀ a, m.dmem.get? a = none → ¬InRange (K D X m) (Z D X) a := fun a h0 hx => by
    have := mapped_in h.wMap (InRange.mono hx (by omega))
    rw [h0] at this
    exact absurd this (by decide)
  have abN : ∀ a, AB m p a → m.dmem.get? a = none := fun a ⟨ht, ha⟩ => fresh_none (hP.arr ht).2.1 ha
  have abPB : ∀ a, AB m p a → PB m st92.data.dmem p a := fun a ha => .inl ha
  -- What the end keeps: bytes data memory at the entry, the rows', the result's.
  have keepW : ∀ {a : BitVec 64} {n : Nat}, (∀ j < n, ¬AB m p (a + BitVec.ofNat 64 j) ∧
      ¬InRange base size (a + BitVec.ofNat 64 j) ∧ ¬InRange (K D X m) (Z D X) (a + BitVec.ofNat 64 j)) →
      n = 8 → word d'.dmem a = word d.dmem a := fun {a n} hj hn => by
    subst hn
    exact hS.word fun j hj' hx => by
      obtain ⟨n1, n2, n3⟩ := hj j hj'
      rcases hx with hx | hx | hx
      · exact n1 hx
      · exact n2 hx
      · exact n3 hx
  have rN : ∀ a, InRange (resP m) 24 a → ¬AB m p a ∧ ¬InRange base size a ∧ ¬InRange (K D X m) (Z D X) a :=
    fun a ha => ⟨fun hab => by
      have := mapped_in h.rMap ha
      rw [abN a hab] at this
      exact absurd this (by decide), fun hg => nboth h.rG h.rNw base_nw ha hg,
      fun hk' => nboth h.rK h.rNw h.wNw ha (InRange.mono hk' (by omega))⟩
  have rw' : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (resP m + BitVec.ofNat 64 o) = word d.dmem (resP m + BitVec.ofNat 64 o) :=
    fun o ho => keepW (n := 8) (fun j hj => rN _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := h.rNw
      unfold NoWrap at this
      exact (inRange_iff h.rNw).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))) rfl
  have w0 : word d'.dmem (resP m) = c := by
    have := rw' 0 (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans hfs.w0
  have w8 : word d'.dmem (resP m + BitVec.ofNat 64 8) = q := (rw' 8 (by decide)).trans hfs.w8
  have w16 := (rw' 16 (by decide)).trans hfs.w16
  have hcap := hR.cap
  -- The rows' bytes.
  have qI : ∀ a, InRange q (16 * (nSeq m * row m)) a → c ≠ 0 ∧ m.dmem.get? a = none ∧ ¬AB m p a ∧
      ¬InRange base size a ∧ ¬InRange (K D X m) (Z D X) a := fun a ha => by
    have hc : c ≠ 0 := fun e => by
      have h0 : c.toNat = 0 := by rw [e]; rfl
      have : nSeq m * row m = 0 := by omega
      rw [this] at ha
      exact absurd ha (by unfold InRange; omega)
    obtain ⟨-, hFr, -⟩ := hR.blk hc
    have hin : InRange q (c.toNat * 16) a := InRange.mono ha (by omega)
    have h0 := fresh_none hFr hin
    exact ⟨hc, h0, fun hab => hR.npb hc a (abPB a hab) hin, fun hg => nboth hFr.2.2.2 hFr.1 base_nw hin hg,
      nK a h0⟩
  refine ⟨?_, ?_, ?_, fun hc0 => ?_, fun qq hqq i hi => ?_, fun a hne ha => ?_, ?_, ?_⟩
  · exact w16
  · unfold capR; rw [w0]; exact hcap
  · unfold capR; rw [w0]; exact hR.c63
  · unfold capR at hc0
    rw [w0] at hc0
    have hc : c ≠ 0 := fun e => hc0 (by rw [e]; rfl)
    obtain ⟨hq0, hFr, hlq⟩ := hR.blk hc
    unfold ptrR capR
    rw [w8, w0]
    have hn0 : 0 < c.toNat * 16 := by omega
    have selfq : InRange q (c.toNat * 16) q := (inRange_iff hFr.1).mpr ⟨Nat.le_refl _, by omega⟩
    refine ⟨hq0, ⟨hFr.1, hFr.2.1, fun i hi => ?_, hFr.2.2.2⟩, ?_⟩
    · have hin : InRange q (c.toNat * 16) (q + BitVec.ofNat 64 i) :=
        (inRange_iff hFr.1).mpr (by have := hFr.1; unfold NoWrap at this; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      refine hk _ (hfs.kept _ (hFr.2.2.1 i hi) fun ⟨b', hb', hc', h'⟩ =>
        hR.npb hc _ (.inr ⟨b', hb', hc', h'⟩) hin)
        fun hab => hR.npb hc _ (abPB _ hab) hin
    · have qnp : 0 < tot m → q ≠ p := fun ht e => by
        have pnw := (hP.arr ht).2.1.1
        unfold NoWrap at pnw
        have hab : AB m p p := ⟨ht, (inRange_iff (hP.arr ht).2.1.1).mpr ⟨Nat.le_refl _, by omega⟩⟩
        exact hR.npb hc p (abPB p hab) (by rw [← e]; exact selfq)
      have qnb : ∀ b' < tot m, pcap st92.data.dmem p b' ≠ 0 → q ≠ pptr st92.data.dmem p b' :=
          fun b' hb' hc' e => by
        obtain ⟨-, hF', -⟩ := (hP.each b' hb').blk hc'
        have self' : InRange (pptr st92.data.dmem p b') (16 * (pcap st92.data.dmem p b').toNat)
            (pptr st92.data.dmem p b') := (inRange_iff hF'.1).mpr ⟨Nat.le_refl _, by have := pos16 hc'; omega⟩
        exact hR.npb hc _ (.inr ⟨b', hb', hc', self'⟩) (by rw [← e]; exact selfq)
      rw [hl q qnp, hfs.lv q qnb]
      exact hlq
  · unfold ptrR
    rw [w8, ← accP_end X m hqq i, ← hfs.rows qq hqq i hi]
    have hql : qq * row m + row m ≤ nSeq m * row m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hqq
    refine keepW (n := 8) (fun j hj => ?_) rfl
    have hc : c ≠ 0 := fun e => by
      have h0 : c.toNat = 0 := by rw [e]; rfl
      omega
    obtain ⟨-, hFr, -⟩ := hR.blk hc
    have qnw := hFr.1
    unfold NoWrap at qnw
    have hin : InRange q (16 * (nSeq m * row m)) (q + BitVec.ofNat 64 (16 * (qq * row m) + 8 * i) +
        BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (inRange_iff (by omega)).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    obtain ⟨-, -, n1, n2, n3⟩ := qI _ hin
    exact ⟨n1, n2, n3⟩
  · have hnp : 0 < tot m → a ≠ p := fun ht e => by
      rw [e, abN p ⟨ht, (inRange_iff (hP.arr ht).2.1.1).mpr ⟨Nat.le_refl _, by omega⟩⟩] at ha
      exact absurd ha (by decide)
    rw [hl a hnp, hfs.lv a fun b' hb' hc' e => by
      obtain ⟨-, hF', -⟩ := (hP.each b' (by omega)).blk hc'
      have := hF'.2.1 0 (pos16 hc')
      rw [BitVec.add_zero, ← e] at this
      rw [this] at ha
      exact absurd ha (by decide)]
    exact hA.fx.lv a ha
  · refine (hA.fx.f.trans (hfs.same.trans hS)).mono fun a ha => ?_
    rcases ha with ha | (ha | ha | ha | ha | ha) | (ha | ha | ha)
    · exact .inr ha
    · exact .inr (.inr (.inr (qI a ha).2.1))
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · obtain ⟨b', hb', hc', h'⟩ := ha
      obtain ⟨-, hF', -⟩ := (hP.each b' hb').blk hc'
      exact .inr (.inr (.inr (fresh_none hF' h')))
    · exact .inr (.inr (.inr (abN a ha)))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inl ha)
  · refine ⟨hsv, fun a ha => ?_, hdf⟩
    have h0 := hA.fx.cf.kept a ha
    refine hk a (hfs.kept a h0 fun ⟨b', hb', hc', h'⟩ => ?_) fun hab => ?_
    · obtain ⟨-, hF', -⟩ := (hP.each b' hb').blk hc'
      rw [fresh_none hF' h'] at ha
      exact absurd ha (by decide)
    · rw [abN a hab] at ha
      exact absurd ha (by decide)

end

end

end X86.Pilot.Proj
