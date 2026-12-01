module

public import X86.Pilot.GrpOrdEnd2

/-!
# `child::group_order`: after `free`

`afterFree`: `MemE` after `free(order)`, from 180's memory, the call's walk and `free`'s contract.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Cfg
  X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

theorem afterFree {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {st : MachineState}
    (hA : At180 k m ob rb st) (hn : nOf m ≠ 0) {d1 d2 : MachineData}
    (hf1 : SameOutside st.data.dmem d1.dmem (InRange (B m + BitVec.ofNat 64 8) (16 - 8)))
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = B m + BitVec.ofNat 64 8)
    (hob : live d2.dmem ob = none) (hlo : ∀ q, q ≠ ob → live d2.dmem q = live d1.dmem q)
    (hfr : AFrame d1 d2 (InRange ob (24 * nOf m))) (hso : SavedOut d1 d2 (InRange ob (24 * nOf m)))
    (hcfo : CallFrameOut m (B m) (ws m) (InRange ob (24 * nOf m)) d2) : MemE m rb d2 := by
  obtain ⟨⟨z, nz, lv, -, onz⟩, f, cf, v⟩ := hA.mem
  obtain ⟨-, hF, hlvo⟩ := onz hn
  have g := h.geo
  have fn := h.frame.2.1
  have hwn := h.wNw
  have bnw := base_nw (self := ‹AllocModel›)
  have wb := W_B h
  unfold NoWrap at fn hwn
  have fo := ob_apart h hF hn
  unfold Apart at fo
  have p := hF.1
  unfold NoWrap at p
  have ew : ∀ q, InRange (win d1) stack q → (W m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 8 := fun q hq => by
    have e8 : (rspOf d1).toNat = (B m).toNat + 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega_only [fn])]
    unfold win at hq
    rw [inRange_iff (by rw [toNat_below (by omega_only [e8, g.b, g.lo])]; omega_only [e8, fn, g.b, g.lo]),
      toNat_below (by omega_only [e8, g.b, g.lo]), e8] at hq
    omega_only [hq, wb]
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    not_inRange_of_apart (h.wG.symm.mono (Nat.le_refl _) (by omega_only [])) bnw (h.wNw.mono (by omega_only [])) hi
      (inW h (lo := 8) (hi := 16) (by decide) (by decide) hx)
  -- the bytes `free` and the walk may write
  have notF : ∀ o, 16 ≤ o → o + 8 ≤ 160 → ∀ j < 8,
      ¬(InRange (B m + BitVec.ofNat 64 8) (16 - 8) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        (InRange ob (24 * nOf m) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
          InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
          InRange (win d1) stack (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))) := by
    intro o h1 h2 j hj hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx | hx
    · rw [fr_in h (by decide) (by decide) (by omega)] at hx; omega
    · exact ob_fr h hF hn (by omega) hx
    · exact not_inRange_of_apart h.frame.2.2.1 h.frame.2.1 bnw (by omega) hx
    · have := ew _ hx
      rw [toNat_add_ofNat _ _ (by omega_only [fn, h2, hj])] at this
      omega_only [this, h1]
  have kw : ∀ o, 16 ≤ o → o + 8 ≤ 160 →
      word d2.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    (hfr.word fun j hj hx => notF o h1 h2 j hj (.inr hx)).trans (hf1.word fun j hj hx => notF o h1 h2 j hj (.inl hx))
  -- `runs`' bytes
  have rbK : gN m ≠ 0 → ∀ j < 16 * gN m, d2.dmem.get? (rb + BitVec.ofNat 64 j) = st.data.dmem.get? (rb + BitVec.ofNat
      64 j) ∧
      ¬InRange ob (24 * nOf m) (rb + BitVec.ofNat 64 j) := fun hg j hj => by
    obtain ⟨-, hR, -, hA'⟩ := nz hg
    have a := hA' hn
    have pr := hR.1
    unfold Apart at a
    unfold NoWrap at pr
    have nob : ¬InRange ob (24 * nOf m) (rb + BitVec.ofNat 64 j) := by
      rw [inRange_iff hF.1, toNat_add_ofNat _ _ (by omega_only [pr, hj])]
      omega_only [a, hj]
    have nfr : ¬InRange (B m + BitVec.ofNat 64 8) (16 - 8) (rb + BitVec.ofNat 64 j) := fun hx => by
      have := mapped_in ((h.frame.1.shift (o := 8) (n' := 8) (by decide)))
        (h.frame.2.1.shift (by decide) (by decide)) hx
      rw [hR.2.1 j hj] at this
      exact absurd this (by decide)
    refine ⟨(hfr _ fun hx => ?_).trans (hf1 _ nfr), nob⟩
    rcases hx with hx | hx | hx
    · exact nob hx
    · exact not_inRange_of_apart hR.2.2.2 hR.1 bnw hj hx
    · have := ew _ hx
      have hm := mapped_in (q := rb + BitVec.ofNat 64 j) h.wMap h.wNw ((inRange_iff (by omega_only [hwn])).mpr (by
          omega_only [this, wb]))
      rw [hR.2.1 j hj] at hm
      exact absurd hm (by decide)
  refine ⟨z, fun hg => ?_, fun q hq => ?_, (f.trans hf1).trans hfr |>.mono fun q hq => ?_,
    CallFrame.rebase hcfo rfl fun q hq => ?_, fun pr hpr => ?_, fun r hr => ?_⟩
  · obtain ⟨r0, hR, hlr, -⟩ := nz hg
    have hne : rb ≠ ob := ne_of_apart (((nz hg).2.2.2) hn) (by omega) (by omega)
    refine ⟨r0, ⟨hR.1, hR.2.1, fun i hi => hso.2.1 _ (rbK hg i hi).2 (hk1 _ (hR.2.2.1 i hi)), hR.2.2.2⟩, ?_⟩
    rw [hlo rb hne, hlv1]
    exact hlr
  · by_cases hq' : q = ob
    · exact .inr (hq' ▸ hob)
    · exact .inl ((hlo q hq').trans ((hlv1 q).trans (lv q hq (.inr hq'))))
  · rcases hq with (hq | hq) | hq
    · exact hq
    · exact .inr (.inl (inW h (by decide) (by decide) hq))
    · rcases hq with hq | hq | hq
      · exact .inr (.inr (fresh_none hF hq))
      · exact .inl hq
      · have := ew _ hq
        exact .inr (.inl ((inRange_iff (by omega_only [hwn])).mpr (by omega_only [this, wb])))
  · by_cases hx : InRange ob (24 * nOf m) q
    · rw [fresh_none hF hx] at hq
      exact absurd hq (by decide)
    · exact hcfo.kept q hx hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl | rfl
    · exact (kw 16 (by decide) (by decide)).trans (v (16, _) (by simp))
    · exact (kw 32 (by decide) (by decide)).trans (v (32, _) (by simp))
    · exact (kw 40 (by decide) (by decide)).trans (v (40, _) (by simp))
    · exact (kw 48 (by decide) (by decide)).trans hA.len
  · have hg : gN m ≠ 0 := by omega
    have k : ∀ o, o + 8 ≤ 16 → word d2.dmem (rb + BitVec.ofNat 64 (16 * r + o)) =
        word st.data.dmem (rb + BitVec.ofNat 64 (16 * r + o)) := fun o ho => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (rbK hg _ (by omega)).1
    exact ⟨(k 0 (by decide)).trans (hA.done r hr).1, (k 8 (by decide)).trans (hA.done r hr).2⟩

end

end

end X86.Pilot.GrpOrd
