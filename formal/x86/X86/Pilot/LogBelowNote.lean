module

public import X86.Pilot.LogBelowLoop

/-!
# `GPow::log_below`: the memory after `note`

`notChgN`: a range apart from the `GPow`, its blocks, the registry and `note`'s window misses `note`'s changes.
`noteMem`: from `Mid` and `note`'s postcondition, `MemPost` with the announced `K`.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg

@[expose] public section

/-- A block of freed and fresh bytes after a run that kept data memory, its freed blocks the entry's. -/
theorem newInN_back {d0 d1 : DataMem} {s b : BitVec 64} {k : Nat} (h : GPowN.NewInN d1 s b k) (hk : Kept d0 d1)
    (hF : ∀ q, GPowN.FrN d1 s q → GPowN.FrN d0 s q) : GPowN.NewInN d0 s b k := fun i hi => by
  rcases h i hi with h' | h'
  · exact .inl (hF _ h')
  · refine .inr ?_
    cases e : d0.get? (b + BitVec.ofNat 64 i) with
    | none => rfl
    | some y =>
      have := hk _ (by rw [e]; rfl)
      rw [h'] at this
      cases this

section
variable [AllocModel] [XHostV]

/-- **A range missing `note`'s changes**: data memory, apart from the `GPow`'s 96 bytes, its blocks, the registry
and `note`'s window. -/
theorem notChgN {m : MachineData} (hpre : Pre m) {d1 : DataMem} (hmid : Mid m d1) {a : BitVec 64} {n : Nat}
    (ha : NoWrap a n) (hm : Mapped d1 a n) (hs : Apart a n (selfOf m) 88) (hW : Apart a n (WL m) (stack + 312))
    (hG : Apart a n base size) (hp : Apart a n (ptrW m.dmem (selfOf m)) (capW m.dmem (selfOf m) * 8))
    (hi : mN m.dmem (selfOf m + BitVec.ofNat 64 24) ≠ 0 →
      Apart a n (mP m.dmem (selfOf m + BitVec.ofNat 64 24)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 24)))
    (hc : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 →
      Apart a n (mP m.dmem (selfOf m + BitVec.ofNat 64 56)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 56))) :
    ∀ i < n, ¬GPowN.ChgN d1 (selfOf m) (WL m) (stack + 312) (a + BitVec.ofNat 64 i) := by
  obtain ⟨-, e8, ec, -, -, hiIs, hiP, hcIs, hcP⟩ := hmid.gpow hpre
  have hiN : mN d1 (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) := hiIs.1
  have hcN : mN d1 (selfOf m + BitVec.ofNat 64 56) = mN m.dmem (selfOf m + BitVec.ofNat 64 56) := hcIs.1
  have gp := hpre.gp
  intro i hi' hx
  rcases hx with hx | ((hx | hx) | hx) | hx | hx | hx
  · exact not_inRange_of_apart hs ha (hpre.sNw.mono (by decide)) hi' hx
  · rw [e8, ec] at hx
    exact not_inRange_of_apart hp ha gp.pNw hi' hx
  · rw [hcP, hcN] at hx
    have hn : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 := fun h0 => by
      rw [h0] at hx
      exact absurd hx (by unfold InRange; omega)
    exact not_inRange_of_apart (hc hn) ha (gp.crs.tbl hn).2.1 hi' hx
  · unfold GPowN.FrI at hx
    rw [hiP, hiN] at hx
    have hn : mN m.dmem (selfOf m + BitVec.ofNat 64 24) ≠ 0 := fun h0 => by
      rw [h0] at hx
      exact absurd hx (by unfold InRange; omega)
    exact not_inRange_of_apart (hi hn) ha (gp.idx.tbl hn).2.1 hi' hx
  · exact not_inRange_of_apart hG ha base_nw hi' hx
  · exact not_inRange_of_apart hW ha (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)) hi' hx
  · have := hm i hi'
    rw [hx] at this
    cases this

/-- **The memory after `note(K)`**, from `Mid` before it. -/
theorem noteMem {m m1 m2 : MachineData} (hpre : Pre m) (hmid : Mid m m1.dmem) {K : Nat}
    (hn : notedM m = some K) (hK : K < 2 ^ 30) (hS : selfOf m1 = selfOf m) (hup : upOf m1 = K)
    (hWN : GPowN.WN m1 = WL m) (hq : GPowN.Post m1 m2) : MemPost m m2.dmem := by
  obtain ⟨gp1, e8, ec, e16, hpw, hiIs, hiP, hcIs, hcP⟩ := hmid.gpow hpre
  have hiN : mN m1.dmem (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) := hiIs.1
  have hcN : mN m1.dmem (selfOf m + BitVec.ofNat 64 56) = mN m.dmem (selfOf m + BitVec.ofNat 64 56) := hcIs.1
  have gp := hpre.gp
  have l1 := gp.len1
  have l2 := gp.lenle
  have hcl := hpre.cl
  obtain ⟨gp2, hlen, hpv, hcrs, hidx, hnP, hnC, hnI, hgl, -, -⟩ := hq
  simp only [hS, hup, hWN] at gp2 hlen hpv hcrs hidx hnP hnC hnI hgl
  simp only [e16] at hlen hpv hcrs hidx
  have eL : lenN m = max (lenW m.dmem (selfOf m)) (K + 1) := by simp only [lenN, hn]
  have eC : cntN m = K + 1 - lenW m.dmem (selfOf m) := by simp only [cntN, hn]
  have eI : idxN m = stepM (siOf m) (powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) K) (BitVec.ofNat 64 K) := by
    simp only [idxN, hn]
  have hpq : ∀ j < lenW m.dmem (selfOf m), pw m1.dmem (selfOf m) j = pw m.dmem (selfOf m) j := fun j hj =>
    hpw j (by omega_only [hj, l2])
  have hpc := GPowN.powM_congr (by omega_only [l1]) hpq
  have hF : ∀ q, GPowN.FrN m1.dmem (selfOf m) q → GPowN.FrN m.dmem (selfOf m) q := fun q h =>
    GPowN.frN_congr e8 ec hiP hiN hcP hcN h
  -- the box word and the box through `note`
  have sn := hpre.sNw
  have sW := hpre.sW
  have sG := hpre.sG
  unfold NoWrap at sn
  unfold Apart at sW sG
  have e88 : (selfOf m + BitVec.ofNat 64 88).toNat = (selfOf m).toNat + 88 :=
    toNat_add_ofNat _ _ (by omega_only [sn])
  have hX88 : ∀ i < 8, ¬GPowN.ChgN m1.dmem (selfOf m) (WL m) (stack + 312)
      (selfOf m + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) :=
    notChgN hpre hmid (n88 hpre) (fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hpre.sMap.of_kept hmid.kp _ (by omega_only [hi]))
      (by unfold Apart; omega_only [e88]) (by unfold Apart; omega_only [e88, sW])
      (by unfold Apart; omega_only [e88, sG]) hpre.a88.hp.symm (fun hn => (hpre.a88.hi hn).symm)
      (fun hn => (hpre.a88.hc hn).symm)
  have hbw : Dlog.boxOf m2.dmem (selfOf m) = Dlog.boxOf m1.dmem (selfOf m) := hgl.so.word hX88
  have hbox : Dlog.boxOf m2.dmem (selfOf m) ≠ 0 → Dlog.BabyOk m2.dmem (Dlog.boxOf m2.dmem (selfOf m)) ∧
      mP m2.dmem (Dlog.boxOf m2.dmem (selfOf m)) = mP m1.dmem (Dlog.boxOf m2.dmem (selfOf m)) ∧
      mN m2.dmem (Dlog.boxOf m2.dmem (selfOf m)) = mN m1.dmem (Dlog.boxOf m2.dmem (selfOf m)) := fun hB => by
    rw [hbw] at hB ⊢
    have bx := hmid.bOk hB
    have hn := Dlog.BabyOk.nz bx.ok
    obtain ⟨t1, -, t3, -⟩ := bx.ok.ok.tbl hn
    have hT := notChgN hpre hmid bx.ok.tnw t1 (bx.s.t.mono (Nat.le_refl _) (by decide))
      (bx.w.t.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) t3 bx.p.t (fun h => (bx.i h).t)
      (fun h => (bx.c h).t)
    exact bx.ok.keep hgl.so
      (notChgN hpre hmid bx.ok.nw bx.ok.map (bx.s.b.mono (Nat.le_refl _) (by decide))
        (bx.w.b.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) bx.ok.bG bx.p.b (fun h => (bx.i h).b)
        (fun h => (bx.c h).b)) hT
      fun _ => hgl.lv _ (fun h => hT 0 (by omega_only [hn]) (by rw [BitVec.add_zero]; exact .inr (.inl h)))
        (by have := t1 0 (by omega_only [hn]); rwa [BitVec.add_zero] at this)
  refine ⟨gp2, hlen.trans eL.symm, fun j hj => ?_, ?_, ?_, newInN_back hnP hmid.kp hF, newInN_back hnC hmid.kp hF,
    newInN_back hnI hmid.kp hF, ⟨(hmid.so.trans hgl.so).mono fun q hq => ?_,
      fun q hFr hq => hgl.mp q (fun h => hFr (hF q h)) (hmid.kp q hq),
      fun q hFr hq => (hgl.lv q (fun h => hFr (hF q h)) (hmid.kp q hq)).trans (hmid.lv q hq)⟩,
    fun h0 => hbw.trans (hmid.bk h0), fun hB => (hbox hB).1, fun h0 hB => ?_⟩
  · rw [eL] at hj
    rw [hpv j hj, hpc j]
  · rw [eC]
    refine GPowN.MapIs.of_eqv hcrs (GPowN.crsM_congr (by omega_only [l1]) hpq (GPowN.MapIs.eqv hcIs) ⟨gp1.crs.pow,
      gp1.crs.big⟩ ?_)
    show mL m1.dmem (selfOf m + BitVec.ofNat 64 56) + _ < _
    rw [hcIs.2.1]
    show mL m.dmem (selfOf m + BitVec.ofNat 64 56) + _ < _
    omega_only [hcl, hK]
  · rw [eI]
    rw [hpc K] at hidx
    exact GPowN.MapIs.of_eqv hidx (GPowN.Eqv.step (GPowN.MapIs.eqv hiIs) ⟨gp1.idx.pow, gp1.idx.big⟩ _ _)
  · rcases hq with (hq | hq | hq | hq) | (hq | hq | hq | hq | hq)
    · exact .inr hq
    · exact .inl (.inr (.inr (.inr (.inl hq))))
    · exact .inl (.inr (.inr (.inl hq)))
    · exact .inl (.inr (.inr (.inr (.inr hq))))
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl (hF q hq)))
    · exact .inl (.inr (.inr (.inl hq)))
    · exact .inl (.inr (.inr (.inr (.inl (hq.mono (Nat.add_le_add_left (by decide) stack))))))
    · refine .inl (.inr (.inr (.inr (.inr ?_))))
      cases e : m.dmem.get? q with
      | none => rfl
      | some y =>
        have := hmid.kp q (by rw [e]; rfl)
        rw [hq] at this
        cases this
  · obtain ⟨-, hP, hN⟩ := hbox hB
    rw [hbw] at hB hP hN
    obtain ⟨n1, n2⟩ := hmid.bNew h0 hB
    rw [hbw, hP, hN]
    exact ⟨n1, n2⟩

end

end

end X86.Pilot.LogBelow
