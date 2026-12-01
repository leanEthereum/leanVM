module

public import X86.Pilot.LogBelowEntry

/-!
# `GPow::log_below`: the call to `dlog`

`dlogPre`: `dlog`'s precondition from the frame (its result's slot at `FL + 24`, its window below the frame). `dlogMid`:
after it, the memory `Mid` (a new box is fresh, so apart from all data memory; an old one is kept). `dlogCall`: the
call, to `At59`.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248

@[expose] public section

/-- The label of `GPow::dlog`. -/
def dlogL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow4dlog"

/-- A narrowed apartness, on the first range. -/
theorem apart_out {a W b : BitVec 64} {n nW k : Nat} (h : Apart W nW b k) (h1 : W.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ W.toNat + nW) : Apart a n b k := by
  unfold Apart at h ⊢
  omega

/-- Bytes not data memory after a run that kept data memory were not before. -/
theorem newIn_back {d0 d1 : DataMem} (hk : Kept d0 d1) {b : BitVec 64} {n : Nat} (h : Dlog.NewIn d1 b n) :
    Dlog.NewIn d0 b n := fun i hi => by
  cases e : d0.get? (b + BitVec.ofNat 64 i) with
  | none => rfl
  | some y =>
    have := hk _ (by rw [e]; rfl)
    rw [h i hi] at this
    cases this

section
variable [AllocModel] [XHostV]

/-- Places of `dlog`'s machine as numbers. -/
theorem dlogGeo {m m1 : MachineData} (hpre : Pre m) (hsp : rspOf m1 = FL m)
    (hdi : reg m1 .rdi = FL m + BitVec.ofNat 64 24) :
    (Dlog.WD m1).toNat = (rspOf m).toNat - (stack + 400) ∧ (Dlog.retP m1).toNat = (rspOf m).toNat - 88 := by
  have g := hpre.geo
  have gf := g.f
  have glo := g.lo
  have gtop := g.top
  refine ⟨?_, ?_⟩
  · unfold Dlog.WD
    rw [hsp, toNat_below (by omega), gf]
    omega
  · unfold Dlog.retP
    rw [hdi, toNat_add_ofNat _ _ (by omega), gf]
    omega

/-- **`dlog`'s precondition** from the frame. -/
theorem dlogPre {m m1 : MachineData} (hpre : Pre m) (hsp : rspOf m1 = FL m)
    (hdi : reg m1 .rdi = FL m + BitVec.ofNat 64 24) (hsi : reg m1 .rsi = selfOf m)
    (hfW : SameOutside m.dmem m1.dmem (InRange (WL m) (stack + 424))) (hk : Kept m.dmem m1.dmem)
    (hdf : m1.df = m.df) : Dlog.Pre m1 := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have al := hpre.al
  obtain ⟨hWD, hR⟩ := dlogGeo hpre hsp hdi
  have hS : Dlog.selfOf m1 = selfOf m := hsi
  have c1 : (WL m).toNat ≤ (Dlog.WD m1).toNat := by omega_only [gw, glo, hWD]
  have c2 : (Dlog.WD m1).toNat + (stack + 296) ≤ (WL m).toNat + (stack + 432) := by omega_only [gw, glo, hWD]
  have c3 : (WL m).toNat ≤ (Dlog.retP m1).toNat := by omega_only [gw, glo, hR]
  have c4 : (Dlog.retP m1).toNat + 32 ≤ (WL m).toNat + (stack + 432) := by omega_only [gw, glo, gtop, hR]
  obtain ⟨wM, wN⟩ := hpre.win hk c1 c2
  obtain ⟨rM, rN⟩ := hpre.win hk c3 c4
  have wn424 : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  refine ⟨by rw [hsp, gf]; omega_only [glo], by rw [hsp, gf]; omega_only [glo, al], wM, wN, apart_out hpre.wG c1 c2,
    by rw [hdf]; exact hpre.df, by rw [hS]; exact hpre.sMap.of_kept hk, by rw [hS]; exact hpre.sNw,
    by rw [hS]; exact hpre.sG, by rw [hS]; exact apart_in hpre.sW c1 c2, rM, rN, apart_out hpre.wG c3 c4,
    by unfold Apart; omega_only [hWD, hR, glo], by rw [hS]; exact (apart_in hpre.sW c3 c4).symm, fun i hi => ?_,
    hpre.tNw, hpre.tG, apart_in hpre.tW c1 c2, apart_in hpre.tW c3 c4, by rw [hS]; exact hpre.tS, fun hB => ?_⟩
  · rw [hfW _ fun hx => ?_]
    · exact hpre.tAt i hi
    rw [F64Inv.stepBytes_length] at hi
    exact not_inRange_of_apart (hpre.tW.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) hpre.tNw
      wn424 hi hx
  · rw [hS] at hB ⊢
    have bx := (Mid.frame hpre hfW hk).bOk hB
    exact ⟨bx.ok, ⟨apart_in bx.w.b c1 c2, apart_in bx.w.t c1 c2⟩,
      ⟨apart_in bx.w.b c3 c4, apart_in bx.w.t c3 c4⟩⟩

/-- A range apart from the window, the `GPow`'s 96 bytes and the registry, data memory: not in `dlog`'s changes. -/
theorem notChg {m m1 : MachineData} (hpre : Pre m) (hsp : rspOf m1 = FL m)
    (hdi : reg m1 .rdi = FL m + BitVec.ofNat 64 24) (hsi : reg m1 .rsi = selfOf m) {a : BitVec 64} {n : Nat}
    (ha : NoWrap a n) (hm : Mapped m1.dmem a n) (hW : Apart a n (WL m) (stack + 432))
    (hs : Apart a n (selfOf m) 96) (hG : Apart a n base size) : ∀ i < n, ¬Dlog.Chg m1 (a + BitVec.ofNat 64 i) := by
  have g := hpre.geo
  have gw := g.w
  have glo := g.lo
  obtain ⟨hWD, hR⟩ := dlogGeo hpre hsp hdi
  have hS : Dlog.selfOf m1 = selfOf m := hsi
  have wn := hpre.wNw
  unfold NoWrap at wn
  have sn := hpre.sNw
  unfold NoWrap at sn
  have e88 : (selfOf m + BitVec.ofNat 64 88).toNat = (selfOf m).toNat + 88 :=
    toNat_add_ofNat _ _ (by omega_only [sn])
  intro i hi hx
  rcases hx with hx | hx | hx | hx | hx
  · exact not_inRange_of_apart (apart_in hW (by omega_only [gw, glo, hWD, hR]) (by omega_only [gw, glo, hWD, hR,
    wn])) ha
      (by unfold NoWrap; omega_only [gw, glo, hWD, hR, wn]) hi hx
  · rw [hS] at hx
    exact not_inRange_of_apart (apart_in hs (by omega_only [e88]) (by omega_only [e88])) ha (n88 hpre) hi hx
  · exact not_inRange_of_apart (apart_in hW (by omega_only [gw, glo, hWD, hR]) (by omega_only [gw, glo, hWD, hR,
    wn])) ha
      (by unfold NoWrap; omega_only [gw, glo, hWD, hR, wn]) hi hx
  · exact not_inRange_of_apart hG ha base_nw hi hx
  · have := hm i hi
    rw [hx] at this
    cases this

/-- **The memory after `dlog`**: `Mid`. -/
theorem dlogMid {m m1 m2 : MachineData} (hpre : Pre m) (hsp : rspOf m1 = FL m)
    (hdi : reg m1 .rdi = FL m + BitVec.ofNat 64 24) (hsi : reg m1 .rsi = selfOf m)
    (hfW : SameOutside m.dmem m1.dmem (InRange (WL m) (stack + 424))) (hk : Kept m.dmem m1.dmem)
    (hq : Dlog.Post m1 m2) : Mid m m2.dmem := by
  have g := hpre.geo
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨hWD, hR⟩ := dlogGeo hpre hsp hdi
  have hS : Dlog.selfOf m1 = selfOf m := hsi
  have wn := hpre.wNw
  unfold NoWrap at wn
  have wn424 : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have rN : NoWrap (Dlog.retP m1) 32 := by unfold NoWrap; omega_only [hR, glo, gtop]
  have dN : NoWrap (Dlog.WD m1) (stack + 288) := by unfold NoWrap; omega_only [hWD, glo, gtop]
  obtain ⟨-, -, hok, hold, hnew, hgl, -, -⟩ := hq
  rw [hS] at hok hold hnew
  have hb1 := box_frame hpre hfW
  have hlv : ∀ q, (m.dmem.get? q).isSome → live m2.dmem q = live m.dmem q := fun q hq =>
    (hgl.lv q (hk q hq)).trans (hpre.live hfW q)
  have hold' : Dlog.boxOf m.dmem (selfOf m) ≠ 0 → Dlog.boxOf m2.dmem (selfOf m) = Dlog.boxOf m.dmem (selfOf m) :=
    fun h0 => (hold (by rw [hb1]; exact h0)).trans hb1
  have wM1 : Mapped m1.dmem (WL m) (stack + 432) := hpre.wMap.of_kept hk
  have gp := hpre.gp
  refine ⟨(hfW.trans hgl.so).mono fun q hq => ?_, hk.trans hgl.kp, hlv, hold', fun hB => ?_, fun h0 hB => ?_⟩
  · rcases hq with hq | hq
    · exact .inr (.inl hq)
    rcases hq with hq | hq | hq | hq | hq
    · rw [inRange_iff rN, hR] at hq
      rw [inRange_iff wn424]
      omega_only [hq, gw, glo, gtop]
    · rw [hS] at hq
      exact .inl hq
    · rw [inRange_iff dN, hWD] at hq
      rw [inRange_iff wn424]
      omega_only [hq, gw, glo, gtop]
    · exact .inr (.inr (.inl hq))
    · refine .inr (.inr (.inr ?_))
      cases e : m.dmem.get? q with
      | none => rfl
      | some y =>
        have := hk q (by rw [e]; rfl)
        rw [hq] at this
        cases this
  · by_cases h0 : Dlog.boxOf m.dmem (selfOf m) = 0
    · obtain ⟨n1, n2⟩ := hnew (by rw [hb1]; exact h0)
      have hn := Dlog.BabyOk.nz hok
      have fr : ∀ {a : BitVec 64} {n : Nat}, Mapped m1.dmem a n → NoWrap a n → 0 < n →
          Dlog.Away m2.dmem (Dlog.boxOf m2.dmem (selfOf m)) a n := fun hm ha hn0 =>
        ⟨GPowX.apart_none hm ha hn0 (by decide) n1, GPowX.apart_none hm ha hn0 (by omega_only [hn]) n2⟩
      have l1 := gp.len1
      have l2 := gp.lenle
      refine ⟨hok, fr wM1 hpre.wNw (by omega_only []), fr (hpre.sMap.of_kept hk) hpre.sNw (by decide),
        fr (gp.pMap.of_kept hk) gp.pNw (by omega_only [l1, l2]), fun hn' => ?_, fun hn' => ?_⟩
      · exact fr ((gp.idx.tbl hn').1.of_kept hk) (gp.idx.tbl hn').2.1 (by omega_only [hn'])
      · exact fr ((gp.crs.tbl hn').1.of_kept hk) (gp.crs.tbl hn').2.1 (by omega_only [hn'])
    · rw [hold' h0]
      have bx := hpre.box h0
      obtain ⟨bx1, hP1, hN1⟩ := bx.keep hfW
        (fun i hi => not_inRange_of_apart (bx.w.b.mono (Nat.le_refl _) (by omega_only [])) bx.ok.nw wn424 hi)
        (fun i hi => not_inRange_of_apart (bx.w.t.mono (Nat.le_refl _) (by omega_only [])) bx.ok.tnw wn424 hi)
        fun _ => hpre.live hfW _
      have hn1 := Dlog.BabyOk.nz bx1.ok
      exact (bx1.keep hgl.so
        (notChg hpre hsp hdi hsi bx1.ok.nw bx1.ok.map bx1.w.b bx1.s.b bx1.ok.bG)
        (notChg hpre hsp hdi hsi bx1.ok.tnw (bx1.ok.ok.tbl hn1).1 bx1.w.t bx1.s.t (bx1.ok.ok.tbl hn1).2.2.1)
        fun _ => hgl.lv _ (by have := (bx1.ok.ok.tbl hn1).1 0 (by omega_only [hn1]); rwa [BitVec.add_zero] at this)).1
  · obtain ⟨n1, n2⟩ := hnew (by rw [hb1]; exact h0)
    exact ⟨newIn_back hk n1, newIn_back hk n2⟩

end

end

end X86.Pilot.LogBelow
