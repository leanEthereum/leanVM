module

public import X86.Pilot.ReadOwnD2A

/-!
# `Mem::read`, the stronger postcondition: the edge through `grow_one`

`leafA2D`: `leafA2` (copied), its facts for the memory back from `at` and the change from it: the walk writes the
return slot and the cell's state byte, `grow_one` the reads' header, the old and new blocks, the registry and its
window; the new block's bytes the old block's or not data memory before the call; other live blocks kept.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.GrowKit X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat}

/-- **The growth's edge**: `leafA2`'s, with the change from `at`'s memory. -/
theorem leafA2D {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st)
    (hm : Match (cA.envAt k g st.data) wA.S2 st1.data) (hpc : Stop.Ok (cA.envAt k g st.data) k st1 (.call goL 19))
    (hgo : Spec (Labels.label goL) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4))
    (heqc : (cA.envAt k g st.data).load 1 120 8 = (cA.envAt k g st.data).load 1 104 8)
    (hst : (cA.envAt k g st.data).load 2 20 1 ≠ BitVec.ofNat 64 2) :
    Eventually stepX (fun st2 => AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG2 m)
      (gC [] [(.rax, 26)] [(1, 104, 22), (1, 104 + 8, 21)] cA cG wA.S2 (cA.envAt k g st.data) st2.data) st2) st1 := by
  have ca := ca_of hA
  obtain ⟨J, -, hA2⟩ := hA.at2
  obtain ⟨hhd, hel⟩ := keepRd hpre hA hm wwA.2 fitA.2 (by simp)
  have hinf := infA2
  simp only [infOk, Bool.and_eq_true, beq_iff_eq] at hinf
  obtain ⟨⟨⟨i18, i20⟩, i24⟩, i25⟩ := hinf
  obtain ⟨l120, l104, l0, l8, l20⟩ := loadsA hA
  obtain ⟨hw0, -, hl0⟩ := hdr_eq hA.p.hd
  obtain ⟨hw1, hp1, hl1⟩ := hdr_eq hhd
  have hk1 := hm.kept hA.wf
  have hk01 : Kept (m0' m).dmem st1.data.dmem := hA.kept.trans hk1
  have hR1 : (cA.regions g)[1]? = some (MOf m, 144) := by rw [ca.regs]; rfl
  have hself : GrowOne.selfOf st1.data = RV m := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ exA2]
    show (cA.envAt k g st.data).base 1 + BitVec.ofInt 64 (104 : Nat) = _
    rw [Env.base_eq (env := cA.envAt k g st.data) hR1, BitVec.ofInt_natCast]
    rfl
  have hcap1 : GrowOne.capOf st1.data = capAt m.dmem (RV m) := by
    unfold GrowOne.capOf
    rw [hself, hw1]
    rfl
  have hptr1 : GrowOne.ptrOf st1.data = ptrAt m.dmem (RV m) := by
    unfold GrowOne.ptrOf
    rw [hself]
    exact hp1
  have hle := hpre.rv.le
  have hlc : lenAt m.dmem (RV m) = capAt m.dmem (RV m) := by
    have := congrArg BitVec.toNat (show word m.dmem (RV m + BitVec.ofNat 64 16) = word m.dmem (RV m) by
      rw [← hl0, ← hw0, ← l120, ← l104]; exact heqc)
    exact this
  have hosz : GrowOne.osz 4 st1.data = blkAt m.dmem (RV m) 4 := by
    unfold GrowOne.osz blkAt
    rw [hcap1]
  have hnc : GrowOne.newCap 4 st1.data = ncap 4 (capAt m.dmem (RV m)) := by
    unfold GrowOne.newCap
    rw [hcap1]
    rfl
  have hfit := hpre.fit hlc
  have hcok := hpre.rv.capOk
  have hfree : ∀ x, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 4 st1.data) x →
      (m0' m).dmem.get? x = none ∧ ¬InRegs (cA.regions g) x := by
    intro x hx
    rw [hptr1, hosz] at hx
    have hc : capAt m.dmem (RV m) ≠ 0 := by intro h0; unfold blkAt at hx; simp [h0] at hx; unfold InRange at hx; omega
    have hx' : InRange (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) x := by unfold blkAt at hx; simpa [hc] using hx
    refine ⟨blk_X hc hx', ?_⟩
    rw [ca.regs]
    exact blk_notRegs hpre hc (hA.p.bc hc) ca.cN x hx'
  refine AtO.growOne hA (allocWin' hpre) (by decide) hpre.al (by decide) hm hpc hgo rfl okA2 shA2 rfl (by decide)
    (by rw [hcap1]; exact hcok) (by rw [hnc]; exact hfit) (fun hc => ?_) hfree fun st2 hq => ?_
  · rw [hcap1] at hc
    obtain ⟨p00, plv, pmap, pnw, pG, -⟩ := hpre.rv.own hc
    have hblk : blkAt m.dmem (RV m) 4 = capAt m.dmem (RV m) * 4 := by unfold blkAt; simp [hc]
    rw [hptr1, hcap1]
    exact ⟨p00, (live_leaf hA2 (List.mem_append_left _ (reg_memO _ _ _)) hm wwA.2 fitA.2 _).trans (hA.p.lv hc),
      fun i hi => by rw [hel i (by rw [hblk]; exact hi)]; exact pmap i hi, pnw, pG⟩
  · obtain ⟨hc2, hmov, hso, -⟩ := id hq
    obtain ⟨pN0, pNnw, pNmap, pNG, -, hcopy, hfresh, -, hlivN, -, hlo⟩ := hmov
    rw [hptr1, hosz] at hcopy hfresh
    rw [hptr1, hosz, hself] at hso
    rw [hself] at hc2 pN0 pNnw pNmap pNG hcopy hfresh hlivN
    rw [hptr1, hosz, hself] at hlo
    have h1 := hpre.stk.sp
    have h2 := hpre.stk.nat.1
    have h3 := hpre.stk.wNw
    have mN := hpre.mN
    have hrv := rv_nat hpre
    unfold NoWrap at h3 mN
    have hr1 : (rspOf st1.data).toNat = (rspOf m).toNat - 48 := by
      rw [hA.rspCall hm fcA2, show rspOf (m0' m) = rspOf m from rfl, toNat_below (by omega)]
    have hWn : (GrowOne.W st1.data).toNat = (rspOf m).toNat - 48 - (stack + 216) := by
      unfold GrowOne.W
      rw [toNat_below (by omega), hr1]
    -- a byte data memory before the call, outside `grow_one`'s ranges, kept
    have keep2 : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange (RV m) 16 q →
        ¬InRange (ptrAt m.dmem (RV m)) (blkAt m.dmem (RV m) 4) q → ¬InRange base size q →
        ¬InRange (GrowOne.W st1.data) (stack + 216) q → st2.data.dmem.get? q = st1.data.dmem.get? q := by
      intro q hq1 hq2 hq3 hq4 hq5
      refine hso q fun h => ?_
      rcases h with h | h | h | h | h
      · exact hq2 h
      · exact hq3 h
      · have hpN := pNnw
        unfold NoWrap at hpN
        rw [inRange_iff hpN] at h
        obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
        rw [hfresh i hi hq3] at hq1
        cases hq1
      · exact hq4 h
      · exact hq5 h
    -- `self`'s bytes and the cell's miss the old block, the registry and the window
    have hMblk : ∀ q, InRange (MOf m) 144 q → ¬InRange (ptrAt m.dmem (RV m)) (blkAt m.dmem (RV m) 4) q := by
      intro q hq hb
      unfold blkAt at hb
      split at hb
      · unfold InRange at hb
        omega
      · rename_i hc
        exact not_in_apart (hpre.rv.own hc).2.2.2.1 hpre.mN (hpre.rM hc) hb hq
    have hMW : ∀ q, InRange (MOf m) 144 q → ¬InRange (GrowOne.W st1.data) (stack + 216) q := fun q hq hw =>
      not_in_apart hpre.mN h3 hpre.mW hq (inRange_sub h3 (by omega) (by omega) hw)
    have hcblk : ∀ q, InRange (g 18) 21 q → ¬InRange (ptrAt m.dmem (RV m)) (blkAt m.dmem (RV m) 4) q := by
      intro q hq hb
      unfold blkAt at hb
      split at hb
      · unfold InRange at hb
        omega
      · rename_i hc
        exact not_in_apart (hpre.rv.own hc).2.2.2.1 ca.cN (hA.p.bc hc) hb hq
    obtain ⟨ws1, ws2, ws3⟩ := wst1_sub h2 h1 h3 hWn
    have hcW : ∀ q, InRange (g 18) 21 q → ¬InRange (GrowOne.W st1.data) (stack + 216) q := fun q hq hw =>
      not_in_apart ca.cN ws1 ca.cW hq
        (inRange_sub ws1 ws2 ws3 hw)
    have hcM : ∀ q, InRange (g 18) 21 q → ¬InRange (RV m) 16 q := fun q hq hw =>
      not_in_apart ca.cN hpre.mN ca.cMA hq (inRange_sub mN (by omega) (by omega) hw)
    have g18 : gC [] [(.rax, 26)] [(1, 104, 22), (1, 104 + 8, 21)] cA cG wA.S2 (cA.envAt k g st.data) st2.data 18 =
        g 18 := (gC_sv (by decide) (by decide)).trans (by rw [i18]; rfl)
    have hnc4 : GrowOne.newCap 4 st1.data < 2 ^ 64 := by rw [hnc]; omega
    have hcap2 : capAt st2.data.dmem (RV m) = GrowOne.newCap 4 st1.data := by
      unfold capAt
      rw [hc2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc4]
    have hlen2 : word st2.data.dmem (RV m + BitVec.ofNat 64 16) = word m.dmem (RV m + BitVec.ofNat 64 16) := by
      rw [← hl1]
      refine word_congr fun i hi => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hq : InRange (MOf m) 144 (RV m + BitVec.ofNat 64 (16 + i)) := by
        rw [inRange_iff mN, toNat_add_ofNat _ _ (by omega)]
        omega
      refine keep2 _ (hk1 _ (by
          have := hA.wf.mapped 1 _ _ hR1 (104 + 16 + i) (by omega)
          rwa [show MOf m + BitVec.ofNat 64 (104 + 16 + i) = RV m + BitVec.ofNat 64 (16 + i) by
            unfold RV; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]] at this))
        (fun h => by rw [off_in (by omega)] at h; omega) (hMblk _ hq)
        (fun h => not_inRange_of_apart hpre.mG hpre.mN base_nw (i := 104 + 16 + i) (by omega) (by
          rwa [show MOf m + BitVec.ofNat 64 (104 + 16 + i) = RV m + BitVec.ofNat 64 (16 + i) by
            unfold RV; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]])) (hMW _ hq)
    have hlt2 : lenAt m.dmem (RV m) < GrowOne.newCap 4 st1.data := by
      rw [hnc, hlc]
      unfold ncap
      omega
    refine ⟨st.data.dmem, ⟨hA.p.af, by rw [g18]; exact hA.p.cell, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨hA.p.hd, hA.p.el⟩⟩
    · rw [g18, gC_sv (by decide) (by decide), i24]
      exact l0
    · rw [g18, gC_sv (by decide) (by decide), i25]
      exact l8
    · rw [g18, ← l20]
      exact hst
    · rw [g18]
      have hb20 := Store.match_wordN hm hA.wf (r := 2) (o := 20) (w := 1) (b := g 18) (sz' := 21)
        (by rw [memA.2.2.2]; rfl) (by show (cA.regions g)[2]? = _; rw [ca.regs]; rfl) (by decide) (by decide)
      rw [memA.2.1] at hb20
      have hcin : InRange (g 18) 21 (g 18 + BitVec.ofNat 64 20) := addrIn ca.cN (by decide)
      rw [wordN_congr (d := st1.data.dmem) fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        rw [BitVec.add_zero]
        exact keep2 _ (hk1 _ (by have := ca.cM 20 (by decide); exact this)) (hcM _ hcin) (hcblk _ hcin)
          (not_in_apart ca.cN base_nw ca.cG hcin) (hcW _ hcin), hb20]
      rfl
    · refine ⟨by unfold lenAt; rw [hlen2], by
        rw [gC_sv (by decide) (by decide), i20]
        show (cA.envAt k g st.data).load 1 120 8 = _
        rw [l120, hl0]
        unfold lenAt
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], by rw [hcap2]; exact hlt2, by rw [hcap2, hnc]; omega,
        pN0, by rw [hcap2]; exact hlivN, by rw [hcap2]; exact pNmap, by rw [hcap2]; exact pNnw,
        by rw [hcap2]; exact pNG, fun j hj => ?_, fun q hq => ?_⟩
      · unfold u32At
        have hc : capAt m.dmem (RV m) ≠ 0 := by omega
        have hblk : blkAt m.dmem (RV m) 4 = capAt m.dmem (RV m) * 4 := by unfold blkAt; simp [hc]
        refine Store.wordN_move (N := 4 * lenAt m.dmem (RV m)) (fun i hi => ?_) (by omega)
        rw [show ptrAt st2.data.dmem (RV m) = word st2.data.dmem (RV m + BitVec.ofNat 64 8) from rfl,
          hcopy _ (by rw [hblk, hnc]; unfold ncap; omega), hel _ (by rw [hblk]; omega)]
      · rw [hcap2] at hq
        change InRange (word st2.data.dmem (RV m + BitVec.ofNat 64 8)) _ q at hq
        have hpN := pNnw
        unfold NoWrap at hpN
        by_cases ho : InRange (ptrAt m.dmem (RV m)) (blkAt m.dmem (RV m) 4) q
        · have hc : capAt m.dmem (RV m) ≠ 0 := by
            intro h0
            unfold blkAt at ho
            simp [h0] at ho
            unfold InRange at ho
            omega
          have ho' : InRange (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) q := by
            unfold blkAt at ho
            simpa [hc] using ho
          refine ⟨blk_X hc ho', ?_⟩
          have h := blk_notRegs hpre hc (hA.p.bc hc) ca.cN q ho'
          unfold rgs at h ⊢
          rw [g18]
          exact h
        · rw [inRange_iff hpN] at hq
          obtain ⟨i, hi, rfl⟩ := addr_of_range hq.1 hq.2
          have hn1 := hfresh i hi ho
          refine ⟨?_, ?_⟩
          · cases h0 : (m0' m).dmem.get? (word st2.data.dmem (RV m + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) with
            | none => rfl
            | some _ =>
              have := hk01 _ (by rw [h0]; rfl)
              rw [hn1] at this
              cases this
          · rintro ⟨r, b, n, hb, hin⟩
            have hreg : (cA.regions g)[r]? = some (b, n) := by
              rw [ca.regs]
              unfold rgs at hb
              rwa [g18] at hb
            have hnw := hA.wf.noWrap r b n hreg
            rw [inRange_iff hnw] at hin
            obtain ⟨i2, hi2, he⟩ := addr_of_range hin.1 hin.2
            have := hk1 _ (hA.wf.mapped r b n hreg i2 hi2)
            rw [← he, hn1] at this
            cases this

    · -- the change from `at`'s memory
      have hnz : GrowOne.newCap 4 st1.data ≠ 0 := by rw [hnc]; unfold ncap; omega
      have hblk2 : blkAt st2.data.dmem (RV m) 4 = GrowOne.newCap 4 st1.data * 4 := by
        unfold blkAt
        simp [hcap2, hnz]
      refine ⟨((hm.sameOutside_within hA.wf wwA.2).trans hso).mono fun q hq => ?_,
        .inr ⟨hlc, by rw [hcap2, hnc], fun i hi => ?_⟩, fun q n hn hl hmap hout => ?_⟩
      · rcases hq with ⟨x, hx, b, sz, hb, q1, q2⟩ | hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · change (cA.regions g)[0]? = some (b, sz) at hb
            rw [ca.regs] at hb
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            dsimp only at q1 q2
            rw [toNat_below (by omega)] at q1 q2
            exact .inr (.inr (.inr (.inr (.inr ((inRange_iff (x := W 376 m) (n := stack + 384)
              (by omega_only [h3])).mpr ⟨by omega_only [h1, h2, q1], by omega_only [h1, h2, q2]⟩)))))
          · change (cA.regions g)[2]? = some (b, sz) at hb
            rw [ca.regs] at hb
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            refine .inl ?_
            rw [← hA.p.cell]
            exact inRange_of_lim ca.cN (Nat.le_refl _) rfl q1 q2
        · rcases hq with h | h | h | h | h
          · exact .inr (.inl (by unfold InRange at h ⊢; omega))
          · exact .inr (.inr (.inr (.inl h)))
          · refine .inr (.inr (.inl ?_))
            show InRange (ptrAt st2.data.dmem (RV m)) (blkAt st2.data.dmem (RV m) 4) q
            rw [hblk2]
            exact h
          · exact .inr (.inr (.inr (.inr (.inl h))))
          · exact .inr (.inr (.inr (.inr (.inr (inRange_sub (x := W 376 m) (n := stack + 384)
              (by omega_only [h3]) (by omega_only [h1, h2, hWn]) (by omega_only [h1, h2, hWn]) h)))))
      · have hk1' : Kept st.data.dmem st1.data.dmem := hk1
        rw [hcap2] at hi
        by_cases ho : InRange (ptrAt m.dmem (RV m)) (blkAt m.dmem (RV m) 4)
            (ptrAt st2.data.dmem (RV m) + BitVec.ofNat 64 i)
        · exact .inl ho
        · refine .inr ?_
          have hn1 : st1.data.dmem.get? (ptrAt st2.data.dmem (RV m) + BitVec.ofNat 64 i) = none := hfresh i hi ho
          cases h0 : st.data.dmem.get? (ptrAt st2.data.dmem (RV m) + BitVec.ofNat 64 i) with
          | none => rfl
          | some _ =>
            have := hk1' _ (by rw [h0]; rfl)
            rw [hn1] at this
            cases this
      · rw [← (live_leaf hA2 (List.mem_append_left _ (reg_memO _ _ _)) hm wwA.2 fitA.2 q).trans hl]
        refine hlo q (fun hz he => hout 0 hn ?_) (fun he => ?_)
        · rw [he]
          unfold InRd InRange
          simp only [BitVec.add_zero, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod]
          omega
        · have hs : (st1.data.dmem.get? (q + BitVec.ofNat 64 0)).isSome := hk1 _ (hmap 0 hn)
          by_cases ho : InRange (ptrAt m.dmem (RV m)) (blkAt m.dmem (RV m) 4) (q + BitVec.ofNat 64 0)
          · exact hout 0 hn ho
          · have hn0 : st1.data.dmem.get? (q + BitVec.ofNat 64 0) = none := by
              rw [he] at ho ⊢
              exact hfresh 0 (by omega) ho
            rw [hn0] at hs
            cases hs

end

end X86.Pilot.ReadOwn
