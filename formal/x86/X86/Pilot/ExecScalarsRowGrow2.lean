module

public import X86.Pilot.ExecScalarsRowGrow

/-!
# `cpu::execute::execute_scalars`: the call to `grow_amortized`

`r1_grow`: from `wR1 t`'s call leaf (no room), `grow_amortized(header, len, 3 + n, 4, 4)` by its contract (`Ok`: the
capacity `max(4, 2 cap, len + 3 + n)` fits, by `Rep.rcap` and the rows' length bound), the block moved (`keep_mv`),
to `GrAt`.
-/

namespace X86.Pilot.ExecScalarsRowGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.GrowKit X86.Pilot.GrowAmortized
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMvKeep
open X86.Pilot.ExecScalarsRowStep1

@[expose] public section

variable [AllocModel] [XHostV]

theorem r1_grow {S : Sem} {GR : GRep S} {k : Nat} (hgrow : GrowAmSpec) {m : MachineData} {s : StW S.G}
    {r : ArmR S} {st : MachineState} (hR : RowAt GR k m s r st) (hlt : s.steps < maxSteps) {S' : SState}
    {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1052)).toBitVec) S' st1.data)
    (hl : r1Call r.1 S' = true)
    (hc : (gC r.1).eval (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1052)).toBitVec) = true)
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1052)).toBitVec) k st1
      (.call growL 1052)) :
    Eventually stepX (GrAt GR k m s r) st1 := by
  have bd := hR.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1052)).toBitVec).WF := by
    env_with [hF8] []
  have hl' := hl
  simp only [r1Call, Bool.and_eq_true, beq_iff_eq] at hl'
  obtain ⟨⟨⟨⟨⟨⟨⟨hcom, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hl'
  have hcom' := hcom
  simp only [r1Com, Bool.and_eq_true, beq_iff_eq] at hcom'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, g12⟩, -⟩, g14⟩, g15⟩, g16⟩ := hcom'
  have hw := hR.wid
  have ht := hw.1
  have hn := rowW_le r.1
  have hf0 := frR hm1 hwf g2 (r := 0) rfl (by simp)
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) :=
    hf0.mono fun q hq => scr_of8 hs (inScr8_limR r.1) hq
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hR.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hrow1 := r1_row hR hm1 hcom hf0
  have fA := fun (o n : Nat) (h1 : o + n ≤ 1744) (h2 : offL (limR r.1) o n = true) => walk_agree hs hf0 h1 h2
  obtain ⟨eC, -, eL⟩ := hdrE bd ht (Host.addrOf (k + 1052)).toBitVec
  have hhdr := fA (736 + 24 * r.1) 24 (by omega) (offL_limR (.inr (.inr (by omega))))
  obtain ⟨hcw1, hpw1, hlw1⟩ := vec_hdr (v := tv (Fr m) r.1) hhdr
  -- the numbers
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hWw := w_nat hs hrsp1
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have hLen : lenAt st.data.dmem (tv (Fr m) r.1) = (s.tr.rows r.1).length := len_dec hR.dec.2.2.2 ht
  have hrl := hR.ok.rl r.1
  have hst := hR.ok.steps
  have hle := (bd.rep.rows r.1 ht).le
  have hrc := bd.rep.rcap r.1 ht
  have hcap := hc
  rw [gC_eval eC eL hle (word st.data.dmem (tv (Fr m) r.1)).isLt (by rw [rW_eq]; omega)] at hcap
  simp only [decide_eq_true_eq] at hcap
  rw [rW_eq] at hcap
  have hLb : lenAt st.data.dmem (tv (Fr m) r.1) ≤ 29 * maxSteps := by
    rw [hLen]; exact Nat.le_trans hrl (Nat.mul_le_mul_left _ hst)
  have hms : maxSteps = 153391689 := rfl
  -- the registers at the call
  have hsel : selfOf st1.data = tv (Fr m) r.1 := (reg_of hm1 g3).trans ((eval_ptr rfl _).trans (by
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega]; exact f8_at hs _))
  have hlo : lenOf st1.data = lenAt st.data.dmem (tv (Fr m) r.1) := by
    unfold lenOf
    rw [reg, reg_of hm1 g4]
    show ((Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) _).load 0 (760 + 24 * r.1) 8).toNat = _
    rw [eL, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (word st.data.dmem _).isLt
  have had : addOf st1.data = 3 + rowW r.1 := by
    unfold addOf
    rw [reg, reg_of hm1 g5]
    show (BitVec.ofNat 64 (3 + rW r.1)).toNat = _
    rw [BitVec.toNat_ofNat, rW_eq]
    omega
  have hal : alignOf st1.data = 4 := by unfold alignOf; rw [reg, reg_of hm1 g6]; rfl
  have hel : elemOf st1.data = 4 := by unfold elemOf; rw [reg, reg_of hm1 g7]; rfl
  have hcp : capOf st1.data = capAt st.data.dmem (tv (Fr m) r.1) := by
    unfold capOf capAt; rw [hsel, hcw1]
  have hpt : ptrOf st1.data = ptrAt st.data.dmem (tv (Fr m) r.1) := by
    unfold ptrOf; rw [hsel]; exact hpw1
  have hnc : newCap st1.data = max 4 (max (2 * capAt st.data.dmem (tv (Fr m) r.1))
      (lenAt st.data.dmem (tv (Fr m) r.1) + (3 + rowW r.1))) := by
    unfold newCap; rw [hel, hcp, hlo, had]; rfl
  have hosz : osz st1.data = blkAt st1.data.dmem (tv (Fr m) r.1) 4 := by
    unfold osz blkAt; rw [hel, hcp]; unfold capAt; rw [hcw1]
  have hdf1 : st1.data.df = false := hm1.df.trans (bd.cf.df.trans hs.df)
  have hfm1 : Mapped st1.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept bF.cf.kept
  have eT : (tv (Fr m) r.1).toNat = (Fr m).toNat + (736 + 24 * r.1) := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hv1 : VecAt st1.data.dmem (tv (Fr m) r.1) 4 := bF.rep.rows r.1 ht
  have hcapOk : capOf st1.data * elemOf st1.data < 2 ^ 63 := by
    rw [hcp, hel]
    have := hv1.capOk
    unfold capAt at this ⊢
    rwa [hcw1] at this
  have hal16 : (rspOf st1.data).toNat % 16 = 8 := by
    rw [hrsp1, e3]
    have := bd.al
    omega_only [this, hsp, hcs]
  have hwm : Mapped st1.data.dmem (GrowAmortized.W st1.data) (stack + 208) :=
    (part_ok hs.wMap hs.wNw bF.cf.kept (by show (Wn m).toNat ≤ _; rw [hWw]; omega_only [e2, e3, hsp, hcs])
      (by show _ ≤ (Wn m).toNat + _; rw [hWw]; omega_only [e2, e3, hsp, hcs])).1
  have hwg : Apart (GrowAmortized.W st1.data) (stack + 208) base size := by
    unfold Apart; rw [hWw]; omega_only [hWg, e2, e3, hsp, hcs]
  have hsg : Apart (selfOf st1.data) 16 base size := by
    rw [hsel]; unfold Apart; rw [eT]; omega_only [hWg, e1, e2, hsp, hcs, hF, ht]
  have hsw : Apart (selfOf st1.data) 16 (GrowAmortized.W st1.data) (stack + 208) := by
    rw [hsel]; unfold Apart; rw [eT, hWw]; omega_only [e1, e3, hsp, hcs]
  have hPre : PreNN st1.data := by
    refine ⟨⟨by rw [hal]; decide, by rw [hel]; decide, hcapOk, by rw [hrsp1]; omega, hal16, hwm,
      by unfold NoWrap; rw [hWw]; omega, hwg, by rw [hsel]; exact hfm1.shift (by omega),
      by rw [hsel]; unfold NoWrap; rw [eT]; omega, hsg, hsw, fun h0 => ?_, hdf1⟩, by rw [hlo, had]; omega, ?_⟩
    · rw [hcp] at h0
      rw [hpt, hel, hsel, hcp]
      have h0' : capAt st1.data.dmem (tv (Fr m) r.1) ≠ 0 := by unfold capAt at h0 ⊢; rwa [hcw1]
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv1.own h0'
      have ec : capAt st1.data.dmem (tv (Fr m) r.1) = capAt st.data.dmem (tv (Fr m) r.1) := by
        unfold capAt; rw [hcw1]
      rw [hpw1] at o1
      rw [hpw1, ec] at o2 o3 o4 o5 o6
      have hb : (tgt st1.data.dmem (Fr m) r.1).2 = capAt st.data.dmem (tv (Fr m) r.1) * 4 := by
        show blkAt _ _ _ = _
        have h0s : capAt st.data.dmem (tv (Fr m) r.1) ≠ 0 := by rwa [ec] at h0'
        unfold blkAt; simp only [ec, h0s, ↓reduceIte]
      have hb1 : (tgt st1.data.dmem (Fr m) r.1).1 = ptrAt st.data.dmem (tv (Fr m) r.1) := hpw1
      have hwin : Apart (tgt st1.data.dmem (Fr m) r.1).1 (tgt st1.data.dmem (Fr m) r.1).2 (Wn m) nWn :=
        bF.rep.win _ (tgtB' ht) (by show (tgt st1.data.dmem (Fr m) r.1).2 ≠ 0; rw [hb]; omega)
      rw [hb, hb1] at hwin
      unfold Apart nWn at hwin
      refine ⟨o1, o2, o3, o4, o5, ?_, o6.mono (Nat.le_refl _) (by decide)⟩
      unfold Apart
      rw [hWw]
      omega_only [hwin, e2, e3, hsp, hcs]
    · rw [hnc, hel, hal]
      omega
  refine call_leaf hpc1 hgrow hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨⟨hok, -, hso⟩, hrax⟩ := hq
  obtain ⟨-, hcw, hmv, hsame⟩ := hok hrax
  have hNC : newCap st1.data < 2 ^ 64 := by rw [hnc]; omega
  have hcap2 : capAt st2.data.dmem (tv (Fr m) r.1) = newCap st1.data := by
    unfold capAt; rw [← hsel, hcw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hNC
  rw [hpt, hosz, hel, hal, ← hcap2, hsel, ← hpw1] at hmv
  rw [hpt, hosz, hel, ← hcap2, hsel, ← hpw1] at hsame
  rw [hpt, hosz] at hso
  have hmv' : Moved st1.data.dmem st2.data.dmem (tgt st1.data.dmem (Fr m) r.1).1 (tgt st1.data.dmem (Fr m) r.1).2
      (ptrAt st2.data.dmem (tv (Fr m) r.1)) (capAt st2.data.dmem (tv (Fr m) r.1) * 4) 4 := hmv
  have hMv : MvEff m st1.data.dmem st2.data.dmem r.1 := by
    refine ⟨hmv', hsame.mono fun q h => ?_, fun q h1 h2 => hso.2.1 q (by rw [← hpw1]; exact h1) h2, ?_, ?_, ?_, ?_⟩
    · rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl (by first | exact h | (rw [← hpw1] at h; exact h) | (rw [hpw1] at h; exact h)))
      · by_cases ho : InRange (tgt st1.data.dmem (Fr m) r.1).1 (tgt st1.data.dmem (Fr m) r.1).2 q
        · exact .inr (.inl ho)
        · obtain ⟨hk, hq⟩ := inRange_eq h
          have hk' : (q - ptrAt st2.data.dmem (tv (Fr m) r.1)).toNat < capAt st2.data.dmem (tv (Fr m) r.1) * 4 := hk
          have hq' : ptrAt st2.data.dmem (tv (Fr m) r.1) +
              BitVec.ofNat 64 (q - ptrAt st2.data.dmem (tv (Fr m) r.1)).toNat = q := hq
          refine .inr (.inr (.inr (.inl ?_)))
          rw [← hq']
          exact hmv'.2.2.2.2.2.2.1 _ hk' (by rw [hq']; exact ho)
      · exact .inr (.inr (.inr (.inr h)))
      · refine .inr (.inr (.inl (.inr ?_)))
        have hWn' : NoWrap (GrowAmortized.W st1.data) (stack + 200) := by unfold NoWrap; rw [hWw]; omega
        rw [X86.Sym.inRange_iff hWn', hWw] at h
        rw [X86.Sym.inRange_iff (by omega_only [hWn, hcs])]
        omega_only [h, e2, e3, hsp, hcs]
    · rw [hcap2, hnc, hlw1]; omega
    · rw [hcap2, hnc]; omega
    · rw [hcap2, hnc]; omega
    · rw [hcap2, hnc, hlw1]; omega
  have hrsp2 : rspOf st2.data = rspOf st.data := by
    rw [hsp2, hrsp1, f8_add hs, bd.rsp]
  obtain ⟨b2, d2⟩ := keep_mv bF ht hMv dF hso.2.2 hrsp2
  have hG := fun (o n : Nat) (h1 : o + n ≤ 1744) (h2 : o + n ≤ 736 + 24 * r.1 ∨ 736 + 24 * r.1 + 16 ≤ o) =>
    fr_grow bF ht hrsp1 (fun q h1 h2 => hmv'.not_new h1 h2) hsame h1 h2
  have hcs2 := hso.1
  refine ⟨hpc2, b2, hrax, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ⟨?_, ?_⟩, d2, hR.ok, hR.nxt, hR.fpc, hw, hlt⟩
  · rw [hcs2 .rbp rfl]; exact (reg_of hm1 g16).trans hR.rbp
  · rw [hcs2 .r12 rfl]; exact (reg_of hm1 g12).trans (by rw [rW_eq]; rfl)
  · rw [hcs2 .r14 rfl]
    refine (reg_of hm1 g14).trans ((eval_ptr rfl _).trans ?_)
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega]
    exact f8_at hs _
  · rw [hcs2 .r15 rfl]; exact (reg_of hm1 g15).trans (by rw [rW_eq]; rfl)
  · unfold u32
    rw [(hG 60 4 (by decide) (.inl (by omega_only []))).wdN (Nat.le_refl 4)]
    show (wordN st1.data.dmem (at' (Fr m) 60) 4).toNat = _
    rw [(fA 60 4 (by decide) (offL_limR (.inl (by decide)))).wdN (Nat.le_refl 4)]
    exact hR.w60
  · rw [← hrow1 i hi]
    unfold u32
    rw [(hG (512 + 4 * i) 4 (by omega_only [hi, hn]) (.inl (by omega_only [hi, hn]))).wdN (Nat.le_refl 4)]
    rfl
  · rw [hcap2, hnc, ← hLen]; omega
  · rw [(hG 424 8 (by decide) (.inl (by omega_only []))).wd (Nat.le_refl 8)]
    show word st1.data.dmem (at' (Fr m) 424) = _
    rw [(fA 424 8 (by decide) (offL_limR (.inl (by decide)))).wd (Nat.le_refl 8)]
    exact hR.sv.1
  · rw [(hG 504 8 (by decide) (.inl (by omega_only []))).wd (Nat.le_refl 8)]
    show word st1.data.dmem (at' (Fr m) 504) = _
    rw [(fA 504 8 (by decide) (offL_limR (.inl (by decide)))).wd (Nat.le_refl 8)]
    exact hR.sv.2

end

end X86.Pilot.ExecScalarsRowGrow
