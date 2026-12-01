module

public import X86.Pilot.AHxWeLoopDefs
public import X86.Pilot.AHxLimb

/-!
# `apply_hint`, arm 12: a window's `g_pow` and `put`

`callGP`: at the call of `g_pow(window)` (window `i` in RDI, the cell `C + i` in RBP, `i + 1` in R15) with RSP at
`R 208 m`, `g_pow` (its tables' bytes those of the reference memory, `tab_at`), `w259`, `put(m, C + i, (g, 0))` at RSP
`R 208 m` (its model's success from the precondition's run), and `w264` (`put`'s error return refuted) reach the outer
loop's head at `i + 1`.
-/

namespace X86.Pilot.AHxWe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF putsF_le putsF_succ winN_call memEff_trans)
open X86.Pilot.AHxLimb (N fr_win notWin fr_map rax_ne add32_nat exit_regsW)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.ExecScalarsDerefA (gpL gpT gpowM_eq)

@[expose] public section

variable [AllocModel] [XHostV]

/-- A table of the reference memory `e`, outside the `Mem`'s header and blocks, the window and the registry, through
an effect from `e`. -/
theorem keep_tab {m : MachineData} (hb : BP m) {e d : DataMem} {mw : MemW} (hT : TabAt m e)
    (he : MemEff e d (MOf m) (WinN N m) mw) {a : BitVec 64} {bs : List UInt8} (hB : BytesAt e a bs)
    (hnw : NoWrap a bs.length) (hW : Apart a bs.length (W N m) (stack + N + 8))
    (hq : ∀ i < bs.length, TabQ (a + BitVec.ofNat 64 i)) : BytesAt d a bs := fun i hi => by
  refine (he.same _ fun h => ?_).trans (hB i hi)
  have hs := hb.tab.sep _ (hq i hi)
  rcases h with h | h | h | h | h
  · exact hs.1 h
  · exact hT.out _ (hq i hi) h
  · exact not_inRange_of_apart hW hnw hb.mem.stk.wNw hi h
  · rw [hB i hi] at h; simp at h
  · exact hs.2.2.1 h

/-- `g_pow`'s tables at a machine whose memory is an effect from `e`. -/
theorem tab_at {m : MachineData} (hb : BP m) {e d : DataMem} {mw : MemW} (hT : TabAt m e)
    (he : MemEff e d (MOf m) (WinN N m) mw) :
    BytesAt d GPow.loT X86.Tables.gLow.data.toList ∧ BytesAt d GPow.hiT X86.Tables.gHigh.data.toList ∧
      BytesAt d GPow.mT GPow.mBytes :=
  ⟨keep_tab hb hT he hT.pLo (by rw [tlo_len]; exact hb.tab.lNw) (by rw [tlo_len]; exact hb.tab.lW)
      fun i hi => .inl (AHxBh.inRn _ (by rw [tlo_len] at hi; exact hi)),
    keep_tab hb hT he hT.pHi (by rw [thi_len]; exact hb.tab.hNw) (by rw [thi_len]; exact hb.tab.hW)
      fun i hi => .inr (.inl (AHxBh.inRn _ (by rw [thi_len] at hi; exact hi))),
    keep_tab hb hT he hT.pM hb.tab.mNw hb.tab.mW fun i hi => .inr (.inr (AHxBh.inRn _ hi))⟩

/-- **A window's `g_pow` and `put`**: see the module doc. -/
theorem callGP {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {e : DataMem} {C i : Nat} (hL : LC m e C) {env : Env}
    {st : MachineState} (hpc : Stop.Ok env k st (.call gpL 259)) (hsp : rspOf st.data = R 208 m)
    (hdi : reg st.data .rdi = winM (vE m).1 (vE m).2 (sI m i) (wdOf m))
    (hbp : reg st.data .rbp = BitVec.ofNat 64 ((C + i) % 2 ^ 32)) (h15 : reg st.data .r15 = BitVec.ofNat 64 (i + 1))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (sI m i)) (h12 : reg st.data .r12 = wdW m)
    (h13 : reg st.data .r13 = (vE m).1) (h14 : reg st.data .r14 = (vE m).2) (hK : LK m e C i st.data)
    (hlt : i < cnOf m) : Eventually (stepX) (fun s => I232 k m e C s (i + 1)) st := by
  have hA := hL.mem
  obtain ⟨mw, hmw, he⟩ := hK.eff
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have hal := hb.mem.al
  have hwn := hb.mem.stk.wNw
  unfold NoWrap at hwn
  obtain ⟨tL, tH, tM⟩ := tab_at hb hL.tab he
  -- `g_pow`'s precondition
  have eF : (GPow.F st.data).toNat = (rspOf m).toNat - 312 := by
    unfold GPow.F; rw [hsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]; omega
  have hwm : Mapped st.data.dmem (W N m) (stack + N + 8) := hA.winMap he.kept
  have hP : GPow.Pre st.data := by
    refine ⟨by rw [hsp, g2]; omega_only [g3, hNc], by rw [hsp, g2]; omega_only [hal, g3, hNc],
      mapped_sub hwm hb.mem.stk.wNw (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
      by unfold NoWrap; rw [eF]; omega_only [g3, g4, g1, hNc],
      by have h := F64Inv.mapped_of_bytes tL; rwa [tlo_len] at h, hb.tab.lNw,
      by have h := F64Inv.mapped_of_bytes tH; rwa [thi_len] at h, hb.tab.hNw, tM, hb.tab.mNw,
      LogBelow.apart_in hb.tab.lW (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
      LogBelow.apart_in hb.tab.hW (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
      LogBelow.apart_in hb.tab.mW (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
      hb.tab.lh⟩
  refine call_leaf hpc hgp hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax2, hf2, hcs2, hk2, hdf2⟩ := hq
  have hFw : ∀ q, InRange (GPow.F st.data) 104 q → WinN N m q := fun q h => by
    unfold WinN
    rw [X86.Sym.inRange_iff (by rw [eF]; omega_only [g3, g4, g1, hNc]), eF] at h
    rw [X86.Sym.inRange_iff g4, g1]
    omega_only [h, g3, hNc]
  have he2 : MemEff e st2.data.dmem (MOf m) (WinN N m) mw := hA.walk he hf2 hFw hk2
  have hkF : ∀ t, t < 216 → st2.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      st.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t ht => hf2 _ fun h => by
    rw [X86.Sym.inRange_iff (by rw [eF]; omega_only [g3, g4, g1, hNc]), eF,
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, hNc]), g2] at h
    omega_only [h, g3, hNc]
  have hgv : reg st2.data .rax = gpT ((winM (vE m).1 (vE m).2 (sI m i) (wdOf m)).toNat % 2 ^ 32) := by
    rw [show reg st2.data .rax = _ from hax2, gpowM_eq tL tH]
    unfold GPow.eOf
    rw [show st.data.regs.get64 .rdi = _ from hdi]
  -- `w259`
  have mF2 : Mapped st2.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := fr_map (m := withMem m e) hA he2.kept
  let E2 := Env.ofMachine st2.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 264)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨mF2, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 SL st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨(hsp2.trans (by rw [hsp])).trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w259_ok with di3 si3 dx3 cx3 sp3 bx3 bp3 r123 r133 r143 r153 ra3 ww3 rg3
  walk_open hp w259 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hf8 : SameOutside st2.data.dmem st3.data.dmem (InRange (R 208 m) 8) :=
    (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by have := mF2.2; unfold NoWrap at this; omega)]
      omega
  have he3 : MemEff e st3.data.dmem (MOf m) (WinN N m) mw := hA.walk he2 hf8 (fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact fr_win hb.mem (by omega)) (hm3.kept hwf2)
  have hk8 : ∀ t, 8 ≤ t → t < 216 → st3.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      st2.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 => hf8 _ fun h => by
    rw [X86.Sym.inRange_iff (by omega_only [g1, g2, g3, g4, hNc]), toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4,
      h2, hNc])] at h
    omega
  have hsp3 : rspOf st3.data = R 208 m := (hm3.regs .rsp _ sp3).trans (ptr0 rfl)
  have hdi3 : reg st3.data .rdi = MOf m :=
    (hm3.regs .rdi _ di3).trans ((load_eq (r := 0) rfl mF2.1 (by decide)).trans (by
      rw [show word st2.data.dmem (R 208 m + BitVec.ofNat 64 24) = word st.data.dmem (R 208 m + BitVec.ofNat 64 24)
        from word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkF _ (by omega)]
      exact hK.w24))
  have hC := hL.c32
  have hi32 : i < 2 ^ 32 := by
    have h : (cnW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 20) (n' := 4) (by decide))
    unfold cnOf at hlt
    omega
  have hsi3 : reg st3.data .rsi = BitVec.ofNat 64 ((C + i) % 2 ^ 32) :=
    (hm3.regs .rsi _ si3).trans (by
      show UnOp.apply .trunc .W32 (st2.data.regs.get64 .rbp) = _
      rw [hcs2 .rbp rfl, show st.data.regs.get64 .rbp = _ from hbp]
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega)
  have hdx3 : reg st3.data .rdx = gpT ((winM (vE m).1 (vE m).2 (sI m i) (wdOf m)).toNat % 2 ^ 32) :=
    (hm3.regs .rdx _ dx3).trans hgv
  have hcx3 : reg st3.data .rcx = 0#64 := (hm3.regs .rcx _ cx3).trans rfl
  -- `put`
  obtain ⟨m', hput1, hputs⟩ := putsF_succ hmw (putsF_le hL.fit (by omega : i + 1 ≤ cnOf m))
  have hmod : (BitVec.ofNat 64 ((C + i) % 2 ^ 32)).toNat = (C + i) % 2 ^ 32 := by
    rw [BitVec.toNat_ofNat]; omega
  have hfj : (memOf st3.data.dmem (reg st3.data .rdi), (reg st3.data .rsi).toNat, (reg st3.data .rdx,
      reg st3.data .rcx)) = (mw, (fWm m C i).1, (fWm m C i).2) := by
    rw [hdi3, hsi3, hdx3, hcx3, he3.dec, hmod]
    rfl
  have ee := hfj
  simp only [Prod.mk.injEq] at ee
  obtain ⟨e1, e2, e3⟩ := ee
  have hkn : 208 + (cStk - 8) ≤ N := by unfold N cStk; omega
  have hsp' : rspOf st3.data = rspOf (withMem m e) - BitVec.ofNat 64 208 := hsp3
  have hdf3 : st3.data.df = (withMem m e).df :=
    (hm3.df.trans (hdf2.trans hK.df))
  have hPP : PutPre st3.data := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hdi3]
      exact (hA.sub he3 hdf3 hsp' hkn (by decide)).toCall
    · rw [hsi3, hmod]; omega
    · rw [e1, e2, e3, hput1]
      simp
  refine call_leaf (env := Env.ofMachine st3.data [] (fun _ => 0) 0) hpc3 hput hPP fun st4 hpc4 hsp4 hq4 => ?_
  have hok : (memOf st3.data.dmem (reg st3.data .rdi)).put (reg st3.data .rsi).toNat
      (reg st3.data .rdx, reg st3.data .rcx) = .ok m' := by
    rw [e1, e2, e3]
    exact putE_sound hput1
  obtain ⟨hax4, he34⟩ := hq4.1 m' hok
  rw [hdi3] at he34
  have he4 := memEff_trans (Y := Win st3.data) he3 he34 fun q h => hA.winSub hsp' (n' := cStk - 8) hkn
    (by rw [winN_call]; exact h)
  have hcs4 := hq4.2.1
  have hk4 : ∀ t, 8 ≤ t → t < 216 → st4.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      st3.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 =>
    hA.keep he3 he34 (fr_win hb.mem h2) (notWin hb.mem hsp3 h1 h2)
  -- `w264`
  have mF4 : Mapped st4.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := fr_map (m := withMem m e) hA he4.kept
  let E4 := Env.ofMachine st4.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 264)).toBitVec
  have hwf4 : E4.WF := Env.wf_of ⟨mF4, trivial⟩ (List.pairwise_singleton _ _)
  have hm4 : Match E4 SL st4.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨(hsp4.trans (by rw [hsp3])).trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w264_ok with sp5 pop5 ww5 rg5 bx6 sp6 bp6 r126 r136 r146 r156 ww6 rg6
  have hax : E4.regs .rax = 0 := hax4
  walk_open hp w264 hwf4 hpc4 hm4 [] [] as st5 hm5 hc5 hpc5
  · exact absurd ((rax_ne hax).symm.trans hc5.1) (by decide)
  have hf5 : SameOutside st4.data.dmem st5.data.dmem (fun _ => False) :=
    (hm5.sameOutside_within hwf4 ww6).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have he5 : MemEff e st5.data.dmem (MOf m) (WinN N m) m' := hA.walk he4 hf5 (fun _ h => h.elim) (hm5.kept hwf4)
  -- the frame's bytes from `st` to `st5`
  have hkall : ∀ t, 8 ≤ t → t < 216 → st5.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      st.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 =>
    ((hf5 _ id).trans (hk4 t h1 h2)).trans ((hk8 t h1 h2).trans (hkF t h2))
  have hwk : ∀ t, 8 ≤ t → t + 8 ≤ 216 → word st5.data.dmem (R 208 m + BitVec.ofNat 64 t) =
      word st.data.dmem (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 => word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkall _ (by omega) (by omega)
  have kr : ∀ q, calleeSaved q = true → w264.S1.reg q = some (.reg q) → w259.S0.reg q = some (.reg q) →
      st5.data.regs.get64 q = st.data.regs.get64 q := fun q hq h6 h3 =>
    (hm5.regs q _ h6).trans ((hcs4 q hq).trans ((hm3.regs q _ h3).trans (hcs2 q hq)))
  have hsI : (wdW m).toNat + sI m i < 2 ^ 64 := by
    have h1 : (wdW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
    have h2 : sI m i < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  refine .done _ ⟨hpc5, (hm5.regs .rsp _ sp6).trans (eval_ptr rfl 8), (kr .r15 rfl r156 r153).trans h15, ?_,
    (kr .r12 rfl r126 r123).trans h12, (kr .r13 rfl r136 r133).trans h13, (kr .r14 rfl r146 r143).trans h14,
    ⟨(hwk 16 (by decide) (by decide)).trans hK.w16, (hwk 24 (by decide) (by decide)).trans hK.w24,
      (wordN_congr fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkall _ (by omega) (by omega)).trans hK.w56,
      fun p hp => by
        have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
          simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        exact (hwk _ (by omega) (by omega)).trans (hK.ws p hp),
      hm5.df.trans (hq4.2.2.trans (hm3.df.trans (hdf2.trans hK.df))), hlt, ⟨m', hputs, he5⟩⟩⟩
  show st5.data.regs.get64 .rbx = _
  rw [hm5.regs .rbx _ bx6]
  show BinOp.apply .add .W32 (st4.data.regs.get64 .r12) (st4.data.regs.get64 .rbx) = _
  rw [hcs4 .r12 rfl, hcs4 .rbx rfl, show st3.data.regs.get64 .r12 = _ from (hm3.regs .r12 _ r123).trans
    ((hcs2 .r12 rfl).trans h12), show st3.data.regs.get64 .rbx = _ from (hm3.regs .rbx _ bx3).trans
    ((hcs2 .rbx rfl).trans hbx)]
  apply BitVec.eq_of_toNat_eq
  rw [add32_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold sI wdOf
  rw [Nat.mod_eq_of_lt (show (stOf m + i * (wdW m).toNat) % 2 ^ 32 < 2 ^ 64 by omega), Nat.add_mul, Nat.one_mul]
  omega

end

end X86.Pilot.AHxWe
