module

public import X86.Pilot.AHxLcTail

/-!
# `apply_hint`, arm 8: the destination check, `g_pow` and the tail jump to `put`

`step690`: see `AHxLcTail`'s module doc.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN memEff_trans)
open X86.Pilot.AHxLimb (N fr_win fr_map exit_regsW)
open X86.Pilot.AHxBd (withMem BoxM)
open X86.Pilot.ExecScalarsDerefA (gpL gpT gpowM_eq)
open X86.Pilot.AHxWe (tlo_len thi_len)

@[expose] public section

theorem ult_t {X : Nat} (h : CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435456) = true)
    (hX : X < 2 ^ 64) : X < 2 ^ 28 := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow] at h
  omega

theorem ult_f {X : Nat} (h : CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435456) = false)
    (hX : X < 2 ^ 64) : 2 ^ 28 ≤ X := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow] at h
  omega

variable [AllocModel] [XHostV]

theorem step690 {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData}
    (hb : BP m) {e : DataMem} {K : Nat} (hL : LC m e K) {st : MachineState} (hH : H690 k m e K st) :
    Eventually (stepX) (ORet m e K) st := by
  have hA := hL.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have hal := hb.mem.al
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    fr_map (m := withMem m e) hA (fun q _ h => hH.kp q h)
  have hFn := mF.2
  unfold NoWrap at hFn
  have hwn : NoWrap (W N m) (stack + N + 8) := hb.mem.stk.wNw
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 715)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w690_ok with di0 sp0 r120 bp0 bx0 r130 r140 r150 ra0 ww0 rg0 sp1 ww1 rg1
  have hds32 : (dsW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 4) (n' := 4) (by decide))
  have hfp32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hd64 : dsE m < 2 ^ 64 := by unfold dsE; omega
  have hX : (Sym.bin .add .W64 (.un .trunc .W32 (.reg .r14)) (.reg .r12)).eval E = BitVec.ofNat 64 (dsE m) := by
    show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (reg st.data .r14)) (reg st.data .r12) = _
    rw [hH.r14, hH.r12, trunc_n hfp32]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold dsE
    omega
  have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have h := hH.ws (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rwa [r_add 208 m] at h
  walk_open hp w690 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `g_pow(log)`
    have hlt : dsE m < 2 ^ 28 := by
      have h : CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.un .trunc .W32 (.reg .r14)) (.reg .r12)).eval E)
        (BitVec.ofNat 64 268435456) = true := hc1.1
      rw [hX] at h
      exact ult_t h hd64
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        cases hb'
        dsimp only at h1 h2
        rw [X86.Sym.inRange_iff (by omega)]
        omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsp1 : rspOf st1.data = R 208 m := (hm1.regs .rsp _ sp0).trans (ptr0 rfl)
    have hfx1 : SameOutside e st1.data.dmem (WinN N m) := (hH.so.trans hf1).mono fun q h => h.elim id fun h => by
      obtain ⟨hk', he'⟩ := inRange_eq h
      rw [← he']
      exact fr_win hb.mem (by omega)
    have hkx1 : Kept e st1.data.dmem := hH.kp.trans hk1
    -- `g_pow`'s precondition: its tables those of `e`
    have keepT : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt e a bs → NoWrap a bs.length →
        Apart a bs.length (W N m) (stack + N + 8) → BytesAt st1.data.dmem a bs := fun hB hnw hW i hi =>
      (hfx1 _ fun h => not_inRange_of_apart hW hnw hwn hi h).trans (hB i hi)
    have tL : BytesAt st1.data.dmem GPow.loT X86.Tables.gLow.data.toList :=
      keepT hL.tab.pLo (by rw [tlo_len]; exact hb.tab.lNw) (by rw [tlo_len]; exact hb.tab.lW)
    have tH : BytesAt st1.data.dmem GPow.hiT X86.Tables.gHigh.data.toList :=
      keepT hL.tab.pHi (by rw [thi_len]; exact hb.tab.hNw) (by rw [thi_len]; exact hb.tab.hW)
    have tM : BytesAt st1.data.dmem GPow.mT GPow.mBytes := keepT hL.tab.pM hb.tab.mNw hb.tab.mW
    have eF : (GPow.F st1.data).toNat = (rspOf m).toNat - 312 := by
      unfold GPow.F; rw [hsp1, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]; omega
    have hwm : Mapped st1.data.dmem (W N m) (stack + N + 8) := hA.winMap (fun q _ h => hkx1 q h)
    have hP : GPow.Pre st1.data := by
      refine ⟨by rw [hsp1, g2]; omega_only [g3, hNc], by rw [hsp1, g2]; omega_only [hal, g3, hNc],
        mapped_sub hwm hwn (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
        by unfold NoWrap; rw [eF]; omega_only [g3, g4, g1, hNc],
        by have h := F64Inv.mapped_of_bytes tL; rwa [tlo_len] at h, hb.tab.lNw,
        by have h := F64Inv.mapped_of_bytes tH; rwa [thi_len] at h, hb.tab.hNw, tM, hb.tab.mNw,
        LogBelow.apart_in hb.tab.lW (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
        LogBelow.apart_in hb.tab.hW (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
        LogBelow.apart_in hb.tab.mW (by rw [eF, g1]; omega_only [g3, hNc]) (by rw [eF, g1]; omega_only [g3, hNc]),
        hb.tab.lh⟩
    refine call_leaf hpc1 hgp hP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hax2, hf2, hcs2, hk2, hdf2⟩ := hq
    have hFw : ∀ q, InRange (GPow.F st1.data) 104 q → WinN N m q := fun q h => by
      unfold WinN
      rw [X86.Sym.inRange_iff (by rw [eF]; omega_only [g3, g4, g1, hNc]), eF] at h
      rw [X86.Sym.inRange_iff g4, g1]
      omega_only [h, g3, hNc]
    have hfx2 : SameOutside e st2.data.dmem (WinN N m) := (hfx1.trans hf2).mono fun q h => h.elim id (hFw q)
    have hkx2 : Kept e st2.data.dmem := hkx1.trans hk2
    have hkb : ∀ t, 8 ≤ t → t < 216 → st2.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
        st.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 => by
      have et : (R 208 m + BitVec.ofNat 64 t).toNat = (R 208 m).toNat + t :=
        X86.Sym.toNat_add_ofNat _ _ (by omega_only [hFn, h2])
      refine (hf2 _ fun h => ?_).trans (hf1 _ fun h => ?_)
      · rw [X86.Sym.inRange_iff (by rw [eF]; omega_only [g3, g4, g1, hNc]), eF, et, g2] at h
        omega_only [h, g3, hNc]
      · rw [X86.Sym.inRange_iff (by omega_only [hFn]), et] at h
        omega_only [h, h1]
    have hws2 : WordsAt st2.data.dmem (R 208 m) (ApplyHint.ws m) := fun p hp => by
      have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      refine (word_congr fun i hi => ?_).trans (hH.ws p hp)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkb _ (by omega) (by omega)
    have hgv : reg st2.data .rax = gpT ((lgM m K).toNat % 2 ^ 32) := by
      rw [show reg st2.data .rax = _ from hax2, gpowM_eq tL tH]
      unfold GPow.eOf
      rw [show st1.data.regs.get64 .rdi = _ from (hm1.regs .rdi _ di0)]
      show gpT ((UnOp.apply .trunc .W32 (reg st.data .r13)).toNat % 2 ^ 32) = _
      rw [hH.r13]
      congr 1
      simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, Width.bits]
      omega
    -- `w715` and the tail jump
    have mF2 : Mapped st2.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
      fr_map (m := withMem m e) hA (fun q _ h => hkx2 q h)
    let E2 := Env.ofMachine st2.data [(R 208 m, 216)] (fun _ => 0) 0
    have hwf2 : E2.WF := Env.wf_of ⟨mF2, trivial⟩ (List.pairwise_singleton _ _)
    have hm2 : Match E2 SL st2.data := match_ofMachine ⟨rfl, trivial⟩
      ⟨(hsp2.trans (by rw [hsp1])).trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    ok_split w715_ok with di3 si3 dx3 cx3 sp3 pop3 ww3 rg3
    walk_open hp w715 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hfx3 : SameOutside e st3.data.dmem (WinN N m) := (hfx2.trans hf3).mono fun q h => h.elim id False.elim
    have hkx3 : Kept e st3.data.dmem := hkx2.trans (hm3.kept hwf2)
    obtain ⟨hpops, hkeep⟩ := exit_regsW hws2
    have hsp3 : rspOf st3.data = rspOf m := (hm3.regs .rsp _ sp3).trans ((eval_ptr rfl 208).trans (r_add 208 m))
    have hcsr : ∀ q, calleeSaved q = true → w690.S0.reg q = some (.reg q) →
        reg st2.data q = reg st.data q := fun q hq h => (hcs2 q hq).trans (hm1.regs q _ h)
    have hdi3 : reg st3.data .rdi = MOf m := (hm3.regs .rdi _ di3).trans ((hcsr .rbp rfl bp0).trans hH.rbp)
    have hr12 : reg st2.data .r12 = BitVec.ofNat 64 (dsE m) := (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ r120).trans hX)
    have hsi3 : reg st3.data .rsi = BitVec.ofNat 64 (dsE m) := (hm3.regs .rsi _ si3).trans (by
      show UnOp.apply .trunc .W32 (reg st2.data .r12) = _
      rw [hr12, trunc_n (by omega)])
    have hdx3 : reg st3.data .rdx = gpT ((lgM m K).toNat % 2 ^ 32) := (hm3.regs .rdx _ dx3).trans hgv
    have hcx3 : reg st3.data .rcx = 0#64 := (hm3.regs .rcx _ cx3).trans rfl
    have he3 : MemEff e st3.data.dmem (MOf m) (WinN N m) (memOf e (MOf m)) :=
      hA.walk hA.refl hfx3 (fun _ h => h) hkx3
    have hM0 : MemAt (cStk - 8) (withMem m st3.data.dmem) (MOf m) :=
      hA.sub (d1 := withMem m st3.data.dmem) he3 rfl (BitVec.sub_zero _).symm (k := 0)
        (by unfold N cStk; omega) (by decide)
    have hmo : memOf st3.data.dmem (MOf m) = memOf m.dmem (MOf m) := he3.dec.trans hL.mo
    have hn : (reg st3.data .rsi).toNat = dsE m := by rw [hsi3, BitVec.toNat_ofNat]; omega
    have hv : (reg st3.data .rdx, reg st3.data .rcx) = xvM m K := by rw [hdx3, hcx3]; rfl
    have hret3 : word st3.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      have h := hws2 (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
      rw [r_add 208 m] at h
      exact (hf3.word fun _ _ h => h).trans h
    have hfit : putE (memOf st3.data.dmem (MOf m)) (reg st3.data .rsi).toNat (reg st3.data .rdx, reg st3.data .rcx)
        ≠ none := by
      rw [hn, hv, hmo]; exact hL.fit hlt
    refine (AHx.tailPut hput hM0 hpc3 hsp3 hdi3 (by rw [hn]; omega)
      (exit_saved hm3 rfl mF2.1 pop3 hpops hkeep) (hm3.df.trans (hdf2.trans (hm1.df.trans hH.df)))
      rfl (fun _ _ => rfl) (Kept.refl _) hfit).mono fun s ⟨h1, h2, h3, h4⟩ =>
        ⟨?_, h2, ⟨fun h => absurd hlt (by omega), fun _ mw hpm => ?_⟩, h4⟩
    · rw [h1]
      show Int64.ofBitVec (word st3.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hret3]
    · have hpm' : (memOf st3.data.dmem (MOf m)).put (reg st3.data .rsi).toNat (reg st3.data .rdx, reg st3.data .rcx)
          = .ok mw := by
        rw [hn, hv, hmo]; exact hpm
      obtain ⟨hax, he4⟩ := h3 mw hpm'
      exact ⟨hax, memEff_trans (Y := Win m) he3 he4 fun q h => AHxLimb.win_n hb.mem h⟩
  · -- past `MAX_CELLS`
    have hge : 2 ^ 28 ≤ dsE m := by
      have h : CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.un .trunc .W32 (.reg .r14)) (.reg .r12)).eval E)
        (BitVec.ofNat 64 268435456) = false := hc1.1
      rw [hX] at h
      exact ult_f h hd64
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have he0 : MemEff e st.data.dmem (MOf m) (WinN N m) (memOf e (MOf m)) :=
      hA.walk hA.refl hH.so (fun _ h => h) hH.kp
    have hS0 : Stk 224 (withMem m st.data.dmem) :=
      (hA.sub (n' := 224) (d1 := withMem m st.data.dmem) he0 rfl (BitVec.sub_zero _).symm (k := 0)
        (by unfold N cStk; omega) (by decide)).stk
    have hcf1 : CallFrame (withMem m st.data.dmem) (R 208 m) (ApplyHint.ws (withMem m st.data.dmem)) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df.trans hH.df, hk1⟩
      rw [hf1.word fun _ _ h => h]
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hH.ws (160, reg m .rbx) (by simp [ApplyHint.ws])
      · exact hH.ws (168, reg m .r12) (by simp [ApplyHint.ws])
      · exact hH.ws (176, reg m .r13) (by simp [ApplyHint.ws])
      · exact hH.ws (184, reg m .r14) (by simp [ApplyHint.ws])
      · exact hH.ws (192, reg m .r15) (by simp [ApplyHint.ws])
      · exact hH.ws (200, reg m .rbp) (by simp [ApplyHint.ws])
      · show word st.data.dmem (R 208 m + BitVec.ofNat 64 208) = word st.data.dmem (rspOf m)
        rw [r_add 208 m]
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8)
    refine (ApplyHint.oom hp hfault hS0 hpc1 hsp1 hcf1).mono fun st' ⟨hpc', hsp', ho⟩ => ⟨by
      rw [hpc']
      show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hret], hsp', ⟨fun _ => ?_, fun h => absurd h (by omega)⟩, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
    exact oomM hA ((hH.so.trans hf1).mono fun q h => h.elim id False.elim) (hH.kp.trans hk1) ho

end

end X86.Pilot.AHxLc
