module

public import X86.Pilot.AHxCaDefs
public import X86.Pilot.AHxLc690

/-!
# `apply_hint`, arm 5: the destination check and the tail jump to `put`

`step457`: from 457 with a reference memory `e` (`LCa`), `w457`: the `Fault::OutOfMemory` tail (`ApplyHint.oom`
against the machine at 457, then `AHxLc.oomM`) when `fp + ptr` passes `MAX_CELLS`; else `w462` reads `g^c` from the
powers and jumps to `put` (`AHx.tailPut` against the machine at the jump, its effect composed with the window's from
`e`).
-/

namespace X86.Pilot.AHxCa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN memEff_trans)
open X86.Pilot.AHxLimb (N fr_win fr_map exit_regsW)
open X86.Pilot.AHxBd (withMem BoxM)
open X86.Pilot.AHxLc (trunc_n ult_t ult_f oomM)

@[expose] public section

variable [AllocModel] [XHostV]

theorem step457 {k : Nat} (hp : Placed code k) (hput : PutSpec)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hb : BP m)
    {e : DataMem} (hL : LCa m e) {st : MachineState} (hH : H457 k m e st) : Eventually (stepX) (CRet m e) st := by
  have hA := hL.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    fr_map (m := withMem m e) hA (fun q _ h => hH.kp q h)
  have hFn := mF.2
  unfold NoWrap at hFn
  have hwn : NoWrap (W N m) (stack + N + 8) := hb.mem.stk.wNw
  have gN : NoWrap (gOf m) 24 := hb.gp.sNw.mono (by decide)
  have gW : Apart (gOf m) 88 (W N m) (stack + N + 8) := hb.aw.hs
  have gF : Apart (R 208 m) 216 (gOf m) 24 :=
    apart_symm ((LogBelow.apart_in gW (b := R 208 m) (k := 216) (by rw [g1, g2]; omega_only [g3, hNc])
      (by rw [g1, g2]; omega_only [g3, hNc])).mono (by decide) (Nat.le_refl _))
  have gK : ∀ i < 24, st.data.dmem.get? (gOf m + BitVec.ofNat 64 i) = e.get? (gOf m + BitVec.ofNat 64 i) :=
    fun i hi => hH.so _ fun h => not_inRange_of_apart gW hb.gp.sNw hwn (by omega) h
  have gM : Mapped st.data.dmem (gOf m) 24 := hL.gM.of_kept hH.kp
  let E := Env.ofMachine st.data [(R 208 m, 216), (gOf m, 24)] (fun _ => 0) (Host.addrOf (k + 462)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, ⟨gM, gN⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact gF)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E S457 st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.rcx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split w457_ok with sp0 ww0 rg0 ax1 sp1 r121 bp1 r151 ww1 rg1
  have hpt32 : (ptW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 4) (n' := 4) (by decide))
  have hfp32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hd64 : cd m < 2 ^ 64 := by unfold cd; omega
  have hX : (Sym.bin .add .W64 (.reg .rbx) (.reg .r12)).eval E = BitVec.ofNat 64 (cd m) := by
    show BinOp.apply .add .W64 (reg st.data .rbx) (reg st.data .r12) = _
    rw [hH.rbx, hH.r12]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold cd
    omega
  have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have h := hH.ws (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rwa [r_add 208 m] at h
  walk_open hp w457 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- past `MAX_CELLS`
    have hge : 2 ^ 28 ≤ cd m := by
      have h : (!CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.reg .rbx) (.reg .r12)).eval E)
        (BitVec.ofNat 64 268435456)) = true := hc1.1
      rw [hX] at h
      exact ult_f (by simpa using h) hd64
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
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
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8)
    refine (ApplyHint.oom hp hfault hS0 hpc1 hsp1 hcf1).mono fun st' ⟨hpc', hsp', ho⟩ => ⟨by
      rw [hpc']
      show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hret], hsp', ⟨fun _ => ?_, fun h => absurd h (by omega)⟩, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
    exact oomM hA ((hH.so.trans hf1).mono fun q h => h.elim id False.elim) (hH.kp.trans hk1) ho
  -- the power and the tail jump
  have hlt : cd m < 2 ^ 28 := by
    have h : (!CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.reg .rbx) (.reg .r12)).eval E)
      (BitVec.ofNat 64 268435456)) = false := hc1.1
    rw [hX] at h
    exact ult_t (by simpa using h) hd64
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfx1 : SameOutside e st1.data.dmem (WinN N m) := (hH.so.trans hf1).mono fun q h => h.elim id False.elim
  have hkx1 : Kept e st1.data.dmem := hH.kp.trans hk1
  have hcc32 : cc m < 2 ^ 32 := by have := hH.clt; omega
  have lpM := hL.pM
  have lpN := hL.pN
  have lpW := hL.pW
  have lpv := hL.pv
  generalize hsl : ptrW e (gOf m) + BitVec.ofNat 64 (8 * cc m) = sl at lpM lpN lpW lpv
  have pM : Mapped st1.data.dmem sl 8 := by exact lpM.of_kept hkx1
  have pN : NoWrap sl 8 := lpN
  have pK : ∀ i < 8, st1.data.dmem.get? (sl + BitVec.ofNat 64 i) = e.get? (sl + BitVec.ofNat 64 i) :=
    fun i hi => hfx1 _ (lpW i hi)
  have mF1 : Mapped st1.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    fr_map (m := withMem m e) hA (fun q _ h => hkx1 q h)
  have pF : Apart (R 208 m) 216 sl 8 := by
    refine apart_symm (PushKit.apart_of_out pN (by decide) (by decide) fun i hi h => ?_)
    obtain ⟨j1, j2⟩ := inRange_eq h
    have hw := fr_win hb.mem hi
    rw [← j2] at hw
    exact lpW _ j1 hw
  let E2 := Env.ofMachine st1.data [(R 208 m, 216), (sl, 8)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨mF1, ⟨pM, pN⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact pF)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hax1 : reg st1.data .rax = ptrW e (gOf m) :=
    (hm1.regs .rax _ ax1).trans ((load_eq (r := 1) rfl gM (by decide)).trans (word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact gK _ (by omega)))
  have h151 : reg st1.data .r15 = BitVec.ofNat 64 (cc m) := (hm1.regs .r15 _ r151).trans hH.r15
  have hpS : pS.eval E2 = sl := by
    show BinOp.apply .add .W64 (reg st1.data .rax) (BinOp.apply .mul .W64 (reg st1.data .r15) (BitVec.ofNat 64 8))
      = sl
    rw [hax1, h151, ← hsl]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hm2 : Match E2 S462 st1.data := by
    have h0 : Match E2 (init [216, 8] [(.rsp, .ptr 0 8)]) st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8)).trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (hpS.trans (by rw [Env.base_eq (b := sl) (n := 8) rfl]; exact (BitVec.add_zero _).symm))
  ok_split w462_ok with di2 si2 dx2 cx2 sp2 pop2 ww2 rg2
  walk_open hp w462 hwf2 hpc1 hm2 [] [] as st2 hm3 hc2 hpc2
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (fun _ => False) :=
    (hm3.sameOutside_within hwf2 ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hws1 : WordsAt st1.data.dmem (R 208 m) (ApplyHint.ws m) := fun p hp =>
    (hf1.word fun _ _ h => h).trans (hH.ws p hp)
  obtain ⟨hpops, hkeep⟩ := exit_regsW hws1
  have hsp2 : rspOf st2.data = rspOf m := (hm3.regs .rsp _ sp2).trans ((eval_ptr rfl 208).trans (r_add 208 m))
  have hdi2 : reg st2.data .rdi = MOf m := (hm3.regs .rdi _ di2).trans ((hm1.regs .rbp _ bp1).trans hH.rbp)
  have hr12 : reg st1.data .r12 = BitVec.ofNat 64 (cd m) := (hm1.regs .r12 _ r121).trans hX
  have hsi2 : reg st2.data .rsi = BitVec.ofNat 64 (cd m) := (hm3.regs .rsi _ si2).trans (by
    show UnOp.apply .trunc .W32 (reg st1.data .r12) = _
    rw [hr12, trunc_n (by omega)])
  have hdx2 : reg st2.data .rdx = pv m := (hm3.regs .rdx _ dx2).trans ((load_eq (r := 1) rfl pM (by decide)).trans (by
    rw [show sl + BitVec.ofNat 64 0 = sl from BitVec.add_zero _]
    exact (word_congr fun i hi => pK i hi).trans lpv))
  have hcx2 : reg st2.data .rcx = 0#64 := (hm3.regs .rcx _ cx2).trans rfl
  have hfx2 : SameOutside e st2.data.dmem (WinN N m) := (hfx1.trans hf2).mono fun q h => h.elim id False.elim
  have hkx2 : Kept e st2.data.dmem := hkx1.trans (hm3.kept hwf2)
  have he3 : MemEff e st2.data.dmem (MOf m) (WinN N m) (memOf e (MOf m)) := hA.walk hA.refl hfx2 (fun _ h => h) hkx2
  have hM0 : MemAt (cStk - 8) (withMem m st2.data.dmem) (MOf m) :=
    hA.sub (d1 := withMem m st2.data.dmem) he3 rfl (BitVec.sub_zero _).symm (k := 0) (by unfold N cStk; omega)
      (by decide)
  have hmo : memOf st2.data.dmem (MOf m) = memOf m.dmem (MOf m) := he3.dec.trans hL.mo
  have hn : (reg st2.data .rsi).toNat = cd m := by rw [hsi2, BitVec.toNat_ofNat]; omega
  have hv : (reg st2.data .rdx, reg st2.data .rcx) = xv m := by rw [hdx2, hcx2]; rfl
  have hret2 : word st2.data.dmem (rspOf m) = word m.dmem (rspOf m) :=
    (hf2.word fun _ _ h => h).trans ((hf1.word fun _ _ h => h).trans hret)
  have hfit : putE (memOf st2.data.dmem (MOf m)) (reg st2.data .rsi).toNat (reg st2.data .rdx, reg st2.data .rcx)
      ≠ none := by
    rw [hn, hv, hmo]; exact hL.fit hlt
  refine (AHx.tailPut hput hM0 hpc2 hsp2 hdi2 (by rw [hn]; omega)
    (exit_saved hm3 rfl mF1.1 pop2 hpops hkeep) (hm3.df.trans (hm1.df.trans hH.df))
    rfl (fun _ _ => rfl) (Kept.refl _) hfit).mono fun s ⟨h1, h2, h3, h4⟩ =>
      ⟨?_, h2, ⟨fun h => absurd hlt (by omega), fun _ mw hpm => ?_⟩, h4⟩
  · rw [h1]
    show Int64.ofBitVec (word st2.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hret2]
  · have hpm' : (memOf st2.data.dmem (MOf m)).put (reg st2.data .rsi).toNat (reg st2.data .rdx, reg st2.data .rcx)
        = .ok mw := by
      rw [hn, hv, hmo]; exact hpm
    obtain ⟨hax, he4⟩ := h3 mw hpm'
    exact ⟨hax, memEff_trans (Y := Win m) he3 he4 fun q h => AHxLimb.win_n hb.mem h⟩

end

end X86.Pilot.AHxCa
