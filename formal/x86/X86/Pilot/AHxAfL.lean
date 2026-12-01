module

public import X86.Pilot.AHxAfK
public import X86.Pilot.AHxAaL

/-!
# `apply_hint`, arm 1: the span and `log_below`

`step395`: from `H395`, `w395`: `k_word_at`'s `Err` returned; a zero span the `Fault::NotAGPower` tail (`AHxAa.nag`
from 665, against `k_word_at`'s return); else `log_below(g, span, MAX_CELLS)` (its precondition from `BP.lb`) and
`H423` after it returns (`AHxAa.lbKeep`).
-/

namespace X86.Pilot.AHxAf

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxAr (ptW szW)
open X86.Pilot.AHxAa (lbL lbKeep al1n_eval Nag nag)

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem z_eval [Labels] {E : Env} {x : BitVec 64} (h : spS.eval E = x) :
    (SBool.cmp .eq .W64 spS (.lit 0)).eval E = decide (x = 0) := by
  show CmpOp.apply .eq .W64 (spS.eval E) (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, low_W64]
  rfl

theorem step395 {k : Nat} (hp : Placed code k) (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (hH : H395 k m st) :
    Eventually (stepX) (fun s => (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) ∨ H423 k m s) st := by
  obtain ⟨d, hKC, hq⟩ := hH.call
  have hs := hpre.stk
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hM
  have hc : N = 4296 := rfl
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept hH.cf.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 423)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S395 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w395_ok with a0 sp0 pop0 ww0 rg0 sp1 r151 ww1 rg1 dx2 si2 di2 sp2 r152 kp2 ra2 ww2 rg2
  have hal : ∀ v, v < 2 → reg st.data .rax = BitVec.ofNat 64 v →
      (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval E = decide (v ≠ 0) :=
    fun v hv h => al1n_eval hv h
  have hsp : spS.eval E = spanB (reg st.data .rdx) (siLo m) := by
    rw [sp_eval]
    congr 1
    exact (load_eq (r := 0) rfl hBm (by decide)).trans hH.w56
  have hz := z_eval hsp
  have hdf0 : m.df = false := hs.df
  obtain ⟨hpops, hkeep⟩ := exit_regs hH.cf
  have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have h := hH.cf.words (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rwa [r_add 208 m] at h
  walk_open hp w395 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `k_word_at`'s box
    have t1 : reg st.data .rax = 1 := hH.tg.elim (fun t0 => by
      have := (hal 0 (by decide) t0).symm.trans hc1.1
      exact absurd this (by decide)) id
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hBm (o := 208) (by decide)
      (hH.cf.word_at (by simp [ApplyHint.ws])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨⟨d, st.data, hKC, hq, fun _ => ⟨hm1.regs .rax _ a0, hf1.mono fun _ h => h.elim, hm1.kept hwf⟩,
        fun t0 => absurd (t0.symm.trans t1) (by decide), fun t0 => absurd (t0.symm.trans t1) (by decide)⟩,
        exit_saved hm1 rfl hBm pop0 hpops hkeep, hm1.df.trans hH.cf.df⟩⟩)
  · -- a zero span
    have t0 : reg st.data .rax = 0 := hH.tg.elim id fun t1 => by
      have := (hal 1 (by decide) t1).symm.trans hc1.2.1
      exact absurd this (by decide)
    have hz0 : spanB (reg st.data .rdx) (siLo m) = 0 := by
      have := hz.symm.trans hc1.1
      simpa using this
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hS0 : Stk 224 (withMem m st.data.dmem) := ⟨hs.sp, hs.wMap.of_kept hH.cf.kept, hs.wNw, hs.wG, hs.df⟩
    have hcf1 : CallFrame (withMem m st.data.dmem) (R 208 m) (ApplyHint.ws (withMem m st.data.dmem)) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df.trans (hH.cf.df), hk1⟩
      rw [hf1.word fun _ _ h => h]
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hH.cf.words (160, reg m .rbx) (by simp [ApplyHint.ws])
      · exact hH.cf.words (168, reg m .r12) (by simp [ApplyHint.ws])
      · exact hH.cf.words (176, reg m .r13) (by simp [ApplyHint.ws])
      · exact hH.cf.words (184, reg m .r14) (by simp [ApplyHint.ws])
      · exact hH.cf.words (192, reg m .r15) (by simp [ApplyHint.ws])
      · exact hH.cf.words (200, reg m .rbp) (by simp [ApplyHint.ws])
      · show word st.data.dmem (R 208 m + BitVec.ofNat 64 208) = word st.data.dmem (rspOf m)
        rw [r_add 208 m]
    have h151 : reg st1.data .r15 = spanB (reg st.data .rdx) (siLo m) := (hm1.regs .r15 _ r151).trans hsp
    refine (nag hp hfault hS0 (.inr hpc1) ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8)) hcf1
      (hf1.mono fun _ h => h.elim) hk1).mono fun s ⟨h1, h2, h3⟩ => .inl ⟨?_, h2,
        ⟨d, st.data, hKC, hq, fun t1 => absurd (t0.symm.trans t1) (by decide), fun _ _ => by rwa [h151] at h3,
          fun _ hnz => absurd hz0 hnz⟩, h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2⟩
    rw [h1]
    show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hret]
  · -- `log_below`
    have t0 : reg st.data .rax = 0 := hH.tg.elim id fun t1 => by
      have := (hal 1 (by decide) t1).symm.trans hc1.2.1
      exact absurd this (by decide)
    have hnz : spanB (reg st.data .rdx) (siLo m) ≠ 0 := by
      have := hz.symm.trans hc1.1
      simpa using this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        rw [X86.Sym.inRange_iff (hBn.mono (by decide))]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; cases hb'; dsimp only at h1 h2; omega
    have hFw : ∀ q, InRange (R 208 m) 8 q → WinN N m q := fun q h => by
      obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact AHxLimb.fr_win hM (by omega)
    have hsp1 : rspOf st1.data = R 208 m := (hm1.regs .rsp _ sp2).trans (ptr0 rfl)
    have hso1 : SameOutside m.dmem st1.data.dmem (WinN N m) :=
      ((hH.ok t0).trans hf1).mono fun q h => h.elim id (hFw q)
    have hLB : LBCall m st.data st1.data := ⟨hsp1, (hm1.regs .rdi _ di2).trans hH.rbx,
      (hm1.regs .rsi _ si2).trans hsp, hm1.regs .rdx _ dx2, hf1.mono fun q h => hFw q h, hk1,
      hm1.df.trans (hH.cf.df.trans hs.df)⟩
    refine call_leaf hpc1 hlb (hb.lb d st.data st1.data hKC hq t0 hLB) fun st2 hpc2 hsp2 hq2 => ?_
    obtain ⟨hY, hmp⟩ := lbKeep (fun q h => hb.sep q (.inl h)) hLB.rdi hso1 hq2
    have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hq2.2.2.2.1
    have lWL : (LogBelow.WL st1.data).toNat = (rspOf m).toNat - 208 - (stack + 424) := by
      unfold LogBelow.WL; rw [hsp1, toNat_below (by rw [g2]; omega_only [g3, hc]), g2]
    have hkm1 : Kept m.dmem st1.data.dmem := hH.cf.kept.trans hk1
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    have hsg := hs.wG
    unfold Apart at hsg
    obtain ⟨hR, hW, h0, w0⟩ := nats hs
    have frK : ∀ t, 8 ≤ t → t < 216 → st2.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
        st.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 => by
      have et := frame_nat hBn h2
      have hw := AHxLimb.fr_win hM h2
      refine (hY _ fun h => ?_).trans (hf1 _ fun hx => ?_)
      · rcases h with h | h | h | h | h
        · exact hb.sep _ (.inl h) hw
        · exact hb.sep _ (.inr h) hw
        · rw [X86.Sym.inRange_iff b0, et] at h
          omega
        · rw [X86.Sym.inRange_iff (by rw [lWL]; omega_only [g3, g4, g2, g1, hc]), lWL, et] at h
          omega_only [h, g2, g3, hc]
        · have := hkm1 _ (hBm0 t h2)
          rw [h] at this
          exact absurd this (by decide)
      · rw [X86.Sym.inRange_iff (hBn.mono (by decide)), et] at hx
        omega
    have hwmp : Mapped st2.data.dmem (W 224 m) (stack + 232) := fun i hi => by
      have hw : WinN N m (W 224 m + BitVec.ofNat 64 i) := by
        unfold WinN
        rw [X86.Sym.inRange_iff g4, toNat_add_ofNat _ _ (by omega), hW, g1]
        omega_only [hi, g3, hc, h0]
      exact hmp _ (fun hx => hb.sep _ (.inr hx) hw) (hkm1 _ (hs.wMap i hi))
    refine .done _ (.inr ⟨hpc2, hsp2.trans (by rw [hsp1]), ?_, ?_, ?_, ?_, ?_,
      fun p hp => ?_, ?_, ?_, hwmp, hq2.2.2.2.2.trans hLB.df,
      ⟨d, st.data, st1.data, hKC, hq, t0, hnz, hLB, hq2,
        (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ r152).trans hsp)⟩⟩)
    · rw [hcs2 .rbx rfl]; exact (reg_all hm1 kp2 (q := .rbx) (by simp)).trans hH.rbx
    · rw [hcs2 .rbp rfl]; exact (reg_all hm1 kp2 (q := .rbp) (by simp)).trans hH.rbp
    · rw [hcs2 .r12 rfl]; exact (reg_all hm1 kp2 (q := .r12) (by simp)).trans hH.r12
    · rw [hcs2 .r13 rfl]; exact (reg_all hm1 kp2 (q := .r13) (by simp)).trans hH.r13
    · rw [hcs2 .r14 rfl]; exact (reg_all hm1 kp2 (q := .r14) (by simp)).trans hH.r14
    · have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← hH.cf.words p hp]
      exact word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frK _ (by omega) (by omega)
    · rw [← hH.w16]
      exact wordN_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frK _ (by omega) (by omega)
    · rw [← hH.w24]
      exact wordN_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frK _ (by omega) (by omega)

end

end X86.Pilot.AHxAf
