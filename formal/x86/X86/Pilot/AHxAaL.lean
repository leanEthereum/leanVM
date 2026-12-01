module

public import X86.Pilot.AHxAaK
public import X86.Pilot.AHxBhLog

/-!
# `apply_hint`, arm 4: through `log_below`

`lbKeep`: `log_below` called from `R 208` keeps every byte outside the `GPow`'s 96 bytes and blocks, the registry, its
window and what was not data memory, and data memory outside the blocks. `step159`: from `H159`, `k_word_at`'s `Err`
returned, or `log_below(g, x, MAX_CELLS)` (its precondition from `BP.lb`); `H166` after it returns.
-/

namespace X86.Pilot.AHxAa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxAr (ptW)

@[expose] public section

def lbL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow9log_below"

variable [AllocModel] [XHostV]

/-- What `log_below` may change, for the `GPow` at `g`. -/
def LBY (m d : MachineData) (q : BitVec 64) : Prop :=
  InRange (reg m .rcx) 96 q ∨ GPowN.FrN m.dmem (reg m .rcx) q ∨ InRange base size q ∨
    InRange (LogBelow.WL d) (stack + 424) q ∨ d.dmem.get? q = none

omit [XHostV] in
/-- **Through `log_below`**: see the module doc. -/
theorem lbKeep {m d d' : MachineData} (hg : ∀ q, InRange (reg m .rcx) 96 q → ¬WinN N m q)
    (hdi : reg d .rdi = reg m .rcx)
    (hso : SameOutside m.dmem d.dmem (WinN N m)) (hq : LogBelow.Post d d') :
    SameOutside d.dmem d'.dmem (LBY m d) ∧
      ∀ q, ¬GPowN.FrN m.dmem (reg m .rcx) q → (d.dmem.get? q).isSome → (d'.dmem.get? q).isSome := by
  obtain ⟨-, -, hmp, -, -⟩ := hq
  have gl := hmp.gl
  rw [show GPowX.selfOf d = reg m .rcx from hdi] at gl
  have frE : ∀ q, GPowN.FrN d.dmem (reg m .rcx) q ↔ GPowN.FrN m.dmem (reg m .rcx) q := fun q =>
    AHxBh.frN_same hso fun i hi => hg _ (AHxBh.inR96 _ hi)
  refine ⟨gl.so.mono fun q h => ?_, fun q hn hs => gl.mp q (fun h => hn ((frE q).1 h)) hs⟩
  rcases h with (h | h | h | h | h) | h
  · exact .inl (by unfold InRange at h ⊢; omega)
  · exact .inr (.inl ((frE q).1 h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · refine .inl ?_
    obtain ⟨e, hlt⟩ := Dlog.inRange_at h
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact AHxBh.inR96 _ (by omega)

omit [AllocModel] [XHostV] in
theorem al1_eval [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : E.regs .rax = BitVec.ofNat 64 v) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval E = decide (v = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.regs .rax) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

omit [AllocModel] [XHostV] in
theorem al1n_eval [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : E.regs .rax = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval E = decide (v ≠ 0) := by
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.regs .rax) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem step159 {k : Nat} (hp : Placed code k) (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (hH : H159 k m st) :
    Eventually (stepX) (fun s => (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) ∨ H166 k m s) st := by
  obtain ⟨d, hKC, hq⟩ := hH.call
  have hs := hpre.stk
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hM
  have hc : N = 4296 := rfl
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept hH.cf.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 166)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S159 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w159_ok with a0 sp0 pop0 ww0 rg0 dx1 si1 di1 sp1 r151 kp1 ra1 ww1 rg1
  have hal : ∀ v, v < 2 → reg st.data .rax = BitVec.ofNat 64 v →
      (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval E = decide (v ≠ 0) :=
    fun v hv h => al1n_eval hv h
  obtain ⟨hpops, hkeep⟩ := exit_regs hH.cf
  walk_open hp w159 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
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
        fun t0 => absurd (t0.symm.trans t1) (by decide)⟩,
        exit_saved hm1 rfl hBm pop0 hpops hkeep, hm1.df.trans hH.cf.df⟩⟩)
  · -- `log_below`
    have t0 : reg st.data .rax = 0 := hH.tg.elim id fun t1 => by
      have := (hal 1 (by decide) t1).symm.trans hc1.1
      exact absurd this (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        rw [X86.Sym.inRange_iff (hBn.mono (by decide))]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; cases hb'; dsimp only at h1 h2; omega
    have hFw : ∀ q, InRange (R 208 m) 8 q → WinN N m q := fun q h => by
      obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact AHxLimb.fr_win hM (by omega)
    have hsp1 : rspOf st1.data = R 208 m := (hm1.regs .rsp _ sp1).trans (ptr0 rfl)
    have hso1 : SameOutside m.dmem st1.data.dmem (WinN N m) := (hH.ok t0).trans hf1 |>.mono fun q h => h.elim id (hFw q)
    have hLB : LBCall m st.data st1.data := ⟨hsp1, (hm1.regs .rdi _ di1).trans hH.rbx,
      hm1.regs .rsi _ si1, hm1.regs .rdx _ dx1, hf1.mono fun q h => hFw q h, hk1,
      hm1.df.trans (hH.cf.df.trans hs.df)⟩
    refine call_leaf hpc1 hlb (hb.lb d st.data st1.data hKC hq t0 hLB) fun st2 hpc2 hsp2 hq2 => ?_
    obtain ⟨hY, hmp⟩ := lbKeep (fun q h => (hb.sep q (.inl h)).1) hLB.rdi hso1 hq2
    have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hq2.2.2.2.1
    have lWL : (LogBelow.WL st1.data).toNat = (rspOf m).toNat - 208 - (stack + 424) := by
      unfold LogBelow.WL; rw [hsp1, toNat_below (by rw [g2]; omega_only [g3, hc]), g2]
    have wlW : ∀ q, InRange (LogBelow.WL st1.data) (stack + 424) q → WinN N m q := fun q h => by
      unfold WinN
      rw [X86.Sym.inRange_iff g4, g1]
      rw [X86.Sym.inRange_iff (by rw [lWL]; omega_only [g3, g4, g2, g1, hc]), lWL] at h
      omega_only [h, g2, g3, hc]
    have hkm1 : Kept m.dmem st1.data.dmem := hH.cf.kept.trans hk1
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    have hsg := hs.wG
    unfold Apart at hsg
    obtain ⟨hR, hW, h0, w0⟩ := nats hs
    -- a window byte, data memory at `m`, is kept when outside the registry and `log_below`'s window
    have keepW : ∀ q, WinN N m q → (m.dmem.get? q).isSome → ¬InRange base size q →
        ¬InRange (LogBelow.WL st1.data) (stack + 424) q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hw hsm hnb hnw => hY q fun h => by
        rcases h with h | h | h | h | h
        · exact (hb.sep q (.inl h)).1 hw
        · exact (hb.sep q (.inr h)).1 hw
        · exact hnb h
        · exact hnw h
        · have := hkm1 q hsm
          rw [h] at this
          exact absurd this (by decide)
    -- a byte apart from the window is kept when outside the `GPow`'s and the registry
    have keepA : ∀ q, ¬WinN N m q → (m.dmem.get? q).isSome → ¬InRange base size q →
        ¬InRange (reg m .rcx) 96 q → ¬GPowN.FrN m.dmem (reg m .rcx) q →
        st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hw hsm hnb hg hf => hY q fun h => by
        rcases h with h | h | h | h | h
        · exact hg h
        · exact hf h
        · exact hnb h
        · exact hw (wlW q h)
        · have := hkm1 q hsm
          rw [h] at this
          exact absurd this (by decide)
    have frK : ∀ t, 8 ≤ t → t < 216 → st2.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
        st.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 => by
      have et := frame_nat hBn h2
      refine (keepW _ (AHxLimb.fr_win hM h2) (hBm0 t h2) (fun hx => ?_) (fun hx => ?_)).trans
        (hf1 _ fun hx => ?_)
      · rw [X86.Sym.inRange_iff b0, et] at hx
        omega
      · rw [X86.Sym.inRange_iff (by rw [lWL]; omega_only [g3, g4, g2, g1, hc]), lWL, et] at hx
        omega_only [hx, g2, g3, hc]
      · rw [X86.Sym.inRange_iff (hBn.mono (by decide)), et] at hx
        omega
    have hW0 : NoWrap (W N m) (stack + N + 8) := hM.stk.wNw
    have hintK : ∀ i < 40, st2.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
        m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := fun i hi => by
      have hnw : ¬WinN N m (reg m .rdi + BitVec.ofNat 64 i) := not_inRange_of_apart hb.hW hb.hNw hW0 hi
      refine (keepA _ hnw (hb.hMap i hi) (not_inRange_of_apart hb.hG hb.hNw b0 hi)
        (fun hx => (hb.sep _ (.inl hx)).2.1 (AHxBh.inRn _ hi))
        (fun hx => (hb.sep _ (.inr hx)).2.1 (AHxBh.inRn _ hi))).trans ?_
      exact (hf1 _ fun hx => hnw (hFw _ hx)).trans (hH.ok t0 _ hnw)
    have arrK : ∀ i < 4 * (lenW m).toNat, st2.data.dmem.get? (spW m + BitVec.ofNat 64 i) =
        m.dmem.get? (spW m + BitVec.ofNat 64 i) := fun i hi => by
      have hnw : ¬WinN N m (spW m + BitVec.ofNat 64 i) := not_inRange_of_apart hb.aW hb.aNw hW0 hi
      refine (keepA _ hnw (hb.aMap i hi) (not_inRange_of_apart hb.aG hb.aNw b0 hi)
        (fun hx => (hb.sep _ (.inl hx)).2.2 (AHxBh.inRn _ hi))
        (fun hx => (hb.sep _ (.inr hx)).2.2 (AHxBh.inRn _ hi))).trans ?_
      exact (hf1 _ fun hx => hnw (hFw _ hx)).trans (hH.ok t0 _ hnw)
    have hwmp : Mapped st2.data.dmem (W 224 m) (stack + 232) := fun i hi => by
      have hw : WinN N m (W 224 m + BitVec.ofNat 64 i) := by
        unfold WinN
        rw [X86.Sym.inRange_iff g4, toNat_add_ofNat _ _ (by omega), hW, g1]
        omega_only [hi, g3, hc, h0]
      exact hmp _ (fun hx => (hb.sep _ (.inr hx)).1 hw) (hkm1 _ (hs.wMap i hi))
    refine .done _ (.inr ⟨hpc2, hsp2.trans (by rw [hsp1]), ?_, ?_, ?_, ?_, ?_,
      fun p hp => ?_, ?_, hintK, arrK, hwmp, hq2.2.2.2.2.trans hLB.df,
      ⟨d, st.data, st1.data, hKC, hq, t0, hLB, hq2, (hcs2 .r15 rfl).trans (hm1.regs .r15 _ r151)⟩⟩)
    · rw [hcs2 .rbx rfl]; exact (reg_all hm1 kp1 (q := .rbx) (by simp)).trans hH.rbx
    · rw [hcs2 .rbp rfl]; exact (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hH.rbp
    · rw [hcs2 .r12 rfl]; exact (reg_all hm1 kp1 (q := .r12) (by simp)).trans hH.r12
    · rw [hcs2 .r13 rfl]; exact (reg_all hm1 kp1 (q := .r13) (by simp)).trans hH.r13
    · rw [hcs2 .r14 rfl]; exact (reg_all hm1 kp1 (q := .r14) (by simp)).trans hH.r14
    · have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← hH.cf.words p hp]
      exact word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frK _ (by omega) (by omega)
    · rw [← hH.w56]
      exact wordN_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frK _ (by omega) (by omega)

end

end X86.Pilot.AHxAa
