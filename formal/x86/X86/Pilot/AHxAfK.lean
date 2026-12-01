module

public import X86.Pilot.AHxAfDefs
public import X86.Pilot.AHxAaK

/-!
# `apply_hint`, arm 1: through `k_word_at`

The caller's words in `R 216` (`ws8`, `cf8`, `cf8'`). `step379`: from the arm's label, `w379` (`ptr`, `size`,
`start_inverse` to the frame) and `k_word_at` (its precondition from `BP.kp` at the call, a `KCall`); `H395` after it
returns, the frame back at `R 208`.
-/

namespace X86.Pilot.AHxAf

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxWit (fpOf)
open X86.Pilot.AHxAr (ptW szW)
open X86.Pilot.AHxAa (kwL kw_eff)

@[expose] public section

/-- The caller's words in `R 216`. -/
def ws8 (m : MachineData) : List (Nat × BitVec 64) :=
  [(168, reg m .rbx), (176, reg m .r12), (184, reg m .r13), (192, reg m .r14), (200, reg m .r15), (208, reg m .rbp),
    (216, word m.dmem (rspOf m))]

theorem r8 (m : MachineData) (o : Nat) : R 216 m + BitVec.ofNat 64 (o + 8) = R 208 m + BitVec.ofNat 64 o := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

theorem cf8 {m d : MachineData} (h : CallFrame m (R 208 m) (ApplyHint.ws m) d) : CallFrame m (R 216 m) (ws8 m) d := by
  refine ⟨fun p hp => ?_, h.df, h.kept⟩
  have hw : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ApplyHint.ws m →
      word d.dmem (R 216 m + BitVec.ofNat 64 (o + 8)) = v :=
    fun hm => by rw [r8]; exact h.words (_, _) hm
  simp only [ws8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hw (by simp [ApplyHint.ws])

theorem cf8' {m d : MachineData} (h : CallFrame m (R 216 m) (ws8 m) d) :
    CallFrame m (R 208 m) (ApplyHint.ws m) d := by
  refine ⟨fun p hp => ?_, h.df, h.kept⟩
  have hw : ∀ {o : Nat} {v : BitVec 64}, (o + 8, v) ∈ ws8 m → word d.dmem (R 208 m + BitVec.ofNat 64 o) = v :=
    fun hm => by rw [← r8]; exact h.words (_, _) hm
  simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hw (by simp [ws8])

variable [AllocModel] [XHostV]

theorem step379 {k : Nat} (hp : Placed code k) (hkw : Spec (Labels.label kwL) KWordAt.Pre KWordAt.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (ha : ArmAt k 1 m st) :
    Eventually (stepX) (H395 k m) st := by
  have hs := hpre.stk
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hM
  have hc : N = 4296 := rfl
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  have e216 : (R 216 m).toNat = (rspOf m).toNat - 216 := toNat_below (by omega)
  obtain ⟨hBm, hBn⟩ : Mapped st.data.dmem (R 216 m) 224 ∧ NoWrap (R 216 m) 224 :=
    part_ok hs.wMap hs.wNw ha.cf.kept (by rw [hW, e216]; omega) (by rw [hW, e216]; omega)
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hal : (R 216 m).toNat % 2 ^ 4 = 0 := by have := hM.al; rw [e216]; omega
  have hHm : Mapped st.data.dmem (reg m .rdi) 40 := hb.hMap.of_kept ha.cf.kept
  have hMm : Mapped st.data.dmem (reg m .rdx) 24 := (hM.hMap.mono (by decide)).of_kept ha.cf.kept
  have hMn : NoWrap (reg m .rdx) 24 := hM.hNw.mono (by decide)
  have fM : Apart (R 216 m) 224 (reg m .rdx) 24 :=
    apart_symm ((LogBelow.apart_in hM.hW (b := R 216 m) (k := 224) (by rw [g1, e216]; omega_only [g3, hc])
      (by rw [g1, e216]; omega_only [g3, hc])).mono (by decide) (Nat.le_refl _))
  let E := Env.ofMachine st.data [(R 216 m, 224), (reg m .rdi, 40), (reg m .rdx, 24)] (fun _ => 0)
    (Host.addrOf (k + 395)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hHm, hb.hNw⟩, ⟨hMm, hMn⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.fh
      · exact fM)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb.hM)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S379 st.data := by
    have h0' : Match E (init [224, 40, 24] [(.rsp, .ptr 0 16), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨(ha.rsp.trans (r8 m 8).symm).trans (eval_ptr rfl 16).symm, ha.r13.trans (ptr0 rfl).symm,
          ha.rbp.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (by rw [Env.base_eq (b := R 216 m) (n := 224) rfl]; exact hal)
  ok_split w379_ok with bx1 cx1 dx1 si1 di1 sp1 bp1 r131 kp1 ra1 m24 m32 m64 m72 ww1 rg1
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 216 m) 224 q := fun q hq => by
    have e : (R 208 m + BitVec.ofNat 64 160).toNat = (rspOf m).toNat - 48 := by
      rw [← r8 m 160, X86.Sym.toNat_add_ofNat _ _ (by omega), e216]; omega
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hBn', e216]
    omega
  have hFw : ∀ q, InRange (R 216 m) 224 q → WinN N m q := fun q h => by
    unfold WinN
    rw [X86.Sym.inRange_iff g4, g1]
    rw [X86.Sym.inRange_iff hBn', e216] at h
    omega_only [h, g3, hc, h0]
  have hHst : ∀ i < 40, st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := fun i hi => ha.frame _ fun hx =>
    not_inRange_of_apart (apart_symm hb.fh) hb.hNw hBn hi (inF _ hx)
  have hl4 : ∀ o, o + 4 ≤ 40 → (Sym.load 1 o 4).eval E = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 :=
    fun o ho => by
      show E.load 1 o 4 = _
      rw [load_eqN (r := 1) rfl hHm ho]
      exact wordN_congr fun i hi => by rw [← add_ofNat_add]; exact hHst _ (by omega)
  have hl8 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = word m.dmem (reg m .rdi + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl hHm ho).trans (word_congr fun i hi => by
      rw [← add_ofNat_add]; exact hHst _ (by omega))
  have hMst : ∀ o, o + 8 ≤ 24 → (Sym.load 2 o 8).eval E = word m.dmem (reg m .rdx + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 2) rfl hMm ho).trans (ha.frame.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact not_inRange_of_apart (apart_symm fM) hMn hBn (by omega) (inF _ hx))
  have hfp : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    have h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := ha.r14
    simp only [Sym.eval, h14, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  walk_open hp w379 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 216 m) 224) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      rw [X86.Sym.inRange_iff hBn']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega
  have hfm1 : SameOutside m.dmem st1.data.dmem (WinN N m) :=
    (ha.frame.trans hf1).mono fun q h => hFw q (h.elim (inF q) id)
  have hsp1 : rspOf st1.data = R 208 m :=
    (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 8).trans (by simpa using r8 m 0))
  have hKC : KCall m st1.data := ⟨hsp1, (hm1.regs .rdi _ di1).trans (hMst 8 (by decide)),
    (hm1.regs .rsi _ si1).trans (hMst 16 (by decide)), (hm1.regs .rdx _ dx1).trans hfp,
    (hm1.regs .rcx _ cx1).trans (hl4 12 (by decide)), hfm1, ha.cf.kept.trans hk1,
    hm1.df.trans (ha.cf.df.trans hpre.stk.df)⟩
  have hcf1 : CallFrame m (R 216 m) (ws8 m) st1.data :=
    (cf8 ha.cf).walk hm1 hwf ww1 (r := 0) (sz := 224) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact absurd rfl hne
  have hBm1 : Mapped st1.data.dmem (R 216 m) 224 := hBm.of_kept hk1
  have l192 : (W 192 st1.data).toNat = (rspOf m).toNat - 208 - (stack + 192) := by
    unfold W; rw [hsp1, toNat_below (by rw [hR]; omega_only [g3, hc]), hR]
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hsg := hs.wG
  unfold Apart at hsg
  -- a byte of `R 216` from 8 on is outside `k_word_at`'s changes
  have notX : ∀ t, 8 ≤ t → t < 224 → ¬(InRange (W 192 st1.data) (stack + 192) (R 216 m + BitVec.ofNat 64 t) ∨
      InRange base size (R 216 m + BitVec.ofNat 64 t) ∨ st1.data.dmem.get? (R 216 m + BitVec.ofNat 64 t) = none) := by
    intro t h8 ht hx
    have et := frame_nat hBn ht
    rcases hx with hx | hx | hx
    · rw [X86.Sym.inRange_iff (by rw [l192]; omega_only [g3, g4, hR, g1, hc]), l192, et, e216] at hx
      omega_only [hx, hR, g3, hc, h8, h0]
    · rw [X86.Sym.inRange_iff b0, et, e216] at hx
      omega
    · have := hBm1 t ht
      rw [hx] at this
      exact absurd this (by decide)
  have hw4 : ∀ {o : Nat}, o + 4 ≤ 224 → ∀ {x : Sym}, loadSym w379.S0.mem 0 o 4 = x →
      wordN st1.data.dmem (R 216 m + BitVec.ofNat 64 o) 4 = x.eval E := fun ho x hx => by
    have h := hm1.loadSym hwf (r := 0) (o := _) (n := 4) rfl ho (by decide)
    rw [hx] at h
    unfold wordN
    rw [h.1, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw8 : ∀ {o : Nat}, o + 8 ≤ 224 → ∀ {x : Sym}, loadSym w379.S0.mem 0 o 8 = x →
      word st1.data.dmem (R 216 m + BitVec.ofNat 64 o) = x.eval E := fun ho x hx => by
    rw [hm1.word hwf (r := 0) (sz := 224) (by rw [rg1]; rfl) rfl ho, hx]
  refine CallFrame.step hcf1 hpc1 hkw (hb.kp _ hKC) (X := fun q => InRange (W 192 st1.data) (stack + 192) q ∨
      InRange base size q ∨ st1.data.dmem.get? q = none) (fun d' hq => ⟨(kw_eff hq).1, hq.2.2.2⟩)
    (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have hp1 : 168 ≤ p.1 ∧ p.1 ≤ 216 := by
      simp only [ws8, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact notX (p.1 + j) (by omega) (by omega) hx
  · obtain ⟨hX, htg, hok⟩ := kw_eff hq
    have kX : ∀ o n, 8 ≤ o → o + n ≤ 224 → ∀ i < n, st2.data.dmem.get? (R 216 m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
        = st1.data.dmem.get? (R 216 m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n h1 h2 i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX _ (notX (o + i) (by omega) (by omega))
    refine ⟨hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_, ?_, ?_, cf8' hcf2, ?_, ?_, ?_, htg, fun h0 => ?_,
      ⟨st1.data, hKC, hq⟩⟩
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl]; exact (hm1.regs .rbx _ bx1).trans
        (ha.kept .rcx (by simp [keptE]))
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]; exact (hm1.regs .rbp _ bp1).trans (ptr0 rfl)
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl]
      exact (reg_all hm1 kp1 (q := .r12) (by simp)).trans ha.r12
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r13 rfl]; exact (hm1.regs .r13 _ r131).trans (hl4 16 (by decide))
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]
      exact (reg_all hm1 kp1 (q := .r14) (by simp)).trans ha.r14
    · rw [← r8 m 16, wordN_congr (kX 24 4 (by decide) (by decide)), hw4 (by decide) m24]
      exact hl4 4 (by decide)
    · rw [← r8 m 24, wordN_congr (kX 32 4 (by decide) (by decide)), hw4 (by decide) m32]
      exact hl4 8 (by decide)
    · rw [← r8 m 56, word_congr (kX 64 8 (by decide) (by decide)), hw8 (by decide) m64]
      exact hl8 24 (by decide)
    · refine (hfm1.trans (hok h0)).mono fun q h => h.elim id fun h => ?_
      unfold WinN
      rw [X86.Sym.inRange_iff g4, g1]
      rw [X86.Sym.inRange_iff (by rw [l192]; omega_only [g3, g4, hR, g1, hc]), l192] at h
      omega_only [h, hR, g3, hc]

end

end X86.Pilot.AHxAf
