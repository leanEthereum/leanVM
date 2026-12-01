module

public import X86.Pilot.AHxAaDefs
public import X86.Pilot.AHxLimbDefs
public import X86.Pilot.AHxBdKit

/-!
# `apply_hint`, arm 4: through `k_word_at`

`step148`: from the arm's label, `w148` (`ptr` to frame offset 56) and `k_word_at` (its precondition from `BP.kp` at
the call, a `KCall`); `H159` is the point after it returns: the frame's words and `ptr` kept, its result's tag 0 or 1,
on `Ok` the memory changed in the arm's window only.
-/

namespace X86.Pilot.AHxAa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxWit (fpOf)
open X86.Pilot.AHxAr (ptW)

@[expose] public section

def kwL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute9k_word_at"

variable [AllocModel] [XHostV]

/-- What `k_word_at` from a call `d` may change, and its result's tag. -/
theorem kw_eff {d d' : MachineData} (hq : KWordAt.Post d d') :
    SameOutside d.dmem d'.dmem (fun q => InRange (W 192 d) (stack + 192) q ∨ InRange base size q ∨
      d.dmem.get? q = none) ∧ (reg d' .rax = 0 ∨ reg d' .rax = 1) ∧
    (reg d' .rax = 0 → SameOutside d.dmem d'.dmem (InRange (W 192 d) (stack + 192))) := by
  obtain ⟨hA, hB, hC, -⟩ := hq
  have boxX : ∀ t, KWordAt.Boxed d d' t → SameOutside d.dmem d'.dmem (fun q => InRange (W 192 d) (stack + 192) q ∨
      InRange base size q ∨ d.dmem.get? q = none) := fun t ⟨_, _, hF, _, _, hfr⟩ => hfr.mono fun q h => by
    rcases h with h | h | h
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact .inr (.inr (hF.2.1 _ i1))
    · exact .inr (.inl h)
    · exact .inl h
  by_cases hlt : KWordAt.cK d < 2 ^ 28
  · by_cases hh : KWordAt.hi d = 0
    · obtain ⟨h0, -, hso⟩ := hA hlt hh
      exact ⟨hso.mono fun q h => .inl h, .inl h0, fun _ => hso⟩
    · obtain ⟨h1, hbx, -⟩ := hB hlt hh
      exact ⟨boxX 2 hbx, .inr h1, fun h0 => absurd (h0.symm.trans h1) (by decide)⟩
  · obtain ⟨h1, hbx⟩ := hC (Nat.le_of_not_lt hlt)
    exact ⟨boxX 6 hbx, .inr h1, fun h0 => absurd (h0.symm.trans h1) (by decide)⟩

theorem step148 {k : Nat} (hp : Placed code k) (hkw : Spec (Labels.label kwL) KWordAt.Pre KWordAt.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (ha : ArmAt k 4 m st) :
    Eventually (stepX) (H159 k m) st := by
  have hs := hpre.stk
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hM
  have hc : N = 4296 := rfl
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept ha.cf.kept
  have hHm : Mapped st.data.dmem (reg m .rdi) 40 := hb.hMap.of_kept ha.cf.kept
  have hMm : Mapped st.data.dmem (reg m .rdx) 24 := (hM.hMap.mono (by decide)).of_kept ha.cf.kept
  have hMn : NoWrap (reg m .rdx) 24 := hM.hNw.mono (by decide)
  have fM : Apart (R 208 m) 216 (reg m .rdx) 24 :=
    apart_symm ((LogBelow.apart_in hM.hW (b := R 208 m) (k := 216) (by rw [g1, g2]; omega_only [g3, hc])
      (by rw [g1, g2]; omega_only [g3, hc])).mono (by decide) (Nat.le_refl _))
  have hhM : Apart (reg m .rdi) 40 (reg m .rdx) 24 := hb.hM
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 40), (reg m .rdx, 24)] (fun _ => 0)
    (Host.addrOf (k + 159)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hHm, hb.hNw⟩, ⟨hMm, hMn⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.fh
      · exact fM)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hhM)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S148 st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨ha.rsp.trans (eval_ptr rfl 8).symm, ha.r13.trans (ptr0 rfl).symm, ha.rbp.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial
  ok_split w148_ok with bx1 cx1 dx1 si1 di1 sp1 bp1 r131 kp1 ra1 m56 ww1 rg1
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 208 m) 216 q := fun q hq => by
    have e := frame_nat hBn (o := 160) (by decide)
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hBn']
    omega
  have hFw : ∀ q, InRange (R 208 m) 216 q → WinN N m q := fun q h => by
    obtain ⟨i1, i2⟩ := inRange_eq h
    rw [← i2]
    exact AHxLimb.fr_win hM i1
  have hHst : ∀ i < 40, st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := fun i hi => ha.frame _ fun hx =>
    not_inRange_of_apart (apart_symm hb.fh) hb.hNw hBn hi (inF _ hx)
  have hl4 : ∀ o, o + 4 ≤ 40 → (Sym.load 1 o 4).eval E = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 :=
    fun o ho => by
      show E.load 1 o 4 = _
      rw [load_eqN (r := 1) rfl hHm ho]
      exact wordN_congr fun i hi => by rw [← add_ofNat_add]; exact hHst _ (by omega)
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
  walk_open hp w148 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 216) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      rw [X86.Sym.inRange_iff hBn']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega
  have hfm1 : SameOutside m.dmem st1.data.dmem (WinN N m) :=
    (ha.frame.trans hf1).mono fun q h => hFw q (h.elim (inF q) id)
  have hsp1 : rspOf st1.data = R 208 m := (hm1.regs .rsp _ sp1).trans (ptr0 rfl)
  have hKC : KCall m st1.data := ⟨hsp1, (hm1.regs .rdi _ di1).trans (hMst 8 (by decide)),
    (hm1.regs .rsi _ si1).trans (hMst 16 (by decide)), (hm1.regs .rdx _ dx1).trans hfp,
    (hm1.regs .rcx _ cx1).trans (hl4 8 (by decide)), hfm1, ha.cf.kept.trans hk1,
    hm1.df.trans (ha.cf.df.trans hpre.stk.df)⟩
  have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
    ha.cf.walk hm1 hwf ww1 (r := 0) (sz := 216) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
  have hBm1 : Mapped st1.data.dmem (R 208 m) 216 := hBm.of_kept hk1
  have l192 : (W 192 st1.data).toNat = (rspOf m).toNat - 208 - (stack + 192) := by
    unfold W; rw [hsp1, toNat_below (by rw [g2]; omega_only [g3, hc]), g2]
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hsg := hs.wG
  have hsw := hs.wNw
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  unfold Apart at hsg
  unfold NoWrap at hsw
  -- a frame byte is outside `k_word_at`'s changes
  have notX : ∀ t, t < 216 → ¬(InRange (W 192 st1.data) (stack + 192) (R 208 m + BitVec.ofNat 64 t) ∨
      InRange base size (R 208 m + BitVec.ofNat 64 t) ∨ st1.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) = none) := by
    intro t ht hx
    have et := frame_nat hBn ht
    rcases hx with hx | hx | hx
    · rw [X86.Sym.inRange_iff (by rw [l192]; omega_only [g3, g4, g2, g1, hc]), l192, et] at hx
      omega_only [hx, g2, g3, hc]
    · rw [X86.Sym.inRange_iff b0, et] at hx
      omega
    · have := hBm1 t ht
      rw [hx] at this
      exact absurd this (by decide)
  have h56 := hm1.loadSym hwf (r := 0) (o := 56) (n := 4) rfl (by decide) (by decide)
  rw [m56] at h56
  refine CallFrame.step hcf1 hpc1 hkw (hb.kp _ hKC) (X := fun q => InRange (W 192 st1.data) (stack + 192) q ∨
      InRange base size q ∨ st1.data.dmem.get? q = none) (fun d' hq => ⟨(kw_eff hq).1, hq.2.2.2⟩)
    (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨e, h1, h2⟩ := wnat hs hp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact notX (p.1 + j) (by omega) hx
  · obtain ⟨hX, htg, hok⟩ := kw_eff hq
    refine ⟨hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_, ?_, ?_, hcf2, ?_, htg, fun h0 => ?_, ⟨st1.data, hKC, hq⟩⟩
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl]; exact (hm1.regs .rbx _ bx1).trans
        (ha.kept .rcx (by simp [keptE]))
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]; exact (hm1.regs .rbp _ bp1).trans (ptr0 rfl)
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl]
      exact (reg_all hm1 kp1 (q := .r12) (by simp)).trans ha.r12
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r13 rfl]; exact (hm1.regs .r13 _ r131).trans (ptr0 rfl)
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]
      exact (reg_all hm1 kp1 (q := .r14) (by simp)).trans ha.r14
    · rw [hX.wordN fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact notX (56 + i) (by omega)]
      unfold wordN
      rw [h56.1, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hl4 4 (by decide)
    · refine (hfm1.trans (hok h0)).mono fun q h => h.elim id fun h => ?_
      unfold WinN
      rw [X86.Sym.inRange_iff g4, g1]
      rw [X86.Sym.inRange_iff (by rw [l192]; omega_only [g3, g4, g2, g1, hc]), l192] at h
      omega_only [h, g2, g3, hc]

end

end X86.Pilot.AHxAa
