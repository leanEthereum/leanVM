module

public import X86.Pilot.AHxAfL
public import X86.Pilot.AHxAaT

/-!
# `apply_hint`, arm 1: after `log_below`

`step423`: from `H423`, `w423`: no power, the `Fault::NotAGPower` tail (`AHxAa.nag` from 665); `size * n + tail` past
`u32`, the `Fault::OutOfMemory` tail (`ApplyHint.oom`, its box against `log_below`'s return by `oom_congr`); else
the tail jump to `alloc` with that many cells (`AHxAr.tail343`, `AHxAr.tailPre`). `body`: the arm's `BodyOk`.
-/

namespace X86.Pilot.AHxAf

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxAr (ptW szW tmA allocL)
open X86.Pilot.AHxAa (lbL kwL Nag nag)

@[expose] public section

variable [AllocModel]

/-- An `OutOfMemory` box from a machine whose memory is `e`'s. -/
theorem oom_congr {M x d' : MachineData} {e : DataMem} (hf : SameOutside e x.dmem (fun _ => False))
    (hk : Kept e x.dmem) (h : Oom M x d') : Oom M (withMem M e) d' := by
  obtain ⟨h0, h16, hF, hA, h6, hfr, hsv⟩ := h
  have hl : ∀ q, live x.dmem q = live e q := live_eq hf fun _ _ h => h
  exact ⟨h0, h16, KWordAt.fresh_of hk hF, ⟨hA.1, fun q hq => (hA.2 q hq).trans (hl q), (hl _).symm.trans hA.3⟩, h6,
    (hf.trans hfr).mono fun q h => h.elim (fun h => h.elim) id, hsv⟩

omit [AllocModel] in
theorem eax_eval [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : E.regs .rax = BitVec.ofNat 64 v) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = decide (v = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

omit [AllocModel] in
theorem cells_eval [Labels] {E : Env} {a n t : Nat} (ha : a < 2 ^ 32) (hn : n < 2 ^ 32) (ht : t < 2 ^ 32)
    (h : a * n + t < 2 ^ 32) (h24 : (Sym.load 0 24 4).eval E = BitVec.ofNat 64 a)
    (hdx : E.regs .rdx = BitVec.ofNat 64 n) (h13 : E.regs .r13 = BitVec.ofNat 64 t) :
    (Sym.bin .add .W32 (.reg .r13) prS).eval E = BitVec.ofNat 64 (a * n + t) := by
  show BinOp.apply .add .W32 (E.regs .r13) (BinOp.apply .mul .W32 ((Sym.load 0 24 4).eval E) (E.regs .rdx)) = _
  rw [h24, hdx, h13]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a % 2 ^ 64 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n % 2 ^ 64 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show t % 2 ^ 64 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)]
  generalize a * n = P at *
  omega

variable [XHostV]

theorem step423 {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post) {m : MachineData} (hpre : ApplyHint.Pre m)
    (hb : BP m) {st : MachineState} (hH : H423 k m st) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) st := by
  obtain ⟨d0, d1, d2, hKC, hq, t0, hnz, hLB, hq2, h15⟩ := hH.call
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hFm : Mapped st.data.dmem (R 208 m) 216 :=
    mapped_sub hH.wmp hs.wNw (by rw [hW, hR]; omega) (by rw [hW, hR]; omega)
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S395 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w423_ok with sp0 ww0 rg0 k0 sp1 ww1 rg1 cx2 dx2 si2 di2 sp2 r82 r92 ww2 rg2
  have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have h := hH.ws (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rwa [r_add 208 m] at h
  have hS0 : Stk 224 (withMem m st.data.dmem) := ⟨hs.sp, hH.wmp, hs.wNw, hs.wG, hs.df⟩
  have hdf0 : m.df = false := hs.df
  have cfAt : ∀ s : MachineData, SameOutside st.data.dmem s.dmem (fun _ => False) → Kept st.data.dmem s.dmem →
      s.df = false → CallFrame (withMem m st.data.dmem) (R 208 m) (ApplyHint.ws (withMem m st.data.dmem)) s :=
    fun s hf hk hd => by
      refine ⟨fun p hp => ?_, hd.trans hdf0.symm, hk⟩
      rw [hf.word fun _ _ h => h]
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
  have hpcR : ∀ s : MachineState, s.pc = retOf (withMem m st.data.dmem) → s.pc = retOf m := fun s h => by
    rw [h]
    show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hret]
  have hrax := hq2.1
  have hrdx := hq2.2.1
  have hbnd : (LogBelow.bndL d2).toNat = 2 ^ 28 := by unfold LogBelow.bndL; rw [hLB.rdx]; rfl
  have hsz32 : (szW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have htl32 : (tlW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
  have h24 : (Sym.load 0 24 4).eval E = BitVec.ofNat 64 (szW m).toNat := by
    show E.load 0 24 4 = _
    rw [load_eqN (r := 0) rfl hFm (by decide), hH.w24, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h13 : E.regs .r13 = BitVec.ofNat 64 (tlW m).toNat := by
    show reg st.data .r13 = _
    rw [hH.r13, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have mkQ : ∀ s : MachineData,
      (LogBelow.resM d2 = none → Nag (withMem m st.data.dmem) st.data.dmem s (spanB (reg d1 .rdx) (siLo m))) →
      (∀ n, LogBelow.resM d2 = some n → 2 ^ 32 ≤ cellsN m n →
        ApplyHint.Oom (withMem m st.data.dmem) (withMem m st.data.dmem) s) →
      (∀ n, LogBelow.resM d2 = some n → cellsN m n < 2 ^ 32 →
        AHxAr.AQ (withMem m st.data.dmem) (ptW m) (BitVec.ofNat 64 (cellsN m n)) s) → Regs m s → Q m s :=
    fun s h1 h2 h3 hr => ⟨⟨d0, d1, hKC, hq, fun t1 => absurd (t0.symm.trans t1) (by decide),
      fun _ hz => absurd hz hnz, fun _ _ => ⟨d2, st.data, hLB, hq2, h1, h2, h3⟩⟩, hr⟩
  have someN : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = false →
      ∃ n, LogBelow.resM d2 = some n := fun h => by
    rcases hres : LogBelow.resM d2 with _ | n
    · have h0' : reg st.data .rax = BitVec.ofNat 64 0 := by rw [hrax, hres]; rfl
      have := (eax_eval (E := E) (by decide) h0').symm.trans h
      exact absurd this (by decide)
    · exact ⟨n, rfl⟩
  have nOf : ∀ n, LogBelow.resM d2 = some n → n < 2 ^ 28 ∧ E.regs .rdx = BitVec.ofNat 64 n := fun n hn =>
    ⟨by have := ExecLogAt.resM_lt hn; rwa [hbnd] at this, hrdx n hn⟩
  walk_open hp w423 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- no power
    have hnone : LogBelow.resM d2 = none := by
      rcases hres : LogBelow.resM d2 with _ | n
      · rfl
      · have h1 : reg st.data .rax = BitVec.ofNat 64 1 := by rw [hrax, hres]; rfl
        have := (eax_eval (E := E) (by decide) h1).symm.trans hc1.1
        exact absurd this (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have h151 : reg st1.data .r15 = spanB (reg d1 .rdx) (siLo m) := (reg_all hm1 k0 (q := .r15) (by simp)).trans h15
    refine (nag hp hfault hS0 (.inr hpc1) ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8))
      (cfAt _ hf1 hk1 (hm1.df.trans hH.df)) (hf1.mono fun _ h => h.elim) hk1).mono fun s ⟨h1, h2, h3⟩ =>
        ⟨hpcR s h1, h2, mkQ _ (fun _ => by rwa [h151] at h3) (fun n hn => absurd (hnone.symm.trans hn) (by simp))
          (fun n hn => absurd (hnone.symm.trans hn) (by simp)) ⟨h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2⟩⟩
  · -- `size * n + tail` past `u32`
    obtain ⟨n, hn⟩ := someN hc1.2.1
    obtain ⟨hn28, hdx⟩ := nOf n hn
    have hov : 2 ^ 32 ≤ cellsN m n := by
      have := (ov_eval hsz32 (by omega) htl32 h24 hdx h13).symm.trans hc1.1
      simpa [cellsN] using this
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine (ApplyHint.oom hp hfault hS0 hpc1 ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8))
      (cfAt _ hf1 hk1 (hm1.df.trans hH.df))).mono fun s ⟨h1, h2, ho⟩ =>
        ⟨hpcR s h1, h2, mkQ _ (fun h => absurd (hn.symm.trans h) (by simp))
          (fun n' hn' _ => oom_congr hf1 hk1 ho)
          (fun n' hn' hlt => absurd hov (by rw [hn] at hn'; cases hn'; omega))
          ⟨ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩⟩
  · -- the tail jump to `alloc`
    obtain ⟨n, hn⟩ := someN hc1.2.1
    obtain ⟨hn28, hdx⟩ := nOf n hn
    have hlt : cellsN m n < 2 ^ 32 := by
      have := (ov_eval hsz32 (by omega) htl32 h24 hdx h13).symm.trans hc1.1
      have : ¬2 ^ 32 ≤ (szW m).toNat * n + (tlW m).toNat := by simpa using this
      unfold cellsN; omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have h8 : reg st1.data .r8 = ptW m := by
      refine (hm1.regs .r8 _ r82).trans ?_
      show E.load 0 16 4 = _
      rw [load_eqN (r := 0) rfl hFm (by decide)]
      exact hH.w16
    have h9 : reg st1.data .r9 = BitVec.ofNat 64 (cellsN m n) :=
      (hm1.regs .r9 _ r92).trans (cells_eval hsz32 (by omega) htl32 hlt h24 hdx h13)
    have hT := fun t (ht : AHxAr.At (withMem m st.data.dmem) st1.data t) =>
      AHxAr.tailPre (m := withMem m st.data.dmem) (hb.pre d0 d1 d2 st.data n hKC hq t0 hLB hq2 hn hlt) h8 h9
        ((hm1.regs .rdi _ di2).trans hH.rbp) ((hm1.regs .rsi _ si2).trans hH.rbx)
        ((hm1.regs .rdx _ dx2).trans (by
          show BinOp.apply .add .W64 _ (reg st.data .r12) = _
          rw [hH.r12]; rfl))
        ((hm1.regs .rcx _ cx2).trans (by
          show UnOp.apply .trunc .W32 (reg st.data .r14) = _
          rw [hH.r14]; rfl))
        (hf1.mono fun _ h => h.elim) hk1 ht
    refine (AHxAr.tail343 hp halloc hS0 hpc1 ((hm1.regs .rsp _ sp2).trans (eval_ptr rfl 8))
      (cfAt _ hf1 hk1 (hm1.df.trans hH.df)) fun t ht => (hT t ht).1).mono
      fun s ⟨h1, h2, ⟨t, ht, hq3⟩, hr⟩ => ⟨hpcR s h1, h2, mkQ _ (fun h => absurd (hn.symm.trans h) (by simp))
        (fun n' hn' hge => absurd hge (by rw [hn] at hn'; cases hn'; omega))
        (fun n' hn' _ => by
          rw [hn] at hn'
          cases hn'
          exact ⟨t, (hT t ht).2.1, (hT t ht).2.2.1, (hT t ht).2.2.2, hq3⟩) hr⟩

/-- **Arm 1 (`AllocFrames`)**: `size * g.log(x * start_inverse) + tail` cells for the frames of a loop bound by
`x = m[fp + end]`, then `alloc` as a tail call. -/
theorem body {k : Nat} (hp : Placed code k) (hkw : Spec (Labels.label kwL) KWordAt.Pre KWordAt.Post)
    (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post) : BodyOk k 1 BP Q := fun _ hpre hb _ ha =>
  (step379 hp hkw hpre hb ha).bind fun _ hH => (step395 hp hlb hfault hpre hb hH).bind fun _ h => h.elim
    (fun h => .done _ h) fun h => step423 hp hfault halloc hpre hb h

end

end X86.Pilot.AHxAf
