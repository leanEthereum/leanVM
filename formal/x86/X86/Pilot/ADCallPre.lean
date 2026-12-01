module

public import X86.Pilot.ADKit2

/-!
# `aggregate_deferred_claims`: the callees' preconditions at a call

At every call RSP is `R0 m` (the frame's base less the return address). `Env0` is what any machine of the run keeps
(the read-only bytes, the window mapped, DF clear); from it and the arguments, the preconditions of `hash_from_state`,
`keccak_f`, `memcpy`, `g_pow` and `absorb` (`hfs_pre`, `kf_pre`, `mc_pre`, `gp_pre`, `ab_pre`), and `absorb`'s step on
the transcript (`ab_fs`).
-/

namespace X86.Pilot.ADCallPre

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADModel
open X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.SampleVecModel

@[expose] public section

/-! ## The transcript's pending count -/

theorem fsAbsorb_pend {f : Fs} (h : f.pend.toNat ≤ 4) (a b c : BitVec 64) : (fsAbsorb f a b c).pend.toNat ≤ 4 := by
  unfold fsAbsorb
  by_cases h4 : f.pend.toNat = 4
  · rw [ite_eq_left h4]; exact (by decide : (1 : BitVec 64).toNat ≤ 4)
  · rw [ite_eq_right h4]
    show (BitVec.ofNat 64 (f.pend.toNat + 1)).toNat ≤ 4
    rw [BitVec.toNat_ofNat]
    omega

theorem obsAll_pend {f : Fs} (h : f.pend.toNat ≤ 4) (xs : List V) : (obsAll f xs).pend.toNat ≤ 4 := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih => exact ih (fsAbsorb_pend h _ _ _)

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

/-- **What every machine of the run keeps**: the read-only bytes, the window mapped, DF clear. -/
structure Env0 (K : Nat) (m d : MachineData) : Prop where
  ro : ∀ r ∈ roL m, ∀ i < r.2, d.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i)
  win : Mapped d.dmem (W K m) (stack + K + 8)
  df : d.df = false

theorem env0_body (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) : Env0 K m st.data :=
  ⟨fun _ hr _ hi => ro_same hpre hB hr hi, win_map hpre hB.ko, hB.df.trans hpre.df⟩

theorem env0_entry (hpre : Pre K Kc m) : Env0 K m m :=
  ⟨fun _ _ _ _ => rfl, hpre.stk.wMap, hpre.df⟩

theorem Env0.lo (hpre : Pre K Kc m) {d d' : MachineData} (h : Env0 K m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → Lo K m q) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Env0 K m d' :=
  ⟨fun r hr i hi => (hf _ fun hx => ro_lo hpre hr hi (hX _ hx)).trans (h.ro r hr i hi), h.win.of_kept hk,
    hdf.trans h.df⟩

theorem Env0.map (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) {r : BitVec 64 × Nat} (hr : r ∈ roL m) :
    Mapped d.dmem r.1 r.2 := fun i hi => by
  rw [h.ro r hr i hi]; exact (hpre.roMap r hr).1 i hi

theorem Env0.rcAt (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) :
    BytesAt d.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := fun i hi =>
  (h.ro (KeccakF.tbl KeccakF.rcL, 192) (by simp [roL]) i (by rw [KeccakF.rcBytes_length] at hi; exact hi)).trans
    (hpre.rcAt i hi)

theorem Env0.mAt (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) : BytesAt d.dmem GPow.mT GPow.mBytes :=
  fun i hi => (h.ro (GPow.mT, 8) (by simp [roL]) i (by simpa [GPow.mBytes] using hi)).trans (hpre.mAt i hi)

/-- A read-only range apart from a part of the window. -/
theorem ro_apart (hpre : Pre K Kc m) {r : BitVec 64 × Nat} (hr : r ∈ roL m) (h0 : r.2 ≠ 0) {b : BitVec 64}
    {n : Nat} (h1 : (W K m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) : Apart r.1 r.2 b n := by
  obtain ⟨hs, -, h3, hw, -⟩ := geo hpre
  have := ro_win hpre hr h0
  unfold Apart at this ⊢
  omega

theorem ro_nw (hpre : Pre K Kc m) {r : BitVec 64 × Nat} (hr : r ∈ roL m) : r.1.toNat + r.2 ≤ 2 ^ 64 :=
  (hpre.roMap r hr).2

/-- RSP at a call, as a number. -/
theorem r0_nat (hpre : Pre K Kc m) : (R0 m).toNat = (rspOf m).toNat - 1008 ∧ 4000 ≤ (R0 m).toNat ∧
    (R0 m).toNat % 16 = 8 ∧ (W K m).toNat + 4000 ≤ (R0 m).toNat := by
  obtain ⟨-, -, -, -, -, -, hr, -⟩ := geo hpre
  have h5 := w_le hpre
  have := hpre.al
  omega

/-- A slot of the frame, as a number. -/
theorem fa_win (hpre : Pre K Kc m) {o n : Nat} (hn : o + n ≤ 1000) :
    (fa m o).toNat = (R0 m).toNat + 8 + o ∧ (W K m).toNat ≤ (fa m o).toNat ∧
      (fa m o).toNat + n ≤ (rspOf m).toNat + 8 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, -⟩ := geo hpre
  rw [fa_nat hpre (by omega)]
  omega

/-- `RSP - c` at a call, as a number. -/
theorem below_r0 (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m) {c : Nat} (hc : c ≤ 4000) :
    (rspOf d - BitVec.ofNat 64 c).toNat = (R0 m).toNat - c ∧
      (W K m).toNat ≤ (rspOf d - BitVec.ofNat 64 c).toNat := by
  obtain ⟨-, h4, -, hw4⟩ := r0_nat hpre
  rw [hsp, toNat_below (by omega)]
  omega

/-- **`hash_from_state(label, 31, iv)` into the frame at 488.** -/
theorem hfs_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m)
    (hdi : reg d .rdi = fa m 488) (hsi : reg d .rsi = labA) (hdx : reg d .rdx = 31#64) (hcx : reg d .rcx = ivA) :
    HashFromState.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 488) (n := 32) (by decide)
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 832) (by decide)
  have hrsp := r0_nat hpre
  have l32 := hpre.lab32 labA (by simp)
  have hF : HashFromState.F d = rspOf d - BitVec.ofNat 64 832 := rfl
  have hD : HashFromState.dataOf d = labA := hsi
  have hS : HashFromState.stOf d = ivA := hcx
  have hO : HashFromState.outOf d = fa m 488 := hdi
  have hL : HashFromState.lenOf d = 31 := by
    unfold HashFromState.lenOf; rw [show d.regs.get64 .rdx = 31#64 from hdx]; rfl
  have mI : (ivA, 200) ∈ roL m := by simp [roL]
  have mL : (labA, 31) ∈ roL m := by simp [roL]
  have mR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have e8 : (rspOf d - BitVec.ofNat 64 832).toNat + 840 ≤ (rspOf m).toNat + 8 := by rw [b0]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp -failIfUnchanged only [hF, hD, hS, hO, hL]
  · exact h.map hpre mL
  · unfold NoWrap; omega
  · omega
  · exact h.map hpre mI
  · exact ro_nw hpre mI
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · rw [hsp]; omega
  · exact (win_part hpre h.win b1 e8).1
  · exact (win_part hpre h.win b1 e8).2
  · rw [hsp]; exact hal
  · exact h.df
  · exact ro_apart hpre mL (by simp) b1 e8
  · exact ro_apart hpre mI (by simp) b1 e8
  · unfold Apart; omega
  · exact h.rcAt hpre
  · exact ro_nw hpre mR
  · exact ro_apart hpre mR (by simp) b1 e8

/-- **`keccak_f` on the frame's 200 bytes at `o`.** -/
theorem kf_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m) {o : Nat}
    (ho : o + 200 ≤ 1000) (hdi : reg d .rdi = fa m o) : Permute.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 200) ho
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 288) (by decide)
  have mR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have hA : KeccakF.a d = fa m o := hdi
  have hG : Permute.G d = rspOf d - BitVec.ofNat 64 288 := rfl
  have e8 : (rspOf d - BitVec.ofNat 64 288).toNat + 296 ≤ (rspOf m).toNat + 8 := by rw [b0]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp -failIfUnchanged only [hA, hG]
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · rw [hsp]; omega
  · exact (win_part hpre h.win b1 e8).1
  · exact (win_part hpre h.win b1 e8).2
  · unfold Apart; omega
  · exact h.rcAt hpre
  · exact ro_nw hpre mR
  · exact ro_apart hpre mR (by simp) f1 f2
  · exact ro_apart hpre mR (by simp) b1 e8

/-- **`memcpy` between two parts of the frame.** -/
theorem mc_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m) {od os n : Nat}
    (hd : od + n ≤ 1000) (hs : os + n ≤ 1000) (hap : od + n ≤ os ∨ os + n ≤ od) (hdi : reg d .rdi = fa m od)
    (hsi : reg d .rsi = fa m os) (hdx : reg d .rdx = BitVec.ofNat 64 n) : Memcpy.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨d0, d1, d2⟩ := fa_win hpre hd
  obtain ⟨s0, s1, s2⟩ := fa_win hpre hs
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 40) (by decide)
  have hD : Memcpy.dst d = fa m od := hdi
  have hS : Memcpy.src d = fa m os := hsi
  have hN : Memcpy.len d = n := by
    unfold Memcpy.len; rw [hdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hZ : Memcpy.zone d = rspOf d - BitVec.ofNat 64 40 := rfl
  have e8 : (rspOf d - BitVec.ofNat 64 40).toNat + 48 ≤ (rspOf m).toNat + 8 := by rw [b0]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp -failIfUnchanged only [hD, hS, hN, hZ]
  · exact (win_part hpre h.win d1 d2).1
  · exact (win_part hpre h.win d1 d2).2
  · exact (win_part hpre h.win s1 s2).1
  · exact (win_part hpre h.win s1 s2).2
  · unfold Apart; omega
  · exact (win_part hpre h.win b1 e8).1
  · exact (win_part hpre h.win b1 e8).2
  · unfold Apart; omega
  · unfold Apart; omega
  · rw [hsp]; exact hal
  · exact h.df

/-- **`g_pow`.** -/
theorem gp_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m) : GPow.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 104) (by decide)
  have mLo : (GPow.loT, 524288) ∈ roL m := by simp [roL]
  have mHi : (GPow.hiT, 524288) ∈ roL m := by simp [roL]
  have mM : (GPow.mT, 8) ∈ roL m := by simp [roL]
  have hF : GPow.F d = rspOf d - BitVec.ofNat 64 104 := rfl
  have e8 : (rspOf d - BitVec.ofNat 64 104).toNat + 112 ≤ (rspOf m).toNat + 8 := by rw [b0]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.glh⟩ <;> simp -failIfUnchanged only [hF]
  · rw [hsp]; omega
  · rw [hsp]; exact hal
  · exact (win_part hpre h.win b1 e8).1
  · exact (win_part hpre h.win b1 e8).2
  · exact h.map hpre mLo
  · exact ro_nw hpre mLo
  · exact h.map hpre mHi
  · exact ro_nw hpre mHi
  · exact h.mAt hpre
  · exact ro_nw hpre mM
  · exact ro_apart hpre mLo (by simp) b1 e8
  · exact ro_apart hpre mHi (by simp) b1 e8
  · exact ro_apart hpre mM (by simp) b1 e8

/-- **`absorb` on the transcript at 488.** -/
theorem ab_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m)
    (hdi : reg d .rdi = fa m 488) {f : Fs} (hf : FsAt m d.dmem f) (hp : f.pend.toNat ≤ 4) : FsAbsorb.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 336) (by decide)
  have mR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have hS : FsAbsorb.selfOf d = fa m 488 := hdi
  have hF : FsAbsorb.F d = rspOf d - BitVec.ofNat 64 336 := rfl
  have e8 : (rspOf d - BitVec.ofNat 64 336).toNat + 344 ≤ (rspOf m).toNat + 8 := by rw [b0]; omega
  have hn : FsAbsorb.nOf d = f.pend.toNat := by unfold FsAbsorb.nOf; rw [hS, ← hf.1]; rfl
  refine ⟨by rw [hS]; exact hf.2, by rw [hn]; omega, ?_, ?_, by rw [hsp]; omega, ?_, ?_, ?_, h.rcAt hpre,
    ro_nw hpre mR, ?_, ?_⟩ <;> (try rw [hS]) <;> (try rw [hF])
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · exact (win_part hpre h.win b1 e8).1
  · exact (win_part hpre h.win b1 e8).2
  · unfold Apart; omega
  · exact ro_apart hpre mR (by simp) f1 f2
  · exact ro_apart hpre mR (by simp) b1 e8

/-- **`absorb`'s step on the transcript at 488.** -/
theorem ab_fs (hpre : Pre K Kc m) {d d' : MachineData} (hsp : rspOf d = R0 m) (hdi : reg d .rdi = fa m 488)
    (hP : FsAbsorb.Pre d) (hq : FsAbsorb.Post d d') {f : Fs} (hf : FsAt m d.dmem f) :
    FsAt m d'.dmem (fsAbsorb f (reg d .rsi) (reg d .rdx) (reg d .rcx)) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
  obtain ⟨b0, b1⟩ := below_r0 hpre hsp (c := 336) (by decide)
  have hS : FsAbsorb.selfOf d = fa m 488 := hdi
  have h1 := ADAbsorb.absorb_fs hP hq
  rw [hS, hf.1] at h1
  refine ⟨h1, ?_⟩
  have hfr := hq.2.2.1
  rw [hS] at hfr
  refine (hfr.word fun i hi hx => ?_).trans hf.2
  have hF : FsAbsorb.F d = rspOf d - BitVec.ofNat 64 336 := rfl
  rw [hF] at hx
  rcases hx with hx | hx
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [inRange_iff (by omega), b0, toNat_add_ofNat _ _ (by omega)] at hx
    omega

end

end

end X86.Pilot.ADCallPre
