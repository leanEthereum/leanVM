module

public import X86.Pilot.LayoutBuildQZero
public import X86.Pilot.AllocZeroed

/-!
# `cpu::layout::build`: `QAllocOk` proved

A nonzero length: `wQ` to `__rust_alloc(8 len, 8)` (libc's nonnull contract), then `wR` to block 13, the null trap
refuted (`allocPath`). `qAllocOk`: `wQ` from block 7, the capacity trap refuted by `Checks.qSz`, a zero length
(`zeroPath`) or the allocation.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildQWalks
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

section
variable [AllocModel] [XHost]

/-- The frame's words from the call on: the caller's, block 7's, `g_powers`' length at 384, the fill value at 432. -/
def L13 (m : MachineData) (G : BitVec 64) : List (Nat × BitVec 64) :=
  ws m ++ L7 m G ++ [(384, BitVec.ofNat 64 (gpn m)), (432, 0#64)]

omit [AllocModel] [XHost] in
theorem l13_off {m : MachineData} {G : BitVec 64} : ∀ p ∈ L13 m G, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [L13, ws, L7, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl) <;> simp

/-- **A nonzero length**: `__rust_alloc`, then `wR` to block 13. -/
theorem allocPath {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D TP m)
    {G : BitVec 64} {st st2 : MachineState} (h7 : At7 D k m G st)
    (hm2 : Match (E7 m st.data (Host.addrOf (k + 60)).toBitVec) wQ.S2 st2.data)
    (hpc2 : Stop.Ok (E7 m st.data (Host.addrOf (k + 60)).toBitVec) k st2 (.call raL 60)) (hz : qn m ≠ 0) :
    Eventually stepX (fun st' => ∃ Q, At13 D k m G Q st') st2 := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk0 := h7.cf.kept
  have hwf := e7_wf h hk0 (Host.addrOf (k + 60)).toBitVec
  ok_split wQ_ok with z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 a_di a_si a_12 a_sp a_13 a_k a392 a440 a_ww a_rg
  have hrg : wQ.S2.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hq := q_eval h h7.kp (Host.addrOf (k + 60)).toBitVec
  have qs := h.ck.qSz
  have hsp2 : rspOf st2.data = R 752 m := (hm2.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hk02 := hm2.kept hwf
  have hk2 : Kept m.dmem st2.data.dmem := hk0.trans hk02
  have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (B0 m) 752) := by
    have h' := hm2.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl (b0n.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  obtain ⟨gV2, kp2, hl2⟩ := memStep h h7.gB h7.gV h7.kp hf2 fun a ha => b0X h ha
  have cf2a := cfW (cf7 h7) hm2 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, L7]) (by decide)
  have w392 := fword hm2 hwf rfl hrg (o := 384) (by decide)
  have w440 := fword hm2 hwf rfl hrg (o := 432) (by decide)
  rw [a392] at w392
  rw [a440] at w440
  have cf2 : CallFrame m (F m) (L13 m G) st2.data := ⟨fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact cf2a.words p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [w392]; exact h7.rbx
      · rw [w440]; rfl, cf2a.df, cf2a.kept⟩
  have hdi : (reg st2.data .rdi).toNat = 8 * qn m := by
    rw [show reg st2.data .rdi = _ from hm2.regs .rdi _ a_di, dS_eval hq (by omega), BitVec.toNat_ofNat]
    omega
  have hal : RustAlloc.alignOf st2.data = 2 ^ (RustAlloc.alignOf st2.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ a_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre (rstk h) hsp2 hk2 (hm2.df.trans h7.cf.df) hal
  refine call_leaf hpc2 hra hpre1 fun st3 hpc3 hsp3 hqq => ?_
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hqq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  unfold RustAlloc.sizeOf at hF hadd hfr
  rw [hdi] at hF hadd hfr
  rw [(rstk h).atCall hsp2] at hfr
  have hQm : ∀ i < 8 * qn m, m.dmem.get? (reg st3.data .rax + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases hmq : m.dmem.get? (reg st3.data .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk2 _ (by rw [hmq]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  have hQ0 : m.dmem.get? (reg st3.data .rax) = none := by
    have := hQm 0 (by omega)
    rwa [BitVec.add_zero] at this
  -- `g_powers`' block through the call.
  have hGQ : 8 * gpn m ≠ 0 → reg st3.data .rax ≠ G ∧ Apart G (8 * gpn m) (reg st3.data .rax) (8 * qn m) := by
    intro hn
    obtain ⟨-, -, gm, gnw, -, gnone⟩ := h7.gB.2 hn
    refine ⟨fun e => ?_, (AllocZeroed.fresh_apart hF (by omega) (gm.of_kept hk02) (by omega) gnw).symm⟩
    have g0 := (gm.of_kept hk02) 0 (by omega)
    have q0 := hF.2.1 0 (by omega)
    rw [e] at q0
    rw [q0] at g0
    exact absurd g0 (by decide)
  have gV3 : GpAt m st3.data.dmem G := fun i hi => by
    have hn : 8 * gpn m ≠ 0 := by omega
    obtain ⟨-, -, gm, gnw, gg, gnone⟩ := h7.gB.2 hn
    rw [hfr.word fun j hj hx => ?_]
    · exact gV2 i hi
    · have hjj : 8 * i + j < 8 * gpn m := by omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF ((gm.of_kept hk02) _ hjj) hx
      · exact not_inRange_of_apart gg gnw base_nw hjj hx
      · have hm' := mapAt (h.wMap.mono (by omega)) (wrW h hx)
        rw [gnone _ hjj] at hm'
        exact absurd hm' (by decide)
  have kp3 : Keep D m st3.data.dmem := by
    refine ⟨(kp2.fr.trans hfr).mono fun a ha => ha.elim id fun hx => ?_, fun q hq => ?_⟩
    · rcases hx with hx | hx | hx
      · refine .inr (.inr ?_)
        rw [inR_eq (p := reg st3.data .rax) (a := a)]
        exact hQm _ hx
      · exact .inr (.inl hx)
      · exact .inl (wrW h hx)
    · have hne : q ≠ reg st3.data .rax := by
        rintro rfl
        rw [hQ0] at hq
        exact absurd hq (by decide)
      exact (hadd.2 q hne).trans (kp2.lv q hq)
  have cf3 : CallFrame m (F m) (L13 m G) st3.data := cf2.call hsv hfr fun p hp i hi hx => by
    obtain ⟨hs, hg, hw⟩ := frameByteR h (l13_off p hp) hi
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hk2 _ hs) hx
    · exact hg hx
    · exact hw hx
  have hk3 : Kept m.dmem st3.data.dmem := cf3.kept
  have hwf3 : (Env.ofMachine st3.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk3, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hd3 : rspOf st3.data = B0 m + BitVec.ofNat 64 8 := hsp3.trans (by rw [hsp2]; rfl)
  have hm3 : Match (Env.ofMachine st3.data [(B0 m, 760)] (fun _ => 0) 0) SR st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hd3.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wR_ok with r_bp r_sp r_k r240 r_ww r_rg
  have hcs : ∀ q, calleeSaved q = true → reg st3.data q = reg st2.data q := hsv.1
  refine walk_then hp wR hwf3 (by walk_ret) hpc3 hm3
    ⟨fun st4 ⟨hm4, _, hpc4⟩ => .done _ ⟨reg st3.data .rax, ?_⟩, fun st4 ⟨_, hc4, _⟩ => ?_, trivial⟩
  · have hrg4 : wR.S0.regions[0]? = some 760 := by rw [r_rg]; rfl
    have hf4 : SameOutside st3.data.dmem st4.data.dmem (InRange (B0 m) 752) := by
      have h' := hm4.sameOutside_range hwf3 r_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hl3 : 8 * gpn m ≠ 0 → live st3.data.dmem G = live st.data.dmem G := fun hn =>
      (hadd.2 G (hGQ hn).1.symm).trans (hl2 G)
    have gB3 : Own m st3.data.dmem G (8 * gpn m) := h7.gB.keep hl3 (hk02.trans hsv.2.1)
    obtain ⟨gV4, kp4, hl4⟩ := memStep h gB3 gV3 kp3 hf4 fun a ha => b0X h ha
    have hk34 := hm4.kept hwf3
    have cf4 := cfW cf3 hm4 hwf3 r_ww rfl (by simp [wordsAvoid, sh, L13, ws, L7]) (by decide)
    have w240 := fword hm4 hwf3 rfl hrg4 (o := 232) (by decide)
    rw [r240] at w240
    have k4 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st4.data q = reg st3.data q :=
      fun q hq => keepR' hm4 r_k hq
    have k2 : ∀ q ∈ [Reg64.rbx, .r14, .r15], reg st2.data q = reg st.data q := fun q hq => keepR' hm2 a_k hq
    have hw4 : ∀ p ∈ L13 m G, word st4.data.dmem (F m + BitVec.ofNat 64 p.1) = p.2 := cf4.words
    refine ⟨hpc4, (hm4.regs .rsp _ r_sp).trans ((eval_ptr rfl 8).trans (fB hN)), hm4.regs .rbp _ r_bp,
      (k4 .r12 (by simp)).trans ((hcs .r12 rfl).trans ((hm2.regs .r12 _ a_12).trans hq)),
      (k4 .r13 (by simp)).trans ((hcs .r13 rfl).trans ((hm2.regs .r13 _ a_13).trans (ptr0 rfl))),
      (k4 .r14 (by simp)).trans ((hcs .r14 rfl).trans ((k2 .r14 (by simp)).trans h7.r14)),
      (k4 .r15 (by simp)).trans ((hcs .r15 rfl).trans ((k2 .r15 (by simp)).trans h7.r15)),
      ⟨fun p hp => hw4 p (by simp only [L13, List.mem_append]; exact .inl (.inl hp)), cf4.df, cf4.kept⟩,
      fun p hp => ?_, gB3.keep (fun _ => hl4 G) hk34, gV4,
      ⟨fun h0' => absurd h0' (by omega), fun _ => ⟨h0, (hl4 _).trans hadd.1, hF.2.2.1.of_kept hk34, hF.1,
        hF.2.2.2, hQm⟩⟩, List.pairwise_pair.mpr fun hg _ => (hGQ hg).2, kp4, fun q hq => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hw4 _ (by simp [L13, L7])
      · rw [w240]
        exact (hcs .r12 rfl).trans ((hm2.regs .r12 _ a_12).trans hq)
      · exact hw4 _ (by simp [L13, L7])
      · exact hw4 _ (by simp [L13, L7])
      · exact hw4 _ (by simp [L13])
      · exact hw4 _ (by simp [L13])
      · exact hw4 _ (by simp [L13, L7])
    · rw [hl4 q] at hq
      by_cases hqQ : q = reg st3.data .rax
      · simp [hqQ]
      · rw [hadd.2 q hqQ, hl2 q] at hq
        have := h7.lv q hq
        simp only [List.mem_singleton] at this
        simp [this]
  · exfalso
    have h1 : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval
      (Env.ofMachine st3.data [(B0 m, 760)] (fun _ => 0) 0) = false := hc4.1
    simp only [SBool.eval, Sym.eval, andz, Bool.not_eq_false', beq_iff_eq] at h1
    exact h0 h1

/-- **`QAllocOk`**: from block 7 to block 13. -/
theorem qAllocOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : QAllocOk D TP k := by
  intro m G st h h7
  have hwf := e7_wf h h7.cf.kept (Host.addrOf (k + 60)).toBitVec
  have hq := q_eval h h7.kp (Host.addrOf (k + 60)).toBitVec
  have qs := h.ck.qSz
  refine walk_then hp wQ hwf (by walk_ret) h7.pc (hm7 h h7 _)
    ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ⟨8#64, zeroPath h h7 hm1 hpc1 ?_⟩,
      fun st2 ⟨hm2, hc, hpc2⟩ => allocPath hp hra h h7 hm2 hpc2 ?_, trivial⟩
  · exfalso
    have h1 : capC.eval (E7 m st.data (Host.addrOf (k + 60)).toBitVec) = true := hc.1
    rw [capC_false hq (by omega) h7.rbp] at h1
    exact absurd h1 (by decide)
  · have h1 : zC.eval (E7 m st.data (Host.addrOf (k + 60)).toBitVec) = true := hc.1
    rw [zC_eval hq (by omega)] at h1
    exact of_decide_eq_true h1
  · have h1 : zC.eval (E7 m st.data (Host.addrOf (k + 60)).toBitVec) = false := hc.1
    rw [zC_eval hq (by omega)] at h1
    exact of_decide_eq_false h1

end

end

end X86.Pilot.LayoutBuild
