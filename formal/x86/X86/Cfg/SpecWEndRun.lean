module

public import X86.Cfg.SpecWLeaf
public import X86.Cfg.Tac2
public import X86.Pilot.EndRun

/-!
# `end_run`, every step's writes confined

The pilot's steps and contract over `wstep (Wt m)`, `Wt m` the runs and the stack below the return address (its
postcondition's frame): the frame (`covG`), the saves (`covSA`), run `r` (`covR`); `mul_unreduced`'s accumulator in
the frame (`inG`).
-/

@[expose] public section

namespace X86.Pilot.EndRun

open X86.Sym X86.Code.F.End_run_6e55a72e

theorem wE_w : allWithin (run code jumps [12] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [19] 12 SP) [(0, 0, 512)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [19, 25, 71] 19 SO) [(0, 0, 512), (1, 0, 3136)] = true := by decide +kernel
theorem wI_w : ∀ k < 8, allWithin (wI k) [(0, 0, 512)] = true := by decide +kernel
theorem wR_w : ∀ k < 8, allWithin (wR k) [(1, 0, 3136)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 71 SX) [(0, 0, 48)] = true := by decide +kernel

/-- Two ranges' writes, each region's cover. -/
theorem cov2 {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv) {r lo hi lo' hi' : Nat}
    (h : allWithin o [(0, lo, hi), (r, lo', hi')] = true) {b0 b1 : BitVec 64} {sz0 sz1 : Nat}
    (hb0 : env.regions[0]? = some (b0, sz0)) (hb1 : env.regions[r]? = some (b1, sz1)) {W : BitVec 64 → Prop}
    (hW0 : ∀ a : BitVec 64, b0.toNat + lo ≤ a.toNat → a.toNat < b0.toNat + hi → W a)
    (hW1 : ∀ a : BitVec 64, b1.toNat + lo' ≤ a.toNat → a.toNat < b1.toNat + hi' → W a) :
    AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv :=
  allWithin_cov hw h fun p hp b sz hb a h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hb0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW0 a h1 h2
    · rw [hb1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW1 a h1 h2

/-- What every step may write: the runs and the stack below the return address. -/
def Wt (m : MachineData) (q : BitVec 64) : Prop := InRange (Pof m) (3136 * nOf m) q ∨ InRange (T m) 608 q

theorem covG {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 512) : Wt m a := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  exact .inr (inRange_of_nat (x := T m) (n := 608) (by omega_only [k0]) (by omega_only [hg, ht, hl, h1])
      (by omega_only [hg, ht, hl, h2]))

theorem covSA {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (SA m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (SA m).toNat + 48) : Wt m a := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  exact .inr (inRange_of_nat (x := T m) (n := 608) (by omega_only [k0]) (by omega_only [hsa, ht, hl, h1])
      (by omega_only [hsa, ht, hl, h2]))

theorem covR {m : MachineData} (hpre : Pre m) {r : Nat} (hr : r < nOf m) (a : BitVec 64)
    (h1 : (R m r).toNat + 0 ≤ a.toNat) (h2 : a.toNat < (R m r).toNat + 3136) : Wt m a := by
  have hR := r_nat hpre hr
  have p0 := hpre.pNw
  unfold NoWrap at p0
  exact .inl (inRange_of_nat p0 (by omega_only [hR, h1]) (by omega_only [hR, h2, hr]))

/-- A range of the frame. -/
theorem inG {m : MachineData} (hpre : Pre m) {o n : Nat} (hon : o + n ≤ 512) {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 o) n q) : Wt m q := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  have hgn : NoWrap (G m) 512 := by unfold NoWrap; omega_only [hg, ht, hl, k0]
  have h' := h.widen0 hon hgn
  rw [inRange_iff hgn] at h'
  exact covG hpre q (by omega_only [h']) (by omega_only [h'])

end X86.Pilot.EndRun

namespace X86.Pilot.EndRun

open X86.Sym X86.Code.F.End_run_6e55a72e
open X86.Pilot.MulUnreduced (kar)

section
variable [XHostV]

/-- **A run's head**: its tag tested; a fold-less run done and the next head or the exit, or the first turn. -/
theorem oturnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hH : OH k m r st) :
    Eventually (wstep (Wt m)) (fun st' => EX k m st' ∨ OH k m (r + 1) st' ∨ IH k m r 0 st') st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hr := hH.lt
  have hR := r_nat hpre hr
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0 p0
  unfold Apart at pK
  have hE := runEnv hpre hr hH.fix.kept 0
  have hm := match_EO hpre hr 0 hH.rsp hH.rbx hH.r13 hH.r14 hH.r15
  have hok := wO_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hend0, hww0⟩, hbx1⟩, h131⟩, h121⟩, hspl1⟩, hww1⟩, hkeep1⟩ := hok
  have hbyte : st.data.dmem.get? (R m r) = m.dmem.get? (R m r) := hH.frame _ fun h => by omega
  have hwm : ∀ o, 1056 ≤ o → o + 8 ≤ 3136 → word st.data.dmem (R m r + BitVec.ofNat 64 o) =
      word m.dmem (R m r + BitVec.ofNat 64 o) := fun o h1 h2 => hH.frame.word fun i hi h => by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hfr : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
      ((R m r).toNat + 1056 ≤ p.toNat ∧ p.toNat < (R m r).toNat + 3104) ∨
      ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608)) :=
    hH.frame.mono fun p h => h.elim .inl fun h => .inr (.inr h)
  -- A fold-less run: its sums kept.
  have zero : ∀ (st' : MachineState), Match (EO m st.data r 0) wO.S0 st'.data →
      byteAt m.dmem (R m r) = 0 → ∀ k < 8, ∀ e < 8, ∀ c < 2, ∀ q < 2,
      word st'.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
        sigW m r k (offE e c q) ^^^ (if byteAt m.dmem (R m r) = 0 then 0 else prodW m r k e c q) := by
    intro st' hm' h0 k hk e he c hc q hq
    have hoff : offE e c q + 8 ≤ 256 := by unfold offE; omega
    have hf := frO hm' hE.wf hww0
    rw [hf.word fun i hi h => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨p, hp, hq⟩ := h
      rcases hp with rfl | rfl <;> simp only at hq <;> omega,
      hwm _ (by omega) (by omega), h0]
    exact BitVec.xor_zero.symm
  refine walk_thenW hp wO hE.wf (by walk_ret)
    (cov2 wO wO_w (b1 := R m r) rfl rfl (covG hpre) (covR hpre hr)) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have h0 := (tag_iff hbyte _ hc.2.1).mp rfl
    have h := run_end (b := true) hpre hr hE hm' hH.fix hend0 hww0 (by simp) hfr hH.done (zero st' hm' h0) hc.1 hpc'
    simp only [↓reduceIte] at h
    exact .inr (.inl h)
  · have h0 := (tag_iff hbyte _ hc.2.1).mp rfl
    have h := run_end (b := false) hpre hr hE hm' hH.fix hend0 hww0 (by simp) hfr hH.done (zero st' hm' h0) hc.1 hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inl h
  · have h0 : byteAt m.dmem (R m r) ≠ 0 := fun h => absurd ((tag_iff hbyte _ hc.1).mpr h) (by decide)
    simp only [keepO, Bool.and_eq_true, beq_iff_eq] at hkeep1 hbx1 h131 h121
    obtain ⟨⟨⟨⟨h14, h15⟩, hsp⟩, hbp⟩, hrg⟩ := hkeep1
    have hf := frO hm' hE.wf hww1
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 64, 96)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) → (G m).toNat + 64 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96 := by
      rintro p ⟨q, hq, h⟩
      simp only [List.mem_singleton] at hq
      subst hq
      simp only at h
      omega
    refine ⟨hpc', hr, by decide, h0, (hm'.regs .rbx _ hbx1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .r13 _ h131).trans (eval_ptr rfl 32), (hm'.regs .r14 _ h14).trans (eval_ptr rfl 224),
      (hm'.regs .r15 _ h15).trans (eval_ptr rfl 96), (hm'.regs .r12 _ h121).trans rfl,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hH.fix hf (fun p hp => by have := hX p hp; unfold Avoid; omega) ((hm'.regs .rbp _ hbp).trans rfl)
        hm'.df (hm'.kept hE.wf),
      (hH.frame.trans hf).mono fun p h => ?_,
      done_keep hpre (by omega) hH.done hf (fun p hp => by have := hX p hp; omega), fun j hj => ?_,
      fun k' hk' => absurd hk' (by omega)⟩
    · rcases h with h | h
      · exact h.elim .inl fun h => .inr (.inr h)
      · have := hX p h; exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [hm'.word hE.wf (r := 0) (o := 64 + 8 * j) (sz := 512) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hspl1 j (List.mem_range.mpr hj)), splS_eval _ hj,
        hE.ld1 _ (by omega), hwm _ (by omega) (by omega)]
      rfl

/-- **A turn's call**: the splat copied, `mul_unreduced` of fold `k` and it. -/
theorem icallW {k0 : Nat} (hp : Placed code k0) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {r k : Nat} (st : MachineState) (hH : IH k0 m r k st) :
    Eventually (wstep (Wt m)) (AtR k0 m r k) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hr := hH.lt
  have hk := hH.k8
  have hR := r_nat hpre hr
  have k0' := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  have pa := hpre.pAl
  unfold NoWrap at k0' p0
  unfold Apart at pK
  have hE := runEnv hpre hr hH.fix.kept (Host.addrOf (k0 + 36)).toBitVec
  have hm := match_EI hpre hr (Host.addrOf (k0 + 36)).toBitVec hH.rsp hH.rbx hH.r13 hH.r14 hH.r15 hH.r12
  have hok := i_ok k hk
  unfold iOk at hok
  split at hok
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hbx⟩, h13⟩, h14⟩, h15⟩, h12⟩, hbp⟩, hcp⟩, hww⟩, hrg⟩ := hok
    refine walk_thenW hp hlf hE.wf ⟨show Stop.RetOk _ k0 lf.stop by rw [hstop]; rfl, trivial⟩ (allWithin_box hlf (wI_w
        k hk) (r := 0) (lo := 0) (hi := 512) rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    rw [hstop] at hpc1
    have hf1 := frO hm1 hE.wf hww
    have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 24, 32), (0, 96, 224)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) →
        ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 224) := by
      rintro p ⟨q, hq, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at h <;> omega
    have hk1 : Kept m.dmem st1.data.dmem := hH.fix.kept.trans (hm1.kept hE.wf)
    have hs1 : MulUnreduced.selfOf st1.data = R m r + BitVec.ofNat 64 (32 + 128 * k) := (hm1.regs .rsi _ hsi).trans
      (eval_ptr rfl _)
    have hr1 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 96 := (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 96)
    have ho1 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 224 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 224)
    have hk1' : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
    have gs := g_add hpre (o := 96) (by decide)
    have go := g_add hpre (o := 224) (by decide)
    have gk := g_add hpre (o := 24) (by decide)
    have rs := r_add hpre hr (o := 32 + 128 * k) (by omega)
    have hmT : ∀ o n', o + n' ≤ 512 → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n' := fun o n' h =>
      (mapped_sub hpre.kMap hpre.kNw (by rw [g_add hpre (by omega)]; omega)
        (by rw [g_add hpre (by omega)]; omega)).of_kept hk1
    have hpreM : MulUnreduced.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs1]; exact (mapped_sub hpre.pMap hpre.pNw (by omega) (by omega)).of_kept hk1
      · rw [hs1]; unfold NoWrap; omega
      · rw [hr1]; exact hmT 96 128 (by decide)
      · rw [hr1]; unfold NoWrap; omega
      · rw [ho1]; exact hmT 224 256 (by decide)
      · rw [ho1]; unfold NoWrap; omega
      · rw [hk1']; exact hmT 24 8 (by decide)
      · rw [hk1']; unfold NoWrap; omega
      · rw [hs1, rs, hR]; omega
      · rw [hr1, gs, hg]; omega
      · rw [ho1, go, hg]; omega
      · rw [hs1, hr1]; unfold Apart; omega
      · rw [hs1, ho1]; unfold Apart; omega
      · rw [hs1, hk1']; unfold Apart; omega
      · rw [hr1, ho1]; unfold Apart; omega
      · rw [hr1, hk1']; unfold Apart; omega
      · rw [ho1, hk1']; unfold Apart; omega
    refine call_leafW hpc1 hmul hpreM
      (fun q hq => inG hpre (o := 224) (n := 256) (by decide) (by unfold MulUnreduced.Wt at hq; rwa [ho1] at hq)) fun
          st2 hpc2 hsp2 hQ => .done _ ?_
    obtain ⟨hout, hfQ, hsvQ⟩ := hQ
    rw [ho1] at hfQ
    have hfQ' : SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + 224 ≤ p.toNat ∧
        p.toNat < (G m).toNat + 480) :=
      hfQ.mono fun p h => by
        rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 224) 256 by unfold NoWrap; omega), go] at h
        exact ⟨h.1, by omega⟩
    have hf12 := hf1.trans hfQ'
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 24, 32), (0, 96, 224)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) ∨ ((G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480) →
        ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480) := by
      rintro p (h | h)
      · have := hX1 p h; omega
      · exact .inr ⟨by omega, h.2⟩
    have hwr : ∀ o, o + 8 ≤ 3136 → word st2.data.dmem (R m r + BitVec.ofNat 64 o) =
        word st.data.dmem (R m r + BitVec.ofNat 64 o) := fun o ho => hf12.word fun i hi h => by
      have := hX _ h
      clear h
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    have hwm : ∀ o, o + 8 ≤ 3136 → (o + 8 ≤ 1056 ∨ 1056 + 256 * k ≤ o) →
        word st.data.dmem (R m r + BitVec.ofNat 64 o) = word m.dmem (R m r + BitVec.ofNat 64 o) :=
      fun o ho h2 => hH.frame.word fun i hi h => by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
        omega
    have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
    refine ⟨hpc2, hr, hk, hH.tag, (hcs .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans
        ((eval_ptr rfl 0).trans (BitVec.add_zero _))), (hcs .r13 rfl).trans ((hm1.regs .r13 _ h13).trans
            (eval_ptr rfl 32)),
      (hcs .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 224)),
      (hcs .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (eval_ptr rfl 96)),
      (hcs .r12 rfl).trans ((hm1.regs .r12 _ h12).trans rfl),
      hsp2.trans (by rw [hk1', BitVec.add_assoc]; rfl),
      fix_keep hpre hH.fix hf12 (fun p hp => by have := hX p hp; clear hp; unfold Avoid; omega)
        ((hcs .rbp rfl).trans ((hm1.regs .rbp _ hbp).trans rfl)) (hsvQ.2.2.trans hm1.df) ((hm1.kept
            hE.wf).trans hsvQ.2.1),
      (hH.frame.trans hf12).mono fun p h => ?_,
      done_keep hpre (by omega) hH.done hf12 (fun p hp => by have := hX p hp; clear hp; omega), fun j hj => ?_,
      fun k' hk' e he c hc q hq => ?_, fun e he c hc q hq => ?_⟩
    · rcases h with h | h
      · exact h
      · have := hX p h; clear h; exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [hf12.word fun i hi h => by
        have := hX _ h
        clear h
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
        omega]
      exact hH.spl j hj
    · rw [hwr _ (by unfold offE; omega)]
      exact hH.sig k' hk' e he c hc q hq
    · have h0 := hout e he c hc q hq
      rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
      rw [show 224 + offE e c q = 224 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h0]
      have hA : ∀ h < 2, MulUnreduced.aW st1.data e h = foldW m r k e h := fun h hh => by
        unfold MulUnreduced.aW foldW
        rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 32 + 128 * k + (16 * e + 8 * h) = 32 + 128 * k + 16 * e + 8 * h by omega]
        rw [hf1.word fun i hi h' => by
          have := hX1 _ h'
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _
              (by omega)] at this
          omega, hwm _ (by omega) (.inl (by omega))]
      have hB : ∀ h < 2, MulUnreduced.bW st1.data e h = massW m r h := fun h hh => by
        unfold MulUnreduced.bW
        rw [hr1, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 96 + (16 * e + 8 * h) = 96 + 8 * (2 * e + h) by omega,
          hm1.word hE.wf (r := 0) (o := 96 + 8 * (2 * e + h)) (sz := 512) (by rw [hrg]; rfl) rfl (by omega),
          beq_iff_eq.mp (List.all_eq_true.mp hcp (2 * e + h) (List.mem_range.mpr (by omega))),
          hE.ld0 _ (by omega), hH.spl _ (by omega), show (2 * e + h) % 4 % 2 = h by omega]
      unfold prodW
      rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
  next => exact absurd hok Bool.false_ne_true

/-- **A turn's end**: the product XORed into accumulator `k`; the next turn, or the run's end. -/
theorem ibackW {k0 : Nat} (hp : Placed code k0) {m : MachineData} (hpre : Pre m) {r k : Nat} (st : MachineState)
    (hA : AtR k0 m r k st) :
    Eventually (wstep (Wt m)) (fun st' => IH k0 m r (k + 1) st' ∨ OH k0 m (r + 1) st' ∨ EX k0 m st') st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hr := hA.lt
  have hk := hA.k8
  have hR := r_nat hpre hr
  have k0' := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0' p0
  unfold Apart at pK
  have hE := runEnv hpre hr hA.fix.kept 0
  have hm := match_EI hpre hr 0 hA.rsp hA.rbx hA.r13 hA.r14 hA.r15 hA.r12
  have hsm : ∀ o, o + 8 ≤ 256 → word st.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + o)) =
      word m.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + o)) := fun o ho => hA.frame.word fun i hi h => by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  -- Accumulator `k`'s new words.
  have hnew : ∀ (S : SState) (st' : MachineState), Match (EO m st.data r 0) S st'.data → sigOk k S = true →
      S.regions = [512, 3136] → ∀ e < 8, ∀ c < 2, ∀ q < 2,
      word st'.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
        sigW m r k (offE e c q) ^^^ prodW m r k e c q := by
    intro S st' hm' hs hrg e he c hc q hq
    have h8 : offE e c q = 8 * (offE e c q / 8) := by unfold offE; omega
    have hj : offE e c q / 8 < 32 := by unfold offE; omega
    rw [hm'.word hE.wf (r := 1) (o := 1056 + 256 * k + offE e c q) (sz := 3136) (by rw [hrg]; rfl) rfl
      (by unfold offE; omega), h8,
      beq_iff_eq.mp (List.all_eq_true.mp hs _ (List.mem_range.mpr hj))]
    show BinOp.apply .xor .W64 ((Sym.load 0 (224 + 8 * (offE e c q / 8)) 8).eval (EO m st.data r 0))
      ((Sym.load 1 (1056 + 256 * k + 8 * (offE e c q / 8)) 8).eval (EO m st.data r 0)) = _
    rw [hE.ld0 _ (by omega), hE.ld1 _ (by omega), ← h8, hA.out e he c hc q hq, hsm _ (by unfold offE; omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.xor_comm _ _
  have hfr : SameOutside m.dmem st.data.dmem (fun p => ((Pof m).toNat ≤ p.toNat ∧ p.toNat < (Pof m).toNat + 3136 * r) ∨
      ((R m r).toNat + 1056 ≤ p.toNat ∧ p.toNat < (R m r).toNat + 3104) ∨
      ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 608)) :=
    hA.frame.mono fun p h => by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by omega⟩)
      · exact .inr (.inr h)
  have hok := r_ok k hk
  unfold rOk at hok
  split at hok
  next lf hlf =>
    simp only [keepO, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hk7, hstop⟩, h12⟩, hbx⟩, h13⟩, hsg⟩, hww⟩, ⟨⟨⟨⟨h14, h15⟩, hsp⟩, hbp⟩, hrg⟩⟩ := hok
    refine walk_thenW hp hlf hE.wf ⟨show Stop.RetOk _ k0 lf.stop by rw [hstop]; trivial, trivial⟩ (allWithin_box hlf
        (wR_w k hk) (r := 1) (lo := 0) (hi := 3136) rfl (by decide)
      (covR hpre hr)) hA.pc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ?_), trivial⟩
    rw [hstop] at hpc'
    have hf := frO hm' hE.wf hww
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(1, 1056 + 256 * k, 1312 + 256 * k)], (q.1 = 0 ∧ (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ (q.1 = 1 ∧ (R m r).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (R m r).toNat + q.2.2)) →
        (R m r).toNat + 1056 + 256 * k ≤ p.toNat ∧ p.toNat < (R m r).toNat + 1312 + 256 * k := by
      rintro p ⟨q, hq, h⟩
      simp only [List.mem_singleton] at hq
      subst hq
      simp only at h
      omega
    refine ⟨hpc', hr, by omega, hA.tag, (hm'.regs .rbx _ hbx).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .r13 _ h13).trans (eval_ptr rfl 32), (hm'.regs .r14 _ h14).trans (eval_ptr rfl 224),
      (hm'.regs .r15 _ h15).trans (eval_ptr rfl 96), (hm'.regs .r12 _ h12).trans rfl,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hA.fix hf (fun p hp => by have := hX p hp; clear hp; unfold Avoid; omega)
        ((hm'.regs .rbp _ hbp).trans rfl) hm'.df (hm'.kept hE.wf),
      (hA.frame.trans hf).mono fun p h => ?_,
      done_keep hpre (by omega) hA.done hf (fun p hp => by have := hX p hp; clear hp; omega), fun j hj => ?_,
      fun k' hk' e he c hc q hq => ?_⟩
    · rcases h with (h | h | h) | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by omega⟩)
      · exact .inr (.inr h)
      · have := hX p h; clear h; exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [hf.word fun i hi h => by
        have := hX _ h
        clear h
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
        omega]
      exact hA.spl j hj
    · have hoff : offE e c q + 8 ≤ 256 := by unfold offE; omega
      rcases Nat.lt_or_ge k' k with h | h
      · rw [hf.word fun i hi h' => by
          have := hX _ h'
          clear h'
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
            at this
          omega]
        exact hA.sig k' h e he c hc q hq
      · obtain rfl : k' = k := by omega
        exact hnew _ st' hm' hsg hrg e he c hc q hq
  next l0 l1 hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk7, hs0⟩, hs1⟩, hcd0⟩, hcd1⟩, he0⟩, he1⟩, hg0⟩, hg1⟩, hw0⟩, hw1⟩ := hok
    obtain rfl : k = 7 := hk7
    have hlim : ∀ p ∈ [(1, 0, 1), (1, 3104, 3120), (1, 2848, 3104)], p.1 = 1 ∧ p.2.2 ≤ 3136 := by decide
    -- The sums of a fold's run, after the last turn.
    have hsig : ∀ (S : SState) (st' : MachineState), Match (EO m st.data r 0) S st'.data → sigOk 7 S = true →
        writesWithin S [(1, 0, 1), (1, 3104, 3120), (1, 2848, 3104)] = true → S.regions = [512, 3136] →
        ∀ k < 8, ∀ e < 8, ∀ c < 2, ∀ q < 2, word st'.data.dmem (R m r + BitVec.ofNat 64 (1056 + 256 * k + offE e c q)) =
          sigW m r k (offE e c q) ^^^ (if byteAt m.dmem (R m r) = 0 then 0 else prodW m r k e c q) := by
      intro S st' hm' hs hw hrg k' hk' e he c hc q hq
      simp only [hA.tag, ↓reduceIte]
      rcases Nat.lt_or_ge k' 7 with h | h
      · have hf := frO hm' hE.wf hw
        rw [hf.word fun i hi h' => by
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by unfold offE; omega)]; unfold offE; omega),
            toNat_add_ofNat _ _ (by unfold offE; omega)] at h'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          obtain ⟨p, hp, hq'⟩ := h'
          unfold offE at hq'
          rcases hp with rfl | rfl | rfl <;> simp only at hq' <;> omega]
        exact hA.sig k' h e he c hc q hq
      · obtain rfl : k' = 7 := by omega
        exact hnew S st' hm' hs hrg e he c hc q hq
    have hreg : ∀ S : SState, endOk S = true → S.regions = [512, 3136] := fun S h => by
      simp only [endOk, keepO, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.2
    refine walk_casesW hp hlf hE.wf (fun lf hlf' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf'
      rcases hlf' with rfl | rfl
      · rw [hs0]; trivial
      · rw [hs1]; trivial) (fun lf hl => mem_of_allOf (allWithin_box hlf (wR_w 7 (by decide)) (r := 1) (lo := 0)
        (hi := 3136) rfl (by decide) (covR hpre hr)) hl) hA.pc hm fun lf hlf' st' ⟨hm', hc, hpc'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf'
    rcases hlf' with rfl | rfl
    · rw [hs0] at hpc'
      rw [hcd0] at hc
      have h := run_end (b := true) hpre hr hE hm' hA.fix he0 hw0 hlim hfr hA.done
        (hsig _ st' hm' hg0 hw0 (hreg _ he0)) hc.1 hpc'
      simp only [↓reduceIte] at h
      exact .done _ (.inr (.inl h))
    · rw [hs1] at hpc'
      rw [hcd1] at hc
      have h := run_end (b := false) hpre hr hE hm' hA.fix he1 hw1 hlim hfr hA.done
        (hsig _ st' hm' hg1 hw1 (hreg _ he1)) hc.1 hpc'
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .done _ (.inr (.inr h))
  next => exact absurd hok Bool.false_ne_true

/-- **The exit**: the saves popped, the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have hl := hpre.kLo
  unfold NoWrap at k0 p0
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hpo hmem
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_box wX wX_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩
        => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨exit_ret rfl hmS (by decide) hX.fix.ret hpc',
    exit_rsp hm' rfl hsp (by rw [← sa48 m, BitVec.add_assoc]; rfl),
    ⟨fun r hr => hd ▸ hX.done r hr, hd ▸ hX.frame.mono fun p h => ?_, exit_saved hm' rfl hmS hpo (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hX.fix.kept,
      hm'.df.trans hX.fix.df⟩⟩
  · rcases h with h | h
    · exact .inl ((inRange_iff (show NoWrap (Pof m) (3136 * nOf m) by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)
    · exact .inr ((inRange_iff (show NoWrap (T m) 608 by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hX.fix.sv 0 (by decide)⟩
    · exact ⟨by decide, hX.fix.sv 1 (by decide)⟩
    · exact ⟨by decide, hX.fix.sv 2 (by decide)⟩
    · exact ⟨by decide, hX.fix.sv 3 (by decide)⟩
    · exact ⟨by decide, hX.fix.sv 4 (by decide)⟩
    · exact ⟨by decide, hX.fix.sv 5 (by decide)⟩

/-- **The entry**: no runs and the return, or the prologue and the first run's head. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ OH k m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have p0 := hpre.pNw
  have pK := hpre.pK
  have hl := hpre.kLo
  unfold NoWrap at k0 p0
  unfold Apart at pK
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hm0⟩, hsp1⟩, hbp1⟩, hdi1⟩, hsi1⟩, hsv1⟩, hww1⟩, hrg1⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word m.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = b →
      (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq]
    unfold nOf
    constructor
    · intro h; rw [show E.regs .rsi = m.regs.get64 .rsi from rfl] at h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [show E.regs .rsi = m.regs.get64 .rsi from rfl, h]; rfl)
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩
        => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- No runs.
    have h0 := (hz _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    refine ⟨by rw [hpc0, hld 48 (by decide), sa48]; rfl, ?_, fun r hr => absurd hr (by omega),
      fun p _ => by rw [hd], hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩
    rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · -- The prologue.
    have hn0 : nOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have hf1 := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf1
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1' : rspOf st1.data = G m + BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
      show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E) (BitVec.ofNat 64 18446744073709551584))
        (BitVec.ofNat 64 480) = _
      rw [show (Sym.ptr 0 0).eval E = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, and_m32, g_add hpre (by decide), hg, hsa, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    have hmG : Mapped st1.data.dmem (G m) 512 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk1
    have hnG : NoWrap (G m) 512 := by unfold NoWrap; omega
    let EP := Env.ofMachine st1.data [(G m, 512)] (fun _ => 0) 0
    have hwf2 : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm2 : Match EP SP st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp1'.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    have hok := wP_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbx2, h132⟩, h142⟩, h152⟩, hsp2⟩, hbp2⟩, hend2⟩, hww2⟩, hrg2⟩ := hok
    refine walk_thenW hp wP hwf2 (by walk_ret)
      (allWithin_box wP wP_w (r := 0) (lo := 0) (hi := 512) rfl (by decide) (covG hpre)) hpc1 hm2 ⟨fun st2 ⟨hm2', _,
          hpc2⟩ => .done _ (.inr ?_), trivial⟩
    have hf2 := hm2'.sameOutside_range hwf2 hww2 (r := 0) (sz := 512) (lo := 56) (hi := 64) rfl (hnG.mono (by decide))
      (by decide)
    have hdi : st1.data.regs.get64 .rdi = Pof m := hm1.regs .rdi _ hdi1
    have hsi : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
    have hgs : (G m + BitVec.ofNat 64 56).toNat = (G m).toNat + 56 := g_add hpre (by decide)
    have hsv : ∀ o, o + 8 ≤ 56 → word st2.data.dmem (SA m + BitVec.ofNat 64 o) =
        word st1.data.dmem (SA m + BitVec.ofNat 64 o) := fun o ho => hf2.word fun i hi h => by
      rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 56) (64 - 56) by unfold NoWrap; omega), hgs,
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
    have hR0 : R m 0 = Pof m := by unfold R; rw [Nat.mul_zero, BitVec.add_zero]
    refine ⟨hpc2, by omega, (hm2'.regs .rbx _ hbx2).trans (hdi.trans hR0.symm), ?_,
      (hm2'.regs .r14 _ h142).trans (eval_ptr rfl 224), (hm2'.regs .r15 _ h152).trans (eval_ptr rfl 96),
      (hm2'.regs .rsp _ hsp2).trans (eval_ptr rfl 32),
      ⟨(hm2'.regs .rbp _ hbp2).trans ((hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)), fun i hi => ?_, ?_, ?_,
        hm2'.df.trans hm1.df, hk1.trans (hm2'.kept hwf2)⟩,
      (hf1.trans hf2).mono fun p h => .inr ?_, fun r' hr' => absurd hr' (by omega)⟩
    · rw [hm2'.regs .r13 _ h132]
      show BinOp.apply .add .W64 (st1.data.regs.get64 .rdi) (BitVec.ofNat 64 32) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hdi, hR0]
    · rw [hsv _ (by omega), hm1.word hwf (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
      rfl
    · rw [hsv 48 (by decide)]
      rw [hf1.word fun j hj h => by
        rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega),
          toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
        omega, sa48]
      rfl
    · rw [show G m + BitVec.ofNat 64 56 = G m + BitVec.ofNat 64 56 from rfl,
        hm2'.word hwf2 (r := 0) (o := 56) (sz := 512) (by rw [hrg2]; rfl) rfl (by decide), hend2]
      show BinOp.apply .add .W64 (st1.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st1.data.regs.get64 .rsi)
        (BitVec.ofNat 64 3136)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hdi, hsi]
      refine congrArg (Pof m + ·) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm]
      rfl
    · rcases h with h | h
      · rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega)] at h
        omega
      · rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 56) (64 - 56) by unfold NoWrap; omega), hgs] at h
        omega

/-- **The contract**: placed anywhere, `end_run` adds each run's products and clears its fold and mass. -/
theorem specW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => h.elim (fun h => .done _ ⟨h.1, h.2.1, h.2.2⟩) fun hH => ?_
  have step : ∀ n st, Inv k m n st →
      Eventually (wstep (Wt m)) (fun s' => Ret m s' ∨ ∃ n' < n, Inv k m n' s') st := fun n st ⟨r, hr, h⟩ => by
    rcases h with ⟨hH, rfl⟩ | ⟨kk, ⟨hI, rfl⟩ | ⟨hA, rfl⟩⟩
    · refine Eventually.bindW (oturnW hp hpre st hH) fun st' h => ?_
      rcases h with h | h | h
      · exact Eventually.monoW (exitW hp hpre st' h) fun _ h => .inl h
      · exact .done _ (.inr ⟨_, by have := h.lt; omega, r + 1, h.lt, .inl ⟨h, rfl⟩⟩)
      · exact .done _ (.inr ⟨_, by omega, r, hr, .inr ⟨0, .inl ⟨h, rfl⟩⟩⟩)
    · refine Eventually.monoW (icallW hp hmul hpre st hI) fun st' h => .inr ⟨_, by have := hI.k8; omega, r, hr,
        .inr ⟨kk, .inr ⟨h, rfl⟩⟩⟩
    · refine Eventually.bindW (ibackW hp hpre st hA) fun st' h => ?_
      rcases h with h | h | h
      · exact .done _ (.inr ⟨_, by have := hA.k8; have := h.k8; omega, r, hr, .inr ⟨kk + 1, .inl ⟨h, rfl⟩⟩⟩)
      · exact .done _ (.inr ⟨_, by have := hA.k8; have := h.lt; omega, r + 1, h.lt, .inl ⟨h, rfl⟩⟩)
      · exact Eventually.monoW (exitW hp hpre st' h) fun _ h => .inl h
  exact Eventually.monoW (Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (Inv k m) step (⟨0, hH.lt, .inl ⟨hH, rfl⟩⟩
      : Inv k m _ st))
    fun _ h => ⟨h.1, h.2.1, h.2.2⟩

end

end X86.Pilot.EndRun

end
