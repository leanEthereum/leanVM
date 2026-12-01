module

public import X86.Cfg.PoolRelBusy
public import X86.Cfg.PoolRelWkObs

/-!
# A worker's task start

`site_wTaskStart`: a worker at its task's entry (`F.fn`, the range `s..e` held) starts it (`TileStartD`): the range
within `0..n`, its view (the inputs, the range's outputs as at the dispatch entry, the worker's stack window) a
`TaskView` of the entry, its private bytes its own; the worker busy after, one stuttering site fewer.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem inRange_lt {A : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 2 ^ 64) :
    InRange A n (A + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

variable [Host]

/-- A pending range's outputs are no done range's. -/
theorem out_pend_apart {c : Ctx} (hc : CtxOk c) {ps : PS} (hinv : Inv c.F.n c.T ps) (hpo : ps.d.post = true)
    {s e : Nat} (hp : (s, e) ∈ Pool.pend ps) {p : BitVec 64} (ho : c.F.out s e c.m0 p) :
    ∀ r ∈ ps.done, ¬ c.F.out r.1 r.2 c.m0 p := by
  intro r hr hor
  have ht := hinv.cover hpo
  have h1 := ht.1 r (List.mem_append_left _ hr)
  have h2 := ht.1 (s, e) (List.mem_append_right _ hp)
  rcases tiling_apart ht hr hp with h | h
  · exact hc.disj r.1 r.2 s e p h1.1 h h2.1 (Nat.le_trans h2.2 (Nat.min_le_right _ _)) hor ho
  · exact hc.disj s e r.1 r.2 p h2.1 h h1.1 (Nat.le_trans h1.2 (Nat.min_le_right _ _)) ho hor

/-- **A worker starts its task.** -/
theorem site_wTaskStart {O : Oracle} {c : Ctx} (hc : CtxOk c)
    (herr : ∀ fs p, c.errno fs p → InRange (fs - BitVec.ofNat 64 c.img.length) c.img.length p)
    {U : BitVec 64 → Prop} {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk}
    {s e : Nat} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .task s e) {r : Run}
    (hr : f d.tid = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x d.tid
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg
  obtain ⟨hpc, -, hB, -, hrdi, hrsi, hrdx⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  obtain ⟨hpo, -⟩ := WOk.of_work hwok (by rw [hph]; rfl)
  have hpend : (s, e) ∈ Pool.pend ps := by
    unfold Pool.pend
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨w, List.mem_of_getElem? hw, by rw [hph]; rfl⟩)
  have hse := (hinv.cover hpo).1 (s, e) (List.mem_append_right _ hpend)
  have hen : e ≤ c.F.n := Nat.le_trans hse.2 (Nat.min_le_right _ _)
  have hnT := hc.nT
  obtain ⟨hal, hstk, hsp8, hap⟩ := h.wStk d hdm
  have hS := hc.stk
  intro t1 ht1 _
  rw [ht] at ht1
  cases ht1
  refine ⟨fun hb ↦ absurd (hbj.symm.trans hb) (by decide), fun _ _ ↦ ?_, fun _ hne ↦ absurd hpc hne⟩
  have hs : sOf t.cpu = s := by
    show (t.cpu.regs.get64 .rsi).toNat = s
    have : t.cpu.regs.get64 .rsi = BitVec.ofNat 64 s := hrsi
    have h64 : s < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have he : eOf t.cpu = e := by
    show (t.cpu.regs.get64 .rdx).toNat = e
    have : t.cpu.regs.get64 .rdx = BitVec.ofNat 64 e := hrdx
    have h64 : e < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have hrsp : rspOf t.cpu = d.sp - BitVec.ofNat 64 80 := hB.rsp
  have hwin : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → wRegion c.toEnv d p := fun p hp ↦
    .inl (win_in (o := 80) (S := c.F.stack) (stk := c.stk) (by omega) (by omega) hstk (by rw [← hrsp]; exact hp))
  have hwinOwn : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → x.1.2.own p = .thread d.tid :=
    fun p hp ↦ h.ghost.wk d hdm p (hwin p hp)
  have hwinM : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → (x.1.1.mem.get? p).isSome := by
    intro p hp
    cases hm : x.1.1.mem.get? p with
    | some _ => rfl
    | none => have := h.ghost.free p hm; rw [hwinOwn p hp] at this; cases this
  have hview : ∀ p, viewOf c.F c.m0 t.cpu p →
      (restrictTo x.1.1.mem (viewOf c.F c.m0 t.cpu)).get? p = x.1.1.mem.get? p := fun p hp ↦ rget_of hp
  refine ⟨fun p hp ↦ ?_, h.ghost.roAcc (.inl (DPh.locked_of_post hpo)), ?_⟩
  · have hfs : t.fs = d.fs := hB.fs
    rw [hfs] at hp
    have hT := herr _ p hp
    have hR : wRegion c.toEnv d p := .inr hT
    have hown := h.ghost.wk d hdm p hR
    refine ⟨hown, ?_, fun hv ↦ ?_⟩
    · cases hm : x.1.1.mem.get? p with
      | some _ => rfl
      | none => have := h.ghost.free p hm; rw [hown] at this; cases this
    · have hwo := h.wOut p (.inr ⟨d, hdm, hR⟩)
      rcases hv with hv | hv | hv
      · exact hwo.1 hv
      · exact hwo.2 (hc.sub _ _ p hse.1 hen (by rw [← hs, ← he]; exact hv))
      · exact hap p (win_in (o := 80) (S := c.F.stack) (stk := c.stk) (by omega) (by omega) hstk
          (by rw [← hrsp]; exact hv)) hT
  unfold TileStartD
  rw [hs, he]
  refine ⟨by omega, hen, ?_, ?_, ?_, ?_⟩
  · refine
      { data := hrdi, start := hrsi, stop := hrdx, stack := ?_, align := ?_, df := hB.df, shared := ?_
        only := fun p hp ↦ rget_not fun hv ↦ ?_, apart := fun p hp ho ↦ ?_ }
    · refine ⟨?_, ?_, fun i hi ↦ ?_⟩
      · show c.F.stack ≤ (rspOf t.cpu).toNat
        rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · show (rspOf t.cpu).toNat + 8 ≤ 2 ^ 64
        rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · have hp : InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8)
            (rspOf t.cpu - BitVec.ofNat 64 c.F.stack + BitVec.ofNat 64 i) := inRange_lt hi (by omega)
        show ((restrictTo x.1.1.mem (viewOf c.F c.m0 t.cpu)).get?
          (rspOf t.cpu - BitVec.ofNat 64 c.F.stack + BitVec.ofNat 64 i)).isSome
        rw [hview _ (.inr (.inr hp))]
        exact hwinM _ hp
    · show (rspOf t.cpu).toNat % 16 = 8
      rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · intro p hp
      show (restrictTo x.1.1.mem (viewOf c.F c.m0 t.cpu)).get? p = c.m0.dmem.get? p
      rcases hp with hp | hp
      · rw [hview p (.inl hp)]
        exact h.join.ro p hp
      · rw [hview p (.inr (.inl (by rw [hs, he]; exact hp)))]
        exact h.outKeep p (hc.sub _ _ p hse.1 hen hp) (out_pend_apart hc hinv hpo hpend hp)
    · exact hp (by rw [← hs, ← he]; exact hv)
    · have := h.wOut p (.inr ⟨d, hdm, hwin p hp⟩)
      rcases ho with ho | ho
      · exact this.1 ho
      · exact this.2 (hc.sub _ _ p hse.1 hen ho)
  · intro p hp hm
    rcases hp with hp | hp
    · rw [hs, he] at hp
      exact h.ghost.held _ (s, e) p (h.hold.task k d w s e hd hw hph) hp hm
    · exact hwinOwn p hp
  · cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  · refine I_stut hinv (h.busyOn hbj hr hat (fun he' ↦ absurd he' (h.wk_ne hdm)) fun k' d' w' hd' hw' hdj ↦ ?_) ?_
    · have hk := h.idx_unique hd hd' hdj
      subst hk
      rw [hw] at hw'
      cases hw'
      exact ⟨s, e, hph⟩
    · unfold stut
      dsimp only
      have hi0 : setB x.2 d.tid true c.i0 = x.2 c.i0 := by simp [setB, Ne.symm (h.wk_ne hdm)]
      simp only [hi0]
      have hk : k < ps.ws.length := (List.getElem?_eq_some_iff.mp hw).1
      refine Nat.add_lt_add_left (sum_range_lt (k := k) (fun i hi ↦ ?_) ?_ _ hk) _
      · cases ha : a.ws[i]? with
        | none => rfl
        | some d' =>
          cases hb : ps.ws[i]? with
          | none => rfl
          | some w' =>
            have : d'.tid ≠ d.tid := fun e' ↦ hi (h.idx_unique hd ha e')
            simp [setB, this]
      · simp [hd, hw, hbj, setB, hph, stutW]

end

end X86.Conc.Rel
