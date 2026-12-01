module

public import X86.Cfg.PoolRelWkFin2

/-!
# A task's start: the thread busy

* `RelP.busyOn`: a thread at its task's entry site made busy (no run, the site kept).
* `tiling_apart`: two ranges at different places of a tiling do not overlap; `out_done_apart`: a pending range's
  outputs are no output of a range done.
* `win_in`: a worker's task window lies in its stack block.
* `site_wTaskStart`: a worker at its task's entry (`F.fn`) starts it (`TileStartD`): the range's view is a
  `TaskView` of the dispatch entry, its private bytes its own; then busy, one stuttering site fewer.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-- **Two ranges of a tiling, one in each part, are apart.** -/
theorem tiling_apart {m : Nat} {L1 L2 : List (Nat × Nat)} (h : Tiling m (L1 ++ L2)) {r r' : Nat × Nat}
    (hr : r ∈ L1) (hr' : r' ∈ L2) : r.2 ≤ r'.1 ∨ r'.2 ≤ r.1 := by
  refine Classical.byContradiction fun hn ↦ ?_
  have h1 := h.1 r (List.mem_append_left _ hr)
  have h2 := h.1 r' (List.mem_append_right _ hr')
  have hi : max r.1 r'.1 < m := by omega
  have := h.2 (max r.1 r'.1) hi
  rw [List.countP_append] at this
  have c1 : 0 < L1.countP fun t ↦ decide (t.1 ≤ max r.1 r'.1 ∧ max r.1 r'.1 < t.2) :=
    List.countP_pos_iff.mpr ⟨r, hr, by simp only [decide_eq_true_eq]; omega⟩
  have c2 : 0 < L2.countP fun t ↦ decide (t.1 ≤ max r.1 r'.1 ∧ max r.1 r'.1 < t.2) :=
    List.countP_pos_iff.mpr ⟨r', hr', by simp only [decide_eq_true_eq]; omega⟩
  omega

/-- **A window below a worker's frame lies in its stack block.** -/
theorem win_in {sp : BitVec 64} {o S stk : Nat} {p : BitVec 64} (hS : o + S ≤ stk) (ho : 8 ≤ o)
    (hstk : stk ≤ sp.toNat) (h : InRange (sp - BitVec.ofNat 64 o - BitVec.ofNat 64 S) (S + 8) p) :
    InRange (sp - BitVec.ofNat 64 stk) (stk + 8) p := by
  have hl : stk < 2 ^ 64 := Nat.lt_of_le_of_lt hstk sp.isLt
  unfold InRange at *
  have e : p - (sp - BitVec.ofNat 64 stk) =
      (p - (sp - BitVec.ofNat 64 o - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (stk - o - S) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := stk - o - S) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

variable [Host]

/-- **A thread at its task's entry made busy**: no run, the site kept. -/
theorem RelP.busyOn {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {j : Nat} (hbj : x.2 j = false) {r : Run} (hr : f j = some r) (hat : r.at)
    (hjD : j = c.i0 → (∃ s e, ps.d = .task s e) ∨ (ps.d = .inlineTask ∧ 0 < c.F.n))
    (hjW : ∀ (k : Nat) (d : WkD) (w : Wk), a.ws[k]? = some d → ps.ws[k]? = some w → d.tid = j →
      ∃ s e, w.ph = .task s e) :
    RelP c (x.1, setB x.2 j true) ps a (upd f j Option.none) := by
  have hrun : ∀ k tk goal W fr, RunOk c.toEnv x.1.1 x.1.2 x.2 f k tk goal W fr →
      RunOk c.toEnv x.1.1 x.1.2 (setB x.2 j true) (upd f j Option.none) k tk goal W fr := by
    intro k tk goal W fr ⟨h1, h2⟩
    by_cases hk : k = j
    · subst hk
      obtain ⟨r0, hr0, hs, hg, -⟩ := h1 hbj
      rw [hr] at hr0
      cases hr0
      refine ⟨fun hb ↦ by simp [setB] at hb, fun _ ↦ ⟨by simp [upd], ?_⟩⟩
      have := hat
      unfold Run.at at this
      rw [hg, hs] at this
      exact this
    · have hb : setB x.2 j true k = x.2 k := by simp [setB, hk]
      have hu : upd f j Option.none k = f k := by simp [upd, hk]
      refine ⟨fun hb' ↦ ?_, fun hb' ↦ ?_⟩
      · rw [hu]; exact h1 (hb ▸ hb')
      · rw [hu]; exact h2 (hb ▸ hb')
  obtain ⟨t0, ht0, hs0, hr0⟩ := h.disp
  refine
    { h with
      disp := ⟨t0, ht0, hs0, hrun _ _ _ _ _ hr0⟩
      wk := fun k d w hd hw ↦ by
        obtain ⟨t, ht, hs, hr'⟩ := h.wk k d w hd hw
        exact ⟨t, ht, hs, hrun _ _ _ _ _ hr'⟩
      none := fun k h0 hd ↦ by
        obtain ⟨h1, h2, h3⟩ := h.none k h0 hd
        by_cases hk : k = j
        · subst hk; rw [hr] at h2; cases h2
        · exact ⟨h1, by simp [upd, hk, h2], by simp [setB, hk, h3]⟩
      busyD := fun hb ↦ by
        by_cases hk : c.i0 = j
        · exact hjD hk.symm
        · exact h.busyD (by simpa [setB, hk] using hb)
      busyW := fun k d w hd hw hb ↦ by
        by_cases hk : d.tid = j
        · exact hjW k d w hd hw hk
        · exact h.busyW k d w hd hw (by simpa [setB, hk] using hb) }

end

end X86.Conc.Rel
