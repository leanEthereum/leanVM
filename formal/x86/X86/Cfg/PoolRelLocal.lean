module

public import X86.Cfg.PoolRelRuns

/-!
# A local step keeps the relation

`RelP.local`: thread `j` (the dispatcher or a worker, not busy) replaced by `t'` (same run state and budget), the
memory changed only at bytes `j` owns among those its local steps may write (`dW`, `wW`), no byte mapped or unmapped,
the ghost kept: the relation holds with `j`'s run replaced by `r'` (its new local state, the same site and write set,
a derivation). The words are `shared`, the inputs `ro`, the outputs of the ranges done and their new bytes apart from
the local writes (`RelP.apartW`), the entry frame's bytes outside them; other threads keep their local states
(`locOf_congr`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem inRange_shift {A q o : BitVec 64} {n m : Nat} (h : InRange (A + o) n q) (ho : o.toNat + n ≤ m)
    (hm : m ≤ 2 ^ 64) : InRange A m q := by
  unfold InRange at *
  have e : q - A = (q - (A + o)) + o := by bv_omega
  rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

variable [Host]

theorem poolB_of {off : Int64} {n : Nat} {q : BitVec 64} (h : InRange (poolA off) n q)
    (ho : off.toBitVec.toNat + n ≤ 65) : poolB q := by
  unfold poolA at h
  rw [Int64.toBitVec_add] at h
  exact inRange_shift h ho (by decide)

theorem wordIs_congr {m m' : DataMem} {off : Int64} {n v : Nat} (hn : n ≤ 8)
    (h : ∀ q, InRange (poolA off) n q → m'[q]? = m[q]?) (hw : wordIs m off n v) : wordIs m' off n v := by
  unfold wordIs at *
  rw [loadInt_agree hn h]
  exact hw

/-- **A local step keeps the relation.** -/
theorem RelP.local {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {j : Nat} {t t' : Thread} (ht : x.1.1.threads j = some t) (hbj : x.2 j = false) {σ' : CState}
    {Wj : BitVec 64 → Prop} (hWj : (j = c.i0 ∧ Wj = dW c) ∨ ∃ d ∈ a.ws, d.tid = j ∧ Wj = wW c.toEnv d)
    (hthr : σ'.threads = setThread x.1.1.threads j t') (hlive : σ'.live = x.1.1.live)
    (hst : t'.status = t.status) (hspur : t'.spur = t.spur)
    (hmem : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread j ∧ Wj p)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome)
    {r r' : Run} (hr : f j = some r) (hr' : r'.s = locOf σ' x.1.2 j t') (hg : r'.goal = r.goal) (hW : r'.W = r.W)
    (hfr : r'.fr = r.fr) (hfrs : r'.fr r'.s) (hev : Eventually (lstep c.toEnv) Run.at r') :
    RelP c ((σ', x.1.2), x.2) ps a (upd f j (some r')) := by
  have hsame : ∀ p, x.1.2.own p ≠ .thread j → σ'.mem[p]? = x.1.1.mem[p]? :=
    fun p hp ↦ Classical.byContradiction fun hne ↦ hp (hmem p hne).1
  have hsame' : ∀ p, x.1.2.own p ≠ .thread j → σ'.mem.get? p = x.1.1.mem.get? p := fun p hp ↦ by
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact hsame p hp
  have hWj' : ∀ p, Wj p → dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p := by
    rcases hWj with ⟨-, rfl⟩ | ⟨d, hd, -, rfl⟩
    · exact fun p hp ↦ .inl hp
    · exact fun p hp ↦ .inr ⟨d, hd, hp⟩
  have hpool : ∀ (off : Int64) (n v : Nat), n ≤ 8 → off.toBitVec.toNat + n ≤ 65 →
      wordIs x.1.1.mem off n v → wordIs σ'.mem off n v := fun off n v hn ho hw ↦
    wordIs_congr hn (fun q hq ↦ hsame q (by rw [h.ghost.pool q (poolB_of hq ho)]; exact fun e ↦ by cases e)) hw
  have hthr' : ∀ k, k ≠ j → σ'.threads k = x.1.1.threads k := fun k hk ↦ by
    rw [hthr]; simp [setThread, hk]
  have hthrj : σ'.threads j = some t' := by rw [hthr]; simp [setThread]
  have hrun : ∀ k tk goal W fr, k ≠ j → RunOk c.toEnv x.1.1 x.1.2 x.2 f k tk goal W fr →
      RunOk c.toEnv σ' x.1.2 x.2 (upd f j (some r')) k tk goal W fr := by
    intro k tk goal W fr hk ⟨h1, h2⟩
    have hl : locOf σ' x.1.2 k tk = locOf x.1.1 x.1.2 k tk :=
      locOf_congr tk (fun p hp ↦ hsame p (by rw [hp]; intro e; cases e; exact hk rfl)) fun _ ↦ Iff.rfl
    have hu : upd f j (some r') k = f k := by simp [upd, hk]
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · obtain ⟨r0, hr0, hs, hgl, hw, hf0, hfs0, hev0⟩ := h1 hb
      exact ⟨r0, hu ▸ hr0, hl ▸ hs, hgl, hw, hf0, hfs0, hev0⟩
    · obtain ⟨hn, hgl⟩ := h2 hb
      exact ⟨hu ▸ hn, hl ▸ hgl⟩
  have hself : ∀ goal W fr, RunOk c.toEnv x.1.1 x.1.2 x.2 f j t goal W fr →
      RunOk c.toEnv σ' x.1.2 x.2 (upd f j (some r')) j t' goal W fr := by
    intro goal W fr ⟨h1, _⟩
    obtain ⟨r0, hr0, -, hgl, hw, hf0, -⟩ := h1 hbj
    rw [hr] at hr0
    cases hr0
    exact ⟨fun _ ↦ ⟨r', by simp [upd], hr', hg.trans hgl, hW.trans hw, hfr.trans hf0, hfr.trans hf0 ▸ hfrs, hev⟩,
      fun hb ↦ absurd (hbj.symm.trans hb) (by decide)⟩
  have hjne : ∀ k, k ≠ c.i0 → (∀ d ∈ a.ws, d.tid ≠ k) → k ≠ j := by
    intro k h0 hd e
    subst e
    rcases hWj with ⟨e, -⟩ | ⟨d, hd', e, -⟩
    · exact h0 e
    · exact hd d hd' e
  refine
    { words := ?_, len := h.len, nodup := h.nodup, disp := ?_, wk := ?_, none := ?_, budget := ?_,
      busyD := h.busyD, busyW := h.busyW, ghost := ?_, hold := h.hold, join := ?_, claimB := h.claimB,
      ctrLt := h.ctrLt, ctr := h.ctr, mapped := ?_, frame := ?_, apartW := h.apartW, newW := h.newW,
      wOut := h.wOut, outKeep := ?_, wStk := h.wStk, wOwn := h.wOwn, ownT := h.ownT }
  · have hw := h.words
    exact
      { lock := hpool _ _ _ (by decide) (by decide) hw.lock
        pub := hpool _ _ _ (by decide) (by decide) hw.pub
        sleeping := hpool _ _ _ (by decide) (by decide) hw.sleeping
        started := hpool _ _ _ (by decide) (by decide) hw.started
        panic := hpool _ _ _ (by decide) (by decide) hw.panic
        counter := hpool _ _ _ (by decide) (by decide) hw.counter
        running := hpool _ _ _ (by decide) (by decide) hw.running
        fn := fun hc ↦ hpool _ _ _ (by decide) (by decide) (hw.fn hc)
        data := fun hc ↦ hpool _ _ _ (by decide) (by decide) (hw.data hc)
        n := fun hc ↦ hpool _ _ _ (by decide) (by decide) (hw.n hc)
        thr := fun hc ↦ hpool _ _ _ (by decide) (by decide) (hw.thr hc)
        num := by
          rw [loadInt_agree (by decide) fun q hq ↦ hsame q (by rw [h.ghost.num q hq]; exact fun e ↦ by cases e)]
          exact hw.num
        unpub := hw.unpub }
  · obtain ⟨t0, ht0, hs0, hr0⟩ := h.disp
    by_cases hj : j = c.i0
    · subst hj
      rw [ht] at ht0
      cases ht0
      exact ⟨t', hthrj, hst.trans hs0, hself _ _ _ hr0⟩
    · exact ⟨t0, (hthr' _ (Ne.symm hj)).trans ht0, hs0, hrun _ _ _ _ _ (Ne.symm hj) hr0⟩
  · intro k d w hd hw
    obtain ⟨t0, ht0, hs0, hr0⟩ := h.wk k d w hd hw
    by_cases hj : d.tid = j
    · rw [hj] at ht0 ⊢
      rw [ht] at ht0
      cases ht0
      exact ⟨t', hthrj, hst.trans hs0, hself _ _ _ (hj ▸ hr0)⟩
    · exact ⟨t0, (hthr' _ hj).trans ht0, hs0, hrun _ _ _ _ _ hj hr0⟩
  · intro k h0 hd
    obtain ⟨h1, h2, h3⟩ := h.none k h0 hd
    have hk := hjne k h0 hd
    exact ⟨(hthr' k hk).trans h1, by simp [upd, hk, h2], h3⟩
  · rw [h.budget]
    unfold spurSum
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    by_cases hk : k = j
    · subst hk
      rw [hthrj, ht]
      simp [hspur]
    · rw [hthr' k hk]
  · have hg := h.ghost
    exact
      { hg with
        out := fun p ho hs ↦ hg.out p ho (hdom p ▸ hs)
        held := fun j' rr p hrr ho hs ↦ hg.held j' rr p hrr ho (hdom p ▸ hs)
        free := fun p hn ↦ hg.free p (by
          cases h' : x.1.1.mem.get? p with
          | none => rfl
          | some v =>
            have := hdom p
            rw [hn, h'] at this
            cases this) }
  · have hj := h.join
    refine { hj with run := fun rr hrr ↦ ?_, ro := fun p hp ↦ ?_, live := fun q hq ↦ hj.live q (hlive ▸ hq) }
    · obtain ⟨h1, h2, h3⟩ := hj.run rr hrr
      refine ⟨h1, h2, fun p hp ↦ ?_⟩
      rw [← h3 p hp]
      refine Classical.byContradiction fun hne ↦ h.apartW p (hWj' p (hmem p ?_).2) rr hrr hp
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
      exact hne
    · rw [← hj.ro p hp]
      cases hm0 : c.m0.dmem.get? p with
      | some v =>
        refine hsame' p ?_
        rw [h.ghost.ro p hp (by rw [hm0]; rfl)]
        exact fun e ↦ by cases e
      | none =>
        have h0 : x.1.1.mem.get? p = Option.none := (hj.ro p hp).trans hm0
        have := hdom p
        rw [h0] at this ⊢
        cases h' : σ'.mem.get? p with
        | none => rfl
        | some v => rw [h'] at this; cases this
  · exact fun p hm ↦ (hdom p).trans (h.mapped p hm)
  · intro p hm ho hw hu
    rw [← h.frame p hm ho hw hu]
    refine Classical.byContradiction fun hne ↦ ?_
    have hne' : σ'.mem[p]? ≠ x.1.1.mem[p]? := by
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
      exact hne
    rcases hWj' p (hmem p hne').2 with (hd | hd | hd) | ⟨d, hd, hwd⟩
    · exact hw hd
    · exact hu (.inr (.inl hd))
    · exact hu (.inr (.inr (.inl hd)))
    · exact hu (.inr (.inr (.inr ⟨d, hd, hwd⟩)))
  · intro p ho hnd
    rw [← h.outKeep p ho hnd]
    refine Classical.byContradiction fun hne ↦ ?_
    have hne' : σ'.mem[p]? ≠ x.1.1.mem[p]? := by
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
      exact hne
    exact (h.wOut p (hWj' p (hmem p hne').2)).2 ho

end

end X86.Conc.Rel
