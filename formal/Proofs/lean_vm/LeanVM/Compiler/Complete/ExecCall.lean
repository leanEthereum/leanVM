/-
  LeanVM.Compiler.Complete.ExecCall

  Calls in the tracked walk: the walk's invariant across a call event, its callee's steps and
  pops spliced in (`WInv.call`), and the steps before a call all on the track.
-/

module

public import LeanVM.Compiler.Complete.ExecChain

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec
open LeanVM.Guest.Memory (splice)

@[expose] public section

namespace IW

variable {X : IW}

/-! ## Steps and pops of a call event -/

theorem stepsOf_snoc_call (l : List Ev) {e : Ev} {cl : Call} (he : e.call? = some cl) :
    X.stepsOf (l ++ [e]) = X.stepsOf l ++
      ((X.kss.drop (calls l).length).headD [] ++ [⟨X.id, X.σ, X.tf.core.params, l, e⟩]) := by
  simp only [stepsOf, weave_append, weave, he, List.nil_append]

theorem popsOf_snoc_call (l : List Ev) {e : Ev} {cl : Call} (he : e.call? = some cl) :
    X.popsOf (l ++ [e]) = X.popsOf l ++ (X.kps.drop (calls l).length).headD [] := by
  rw [popsOf, popsOf, splice_append]
  congr 1
  cases e with
  | atom y => simp [Ev.call?] at he
  | inK y => simp [Ev.call?] at he
  | call f args rets => simp only [splice, List.append_nil]
  | skip f args => simp only [splice, List.append_nil]

theorem bufHints_snoc_na (l : List Ev) {e : Ev} (hna : ∀ y, e ≠ .atom y) :
    bufHints (l ++ [e]) = bufHints l := by
  cases e with
  | atom y => exact absurd rfl (hna y)
  | inK y => simp [bufHints, List.filterMap_append]
  | call f args rets => simp [bufHints, List.filterMap_append]
  | skip f args => simp [bufHints, List.filterMap_append]

/-- Written after one more step that is no atom: written before, or a frame run's cell named by
that step. -/
theorem written_snoc {L : List Step} {s0 : Step} (hs0 : ∀ y, s0.ev ≠ .atom y) {x : K}
    (h : Written (L ++ [s0]) x) :
    Written L x ∨ ∃ s ∈ L, ∃ p run k, s.ev = .atom (.frameAddr p run) ∧ ∃ hk : k < run.length,
      s.id = s0.id ∧ run[k] ∈ s0.ev.names ∧ x = Memory.cellAt s.σ p k := by
  rcases h with h | h | ⟨s, hs, hw⟩ | ⟨s, hs, p, run, k, hev, hk, hN, hxc⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨s, hs, hw⟩)))
    · rw [List.mem_singleton] at hs
      subst hs
      unfold Step.Writes at hw
      split at hw
      · next d p' off he => exact absurd he (hs0 _)
      · next hh he => exact absurd he (hs0 _)
      · exact hw.elim
  · have hs' : s ∈ L := by
      rcases List.mem_append.mp hs with hs | hs
      · exact hs
      · rw [List.mem_singleton] at hs; subst hs; exact absurd hev (hs0 _)
    rcases hN with hN | ⟨s2, hs2, hs2id, hv⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨s, hs', p, run, k, hev, hk, Or.inl hN, hxc⟩)))
    · rcases List.mem_append.mp hs2 with hs2 | hs2
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨s, hs', p, run, k, hev, hk, Or.inr ⟨s2, hs2, hs2id, hv⟩, hxc⟩)))
      · rw [List.mem_singleton] at hs2
        subst hs2
        exact Or.inr ⟨s, hs', p, run, k, hev, hk, hs2id.symm, hv, hxc⟩

/-- The cell of a frame run's value named by one of this instance's steps is written, its name
on the track. -/
theorem Ok.faddr_cell (hX : X.Ok) {L : List Step} {en : List Ev} (hpfx : en <+: X.es)
    (hL : ∀ s ∈ L, s.id = X.id → s.σ = X.σ ∧ s.params = X.tf.core.params ∧ s.pre ++ [s.ev] <+: en)
    {s : Step} (hs : s ∈ L) {p : V} {run : List V} {k : ℕ} (hev : s.ev = .atom (.frameAddr p run))
    (hk : k < run.length) (hid : s.id = X.id) {b : ℕ} (hxb : Memory.cellAt s.σ p k = addressOfIndex b)
    (hb : b < X.U) : ∃ c, vcell X.pf.locs run[k] = some c ∧ b = X.fp + c := by
  obtain ⟨hσ, -, hpre⟩ := hL s hs hid
  have hes : s.ev ∈ X.es := (hpre.trans hpfx).subset (by simp)
  rw [hev] at hes
  obtain ⟨c, hc, hcell⟩ := hX.faddr p run hes k hk
  have hlt : c < X.frame :=
    (hX.cell run[k] (hX.mem_reads_uses hes (by simp [Ev.uses, atomUses])) c hc).1
  have hfp : X.fp + c < maxCells := lt_of_le_of_lt (Nat.add_le_add_left hlt.le _) hX.nextFrame
  have hU := hX.U28
  refine ⟨c, hc, ?_⟩
  have e1 : addressOfIndex b = addressOfIndex (X.fp + c) := by rw [← hxb, hσ, hcell]
  exact gpow_inj (by rw [maxCells_eq] at hU; omega) (by rw [maxCells_eq] at hfp; omega) e1

/-- **Every step before a call is on the track** once the walk is at no atom and every `HeapBuf`
atom passed has its hint fired. -/
theorem dsteps_all (hX : X.Ok) {en : List Ev} {st : MSt} {nb : ℕ} (hcur : st.cur = none)
    (hnb : (bufHints en).length ≤ nb) : X.dsteps en st nb = X.stepsOf en := by
  have hd : doneEv en st = en := by simp only [doneEv, hcur]
  unfold dsteps
  rw [hd, List.filter_eq_self]
  intro s hs
  by_cases hid : s.id = X.id
  · obtain ⟨-, -, hpre⟩ := hX.own_step hs hid
    simp only [keep, hid, beq_self_eq_true, Bool.not_true, Bool.false_or]
    split
    · next h he =>
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
      by_cases hb : isHeapBufB h = true
      · right
        have hpre' := hpre
        rw [he] at hpre'
        obtain ⟨t, ht⟩ := hpre'
        have : (bufHints en).length = (bufHints s.pre).length + 1 + (bufHints t).length := by
          rw [← ht]; simp [bufHints, List.filterMap_append, hb]; omega
        omega
      · left; simpa using hb
    · rfl
  · simp [keep, hid]

/-! ## The invariant across a call event -/

/-- **The walk's invariant across a call event**: its callee's steps and pops spliced in, their
writes, the new pops counted and the call's names on the new track. -/
theorem WInv.call (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) (hcur : st.cur = none) {e : Ev} {cl : Call} (he : e.call? = some cl)
    (hpfx : en ++ [e] <+: X.es) {st' : MSt} {a' : Track} {nxt' : ℕ} (hg : LeanVM.Compiler.Grows a a')
    (hm : MInv X.M X.fp st' a') (hcur' : st'.cur = none) (hq' : st'.hq = [])
    (hbq : st'.bq.length + st.cq.length = st.bq.length + st'.cq.length) (hnx : a'.next = nxt')
    (hc : ∀ s, a'.cur s =
      ((X.pops ++ X.popsOf en ++ (X.kps.drop (calls en).length).headD []).filter (·.1 == s)).length)
    (hw : ∀ x b, Written (X.pre ++ X.stepsOf en ++ (X.kss.drop (calls en).length).headD []) x →
      x = addressOfIndex b → b < X.U → a'.W b)
    (hnb : (bufHints en).length ≤ nb)
    (hnm : ∀ v ∈ e.names, ∀ c, vcell X.pf.locs v = some c → a'.W (X.fp + c)) :
    X.WInv (en ++ [e]) nb nxt' st' a' := by
  have hna : ∀ y, e ≠ .atom y := fun y h => by subst h; simp [Ev.call?] at he
  have hd0 : doneEv en st = en := by simp only [doneEv, hcur]
  have hd1 : doneEv (en ++ [e]) st' = en ++ [e] := by simp only [doneEv, hcur']
  have hds : X.dsteps (en ++ [e]) st' nb = X.stepsOf en ++
      ((X.kss.drop (calls en).length).headD [] ++ [⟨X.id, X.σ, X.tf.core.params, en, e⟩]) := by
    rw [dsteps_all hX hcur' (by rw [bufHints_snoc_na en hna]; exact hnb), stepsOf_snoc_call en he]
  refine ⟨hm, ?_, ?_, hnx, ?_, ?_, hq', fun s hs ht => hg _ (hI.tables s hs ht), hpfx, ?_⟩
  · intro v c hv hvc
    rcases hv with hv | ⟨e', he', hbe, hv⟩ | hv
    · exact hg _ (hI.names v c (Or.inl hv) hvc)
    · rw [hd1] at he'
      rcases List.mem_append.mp he' with he' | he'
      · exact hg _ (hI.names v c (Or.inr (Or.inl ⟨e', by rw [hd0]; exact he', hbe, hv⟩)) hvc)
      · rw [List.mem_singleton] at he'
        subst he'
        exact hnm v hv c hvc
    · exact hg _ (hI.names v c (Or.inr (Or.inr hv)) hvc)
  · intro x b hx hxb hb
    rw [hds, ← List.append_assoc, ← List.append_assoc] at hx
    rcases written_snoc (s0 := ⟨X.id, X.σ, X.tf.core.params, en, e⟩) (fun y h => hna y h) hx with hx |
      ⟨s, hs, p, run, k, hev, hk, hid, hv, hxc⟩
    · exact hw x b hx hxb hb
    · have hL : ∀ s ∈ X.pre ++ X.stepsOf en ++ (X.kss.drop (calls en).length).headD [], s.id = X.id →
          s.σ = X.σ ∧ s.params = X.tf.core.params ∧ s.pre ++ [s.ev] <+: en ++ [e] := by
        intro s hs hid
        rcases List.mem_append.mp hs with hs | hs
        · rcases List.mem_append.mp hs with hs | hs
          · exact absurd (hid ▸ List.prefix_refl _) (hX.preId s hs)
          · obtain ⟨h1, h2, h3⟩ := hX.own_step hs hid
            exact ⟨h1, h2, h3.trans (List.prefix_append _ _)⟩
        · have hk : (X.kss.drop (calls en).length).headD [] ∈ X.kss ∨
              (X.kss.drop (calls en).length).headD [] = [] := by
            cases h : X.kss.drop (calls en).length with
            | nil => right; rfl
            | cons k ks => left; exact (List.drop_subset _ _) (by rw [h]; simp)
          rcases hk with hk | hk
          · exact absurd hid (hX.kidIds _ hk s hs)
          · rw [hk] at hs; simp at hs
      obtain ⟨c, hc, rfl⟩ := hX.faddr_cell hpfx hL hs hev hk hid (by rw [← hxb, hxc]) hb
      exact hnm _ hv c hc
  · intro s
    rw [hc s, popsOf_snoc_call en he, List.append_assoc]
  · have := hI.bufs
    rw [bufHints_snoc_na en hna]; omega
  · intro c h; rw [hcur'] at h; cases h

/-! ## A callee's place in the run -/

theorem stepsKids_get (P : Core.Program) (id : List ℕ) :
    ∀ (c : ℕ) (ks : List Memory.Tree) (i : ℕ) (k : Memory.Tree), ks[i]? = some k →
      (Memory.Tree.stepsKids P id c ks).drop i = k.steps P (id ++ [c + i]) ::
        (Memory.Tree.stepsKids P id (c + i + 1) (ks.drop (i + 1)))
  | c, [], i, k, h => by simp at h
  | c, k0 :: ks, 0, k, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [Memory.Tree.stepsKids]
  | c, k0 :: ks, i + 1, k, h => by
      simp only [List.getElem?_cons_succ] at h
      have := stepsKids_get P id (c + 1) ks i k h
      simp only [Memory.Tree.stepsKids, List.drop_succ_cons]
      rw [this, show c + 1 + i = c + (i + 1) by omega]

theorem popsKids_get (P : Core.Program) (rd : Reader) :
    ∀ (ks : List Memory.Tree) (i : ℕ) (k : Memory.Tree), ks[i]? = some k →
      (Memory.Tree.popsKids P rd ks).drop i = k.pops P rd :: Memory.Tree.popsKids P rd (ks.drop (i + 1))
  | [], i, k, h => by simp at h
  | k0 :: ks, 0, k, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [Memory.Tree.popsKids]
  | k0 :: ks, i + 1, k, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [Memory.Tree.popsKids, List.drop_succ_cons]
      exact popsKids_get P rd ks i k h

/-- **A callee's steps follow the instance's steps before its call** in the run's steps. -/
theorem Ok.kid_place (hX : X.Ok) {en : List Ev} {e : Ev} {cl : Call} (he : e.call? = some cl)
    (hpfx : en ++ [e] <+: X.es) {k : Memory.Tree} (hk : X.kids[(calls en).length]? = some k) :
    ∃ post, X.T.steps X.W.core [] = (X.pre ++ X.stepsOf en) ++
      k.steps X.W.core (X.id ++ [(calls en).length]) ++ post := by
  obtain ⟨post, hpost⟩ := hX.place
  obtain ⟨r, hr⟩ := hpfx
  have hkss : (X.kss.drop (calls en).length).headD [] = k.steps X.W.core (X.id ++ [(calls en).length]) := by
    unfold kss
    rw [stepsKids_get _ _ 0 _ _ k hk]
    simp
  refine ⟨[⟨X.id, X.σ, X.tf.core.params, en, e⟩] ++
    weave X.id X.σ X.tf.core.params r (en ++ [e]) (X.kss.drop (calls (en ++ [e])).length) ++ post, ?_⟩
  rw [hpost, ← hr, stepsOf, weave_append, ← stepsOf, stepsOf_snoc_call en he, hkss]
  simp

/-- **A callee's pops follow the instance's pops before its call** in the run's pops. -/
theorem Ok.kid_pplace (hX : X.Ok) {en : List Ev} {e : Ev} {cl : Call} (he : e.call? = some cl)
    (hpfx : en ++ [e] <+: X.es) {k : Memory.Tree} (hk : X.kids[(calls en).length]? = some k) :
    ∃ post, X.T.pops X.W.core X.rd = (X.pops ++ X.popsOf en) ++ k.pops X.W.core X.rd ++ post := by
  obtain ⟨post, hpost⟩ := hX.pplace
  obtain ⟨r, hr⟩ := hpfx
  have hkps : (X.kps.drop (calls en).length).headD [] = k.pops X.W.core X.rd := by
    unfold kps
    rw [popsKids_get _ _ _ _ k hk]
    rfl
  refine ⟨splice X.rd X.σ r (X.kps.drop (calls (en ++ [e])).length) ++ post, ?_⟩
  rw [hpost, ← hr, popsOf, splice_append, ← popsOf, popsOf_snoc_call en he, hkps]
  simp

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.WInv.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.WInv.call

/-- info: 'LeanVM.Compiler.Complete.IW.Ok.kid_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.Ok.kid_place

/-- info: 'LeanVM.Compiler.Complete.IW.Ok.kid_pplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.Ok.kid_pplace
