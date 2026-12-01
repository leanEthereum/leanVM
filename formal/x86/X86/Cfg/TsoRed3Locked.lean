module

public import X86.Cfg.TsoRed3Reghost

/-!
# The reduction, a locked step of a thread that does not lag (case 6)

With its buffer empty the thread sees memory, so its locked TSO step has only its disciplined SC step's outcomes
(`frame_outcome`), which the derivation follows to `(σ', g')`. The coupling's replay, of other threads (which read
none of the bytes the step writes, its own and shared ones), is transported to `(σ', g)`: a coupling of the TSO
state after the step (`Coupled3.locked_fallback`). Replayed again under `g'` (`Replay.reghost`), either a node is in
`Q`, which is the goal by that coupling, or the coupling holds at `(σ', g')` (`Coupled3.reghost`), a state of the
derivation. The step's outcomes through the SC step (`Coupled3.locked_outcome`) also give its frame on TSO memory:
it changes only the thread's and shared bytes (`Coupled3.locked_frame`).
-/

namespace X86.Conc

open Std

@[expose] public section

theorem not_movable_thread {j k : Nat} (hk : k ≠ j) : ¬ Movable j (.thread k) := by
  rintro (h | h | h)
  · exact hk (Owner.thread.inj h)
  · cases h
  · cases h

/-- A locked step's ghost keeps every other thread's bytes. -/
theorem LockedGhost.own_iff {g g' : Ghost} {j : Nat} (h : LockedGhost g g' j) (p : BitVec 64) {k : Nat}
    (hk : k ≠ j) : g'.own p = .thread k ↔ g.own p = .thread k := by
  constructor
  · intro h'
    refine Classical.byContradiction fun hn ↦ ?_
    exact not_movable_thread hk (h' ▸ (h.1 p (by rw [h']; exact fun e ↦ hn e.symm)).2)
  · intro h0
    refine Classical.byContradiction fun hn ↦ ?_
    exact not_movable_thread hk (h0 ▸ (h.1 p (by rw [h0]; exact hn)).1)

variable [Host]

/-- **A locked step of a thread whose buffer is empty**, through its disciplined SC step (`frame_outcome`): the SC
thread, the bytes it accesses (`accOf`) the same in SC and TSO memory, and each TSO outcome `s'` from an SC outcome
`s0` on those bytes, TSO memory elsewhere. -/
theorem Coupled3.locked_outcome (hF : KrakenFrame) (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle}
    {x : CState × Ghost} {mid : CState × Ghost → Prop} (ht : dstep3 O x mid) {τ : TState} {l : List (Nat × Entry)}
    {y : CState × Ghost} (hc : Coupled3 O τ x l y) {j : Nat} (hbj : τ.buf j = []) {t : Thread}
    (htj : τ.c.threads j = some t) (hs : t.status = .run) (hx : ¬ O.isExt t.pc) (hlk : lockedAt t.pc = true) :
    ∃ d, lagOf j l = [] ∧ x.1.threads j = some (t.withDmem d) ∧
      (∀ p, accOf x.2 j t p → x.1.mem[p]? = τ.c.mem[p]?) ∧
      step1 Host.exe (t.view τ.c.mem) fun s' ↦ Kept τ.c.mem s'.data.dmem ∧ ∃ s0,
        Outcome (t.view (restrictTo x.1.mem (accOf x.2 j t))) s0 ∧
        ((∀ p, s0.data.dmem[p]? ≠ (restrictTo x.1.mem (accOf x.2 j t))[p]? →
          x.2.own p = .thread j ∨ x.2.own p = .shared) ∧
        ∃ g', LockedGhost x.2 g' j ∧ mid (x.1.after j (t.withDmem d)
          ⟨{ s0.data with dmem := liftView x.1.mem (accOf x.2 j t) s0.data.dmem }, s0.pc⟩, g')) ∧
        s0.pc = s'.pc ∧ { s'.data with dmem := s0.data.dmem } = s0.data ∧
        (∀ p, accOf x.2 j t p → s'.data.dmem[p]? = s0.data.dmem[p]?) ∧
        (∀ p, ¬ accOf x.2 j t p → s'.data.dmem[p]? = τ.c.mem[p]?) ∧
        ∀ p, ¬ accOf x.2 j t p → s0.data.dmem[p]? = none := by
  have hj : lagOf j l = [] := by
    have h := hc.buf j
    rw [hbj] at h
    exact (List.append_eq_nil_iff.mp h.symm).2
  have hxy : y.1.threads j = x.1.threads j := hc.replay.threads_of_not_mem (hc.not_mem_of_lagOf hj)
  obtain ⟨t', hyt, ht'⟩ := normThreads_some_at (congrFun hc.threads j) htj
  generalize t'.cpu.dmem = d at ht'
  subst ht'
  have hxt : x.1.threads j = some (t.withDmem d) := hxy ▸ hyt
  have hview : τ.view j = τ.c.mem := by rw [TState.view, hbj]; rfl
  have hsc : step1 Host.exe (t.view (restrictTo x.1.mem (accOf x.2 j t))) fun s ↦
      (∀ p, s.data.dmem[p]? ≠ (restrictTo x.1.mem (accOf x.2 j t))[p]? →
        x.2.own p = .thread j ∨ x.2.own p = .shared) ∧
      ∃ g', LockedGhost x.2 g' j ∧
        mid (x.1.after j (t.withDmem d)
          ⟨{ s.data with dmem := liftView x.1.mem (accOf x.2 j t) s.data.dmem }, s.pc⟩, g') :=
    ((ht.2 j ⟨_, hxt, hs⟩).1 _ hxt hs).2.1 hx hlk
  have hag : ∀ p, accOf x.2 j t p → x.1.mem[p]? = τ.c.mem[p]? := fun p hp ↦
    hview ▸ hc.inStep_view hj t p hp
  refine ⟨d, hj, hxt, hag, step1_imp (hK _ _ (frame_outcome hF (combines_restrict hag) hsc))
    fun s' ⟨hkept, s0, ho, hP, hpc, hdat, hcb⟩ ↦ ⟨hkept, s0, ho, hP, hpc, hdat, fun p hp ↦ ?_, fun p hp ↦ ?_,
      fun p hp ↦ ?_⟩⟩
  · have h := hcb.2 p
    change s'.data.dmem[p]? = s0.data.dmem[p]?.or (restrictTo τ.c.mem fun p ↦ ¬ accOf x.2 j t p)[p]? at h
    rw [h, getElem?_restrictTo_of_not (A := fun p ↦ ¬ accOf x.2 j t p) fun h ↦ h hp, Option.or_none]
  · have h := hcb.2 p
    change s'.data.dmem[p]? = s0.data.dmem[p]?.or (restrictTo τ.c.mem fun p ↦ ¬ accOf x.2 j t p)[p]? at h
    rw [h, ExtHashMap.getElem?_eq_none fun h ↦ hp (mem_restrictTo (ho.dom hS h)).1, Option.none_or,
      getElem?_restrictTo_of (A := fun p ↦ ¬ accOf x.2 j t p) hp]
  · exact ExtHashMap.getElem?_eq_none fun h ↦ hp (mem_restrictTo (ho.dom hS h)).1

/-- **A locked step's frame**: a byte of TSO memory it changes is the thread's or shared. -/
theorem Coupled3.locked_frame (hF : KrakenFrame) (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores)
    {O : Oracle} {x : CState × Ghost} {mid : CState × Ghost → Prop} (ht : dstep3 O x mid) {τ : TState}
    {l : List (Nat × Entry)} {y : CState × Ghost} (hc : Coupled3 O τ x l y) {j : Nat} (hbj : τ.buf j = [])
    {t : Thread} (htj : τ.c.threads j = some t) (hs : t.status = .run) (hx : ¬ O.isExt t.pc)
    (hlk : lockedAt t.pc = true) :
    step1 Host.exe (t.view τ.c.mem) fun s' ↦
      ∀ p, s'.data.dmem[p]? ≠ τ.c.mem[p]? → x.2.own p = .thread j ∨ x.2.own p = .shared := by
  obtain ⟨d, -, -, hag, h2⟩ := hc.locked_outcome hF hK hS ht hbj htj hs hx hlk
  refine step1_imp h2 fun s' ⟨_, s0, _, ⟨hwr0, _⟩, _, _, hsa, hsn, _⟩ p hne ↦ ?_
  by_cases ha : accOf x.2 j t p
  · refine hwr0 p fun h ↦ hne ?_
    rw [hsa p ha, h, getElem?_restrictTo_of ha, hag p ha]
  · exact absurd (hsn p ha) hne

/-- **Case 6, locked**: a locked step of a thread whose buffer is empty. -/
theorem inStep_locked (hF : KrakenFrame) (hC : KrakenFrameConv) (hK : TsoReduction.KrakenKeeps)
    (hS : KrakenStores) {O : Oracle} {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G) {x : CState × Ghost} {mid : CState × Ghost → Prop}
    (ht : dstep3 O x mid) (hm : ∀ m, mid m → G m) {τ : TState} {l : List (Nat × Entry)}
    {y : CState × Ghost} {N : Nat} (hc : Coupled3 O τ x l y) (hb : BufBelow τ N) (hg : NoQX O Q τ x) {j : Nat}
    (hbj : τ.buf j = []) {t : Thread} (htj : τ.c.threads j = some t) (hs : t.status = .run)
    (hx : ¬ O.isExt t.pc) (hlk : lockedAt t.pc = true) :
    step1 Host.exe (t.view τ.c.mem) fun s' ↦ Next O Q Qd x y τ N mid { τ with c := τ.c.after j t s' } := by
  obtain ⟨d, hj, -, -, h2⟩ := hc.locked_outcome hF hK hS ht hbj htj hs hx hlk
  have hnj := hc.not_mem_of_lagOf hj
  have hok : ∀ k e, (k, e) ∈ l → OkEntry x.2 k e := hc.replay.ok ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩)
  refine step1_imp h2 fun s' ⟨hkept, s0, ho, ⟨hwr0, g', hlg, hmid⟩, hpc, hdat, hsa, hsn, hs0n⟩ ↦ ?_
  have hacc : ∀ p, x.2.own p = .thread j ∨ x.2.own p = .ro ∨ x.2.own p = .shared → accOf x.2 j t p := by
    rintro p (h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, .inl hlk⟩)
  have hLa : ∀ p, accOf x.2 j t p → (liftView x.1.mem (accOf x.2 j t) s0.data.dmem)[p]? = s0.data.dmem[p]? :=
    fun p hp ↦ by
      rw [liftView, ExtHashMap.getElem?_union,
        getElem?_restrictTo_of_not (A := fun p ↦ ¬ accOf x.2 j t p) fun h ↦ h hp, Option.or_none]
  have hLn : ∀ p, ¬ accOf x.2 j t p → (liftView x.1.mem (accOf x.2 j t) s0.data.dmem)[p]? = x.1.mem[p]? :=
    fun p hp ↦ by
      rw [liftView, ExtHashMap.getElem?_union, hs0n p hp, Option.none_or,
        getElem?_restrictTo_of (A := fun p ↦ ¬ accOf x.2 j t p) hp]
  have hkept0 : Kept (restrictTo x.1.mem (accOf x.2 j t)) s0.data.dmem := (ho.2 _ (hK _ _ ho.1)).1
  -- the replay transported to the SC state after the step, under the old ghost
  have hdr := hc.replay.disc ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩) hc.firstOk
  obtain ⟨uN, hrN, -, hdN, -, hthN, htjN, -, hmemN⟩ := DReplay.transport hF hC hK hS (R := fun k ↦ k ≠ j)
    (u0 := (x.1.after j (t.withDmem d)
      ⟨{ s0.data with dmem := liftView x.1.mem (accOf x.2 j t) s0.data.dmem }, s0.pc⟩, x.2)) (w0 := x)
    (fun p hp ↦ by
      show (liftView x.1.mem (accOf x.2 j t) s0.data.dmem)[p]? = _ ∨ _
      by_cases ha : accOf x.2 j t p
      · rw [hLa p ha]
        by_cases he : s0.data.dmem[p]? = (restrictTo x.1.mem (accOf x.2 j t))[p]?
        · exact .inl (by rw [he, getElem?_restrictTo_of ha])
        · rcases hwr0 p he with h | h
          · exact .inr (.inl ⟨j, fun h ↦ h rfl, h⟩)
          · refine .inr (.inr ⟨h, ?_⟩)
            show p ∈ liftView x.1.mem (accOf x.2 j t) s0.data.dmem
            rw [ExtHashMap.mem_iff_isSome_getElem?, hLa p ha]
            exact hkept0 p (by
              change ((restrictTo x.1.mem (accOf x.2 j t))[p]?).isSome
              rw [getElem?_restrictTo_of ha]
              exact ExtHashMap.mem_iff_isSome_getElem?.mp hp)
      · exact .inl (hLn p ha))
    hdr (fun k e h hk ↦ hnj e (hk ▸ h)) (x.1.after j (t.withDmem d)
      ⟨{ s0.data with dmem := liftView x.1.mem (accOf x.2 j t) s0.data.dmem }, s0.pc⟩, x.2) rfl rfl (fun _ _ ↦ rfl)
    (fun k hk ↦ by
      show Option.map Thread.norm (setThread x.1.threads j _ k) = Option.map Thread.norm (x.1.threads k)
      simp only [setThread, hk, ↓reduceIte])
    (fun p ↦ .inr ⟨rfl, rfl⟩)
  -- the coupling there
  have hc0 : Coupled3 O { τ with c := τ.c.after j t s' } (x.1.after j (t.withDmem d)
      ⟨{ s0.data with dmem := liftView x.1.mem (accOf x.2 j t) s0.data.dmem }, s0.pc⟩, x.2) l uN := by
    refine ⟨hrN, hc.live, fun p ↦ ?_, ?_, fun i p ho ↦ ?_, hc.buf, hc.first, fun k e hm ↦ ?_,
      fun k e he p hp ↦ ?_⟩
    · show (liftView x.1.mem (accOf x.2 j t) s0.data.dmem)[p]? = (armOf x.2 τ.buf p).or s'.data.dmem[p]?
      by_cases ha : accOf x.2 j t p
      · rw [hLa p ha, hsa p ha, armOf_of_not hbj, Option.none_or]
        intro k hk h
        rcases ha with h' | h' | ⟨h', _⟩ <;> rw [h'] at h
        · exact hk (Owner.thread.inj h).symm
        · cases h
        · cases h
      · rw [hLn p ha, hsn p ha, hc.mem p]
        rfl
    · funext k
      by_cases hk : k = j
      · subst hk
        show Option.map Thread.norm (uN.1.threads k) = _
        rw [htjN k hnj]
        exact norm_setThread_after hpc hdat
      · show Option.map Thread.norm (uN.1.threads k) = Option.map Thread.norm (setThread τ.c.threads j _ k)
        simp only [setThread, hk, ↓reduceIte]
        exact (hthN k hk).trans (congrFun hc.threads k)
    · show _ = (bufMem (τ.buf i) s'.data.dmem)[p]?
      by_cases hi : i = j
      · rw [hi] at ho
        have hnl : ∀ ie ∈ l, p ∉ ie.2.bytes := fun ie hie hp ↦ by
          rcases (hok ie.1 ie.2 hie).bytes hp with h | h <;> rw [ho] at h
          · exact hnj ie.2 (by rw [Owner.thread.inj h]; exact hie)
          · cases h
        rw [hrN.getElem?_of_not_mem hK hS hnl, hi, hbj]
        show (liftView x.1.mem (accOf x.2 j t) s0.data.dmem)[p]? = s'.data.dmem[p]?
        rw [hLa p (.inl ho), hsa p (.inl ho)]
      · have ha : ¬ accOf x.2 j t p := by
          rintro (h | h | ⟨h, _⟩) <;> rw [ho] at h
          · exact hi (Owner.thread.inj h)
          · cases h
          · cases h
        rw [getElem?_bufMem_congr _ (hsn p ha)]
        rcases hmemN p with h | ⟨h1, h2⟩
        · rw [h]; exact hc.view i p ho
        · rw [h1]
          show (liftView x.1.mem (accOf x.2 j t) s0.data.dmem)[p]? = _
          rw [hLn p ha, ← h2]
          exact hc.view i p ho
    · have hk : k ≠ j := fun h ↦ hnj e (h ▸ hm)
      rw [hdN k hk]
      exact hc.dirty k e hm
    · exact ExtHashMap.mem_iff_isSome_getElem?.mpr
        (hkept p (ExtHashMap.mem_iff_isSome_getElem?.mp (hc.mapped k e he p hp)))
  -- replayed again under the new ghost
  have hown' : ∀ p k, k ≠ j → (g'.own p = .thread k ↔ x.2.own p = .thread k) := fun p _ hk ↦ hlg.own_iff p hk
  rcases Replay.reghost hF hC hK hS hG hrN (_, g') rfl (hm _ hmid) (fun k e l1 l2 hl hl1 ↦ by
      have hk : k ≠ j := fun h ↦ hnj e (by rw [hl, ← h]; simp)
      exact .inl (by rw [OwnedEntry.congr' (hown' · k hk)]; exact hc.first k e l1 l2 hl hl1))
    with ⟨l1, l2, z, hl, r1, r2, hz⟩ | ⟨vN, rv, hvN, hall⟩
  · exact .inl ⟨_, l, uN, hc0, l1, l2, z, hl, r1, r2, hz⟩
  · refine .inr ⟨_, l, vN, hc0.reghost hK hS hbj (x' := (_, g')) rfl (fun k hk ↦ .inl (hown' · k hk)) rv hvN
      (fun k e h ↦ (hall k e h).1) (fun k e h ↦ (hall k e h).2) hnj fun p hp ↦ ?_, .inr ⟨⟨N, hb⟩, .inr hmid⟩⟩
    show (liftView x.1.mem (accOf x.2 j t) s0.data.dmem)[p]? = (bufMem (τ.buf j) s'.data.dmem)[p]?
    rw [hbj]
    show _ = s'.data.dmem[p]?
    by_cases ha : accOf x.2 j t p
    · rw [hLa p ha, hsa p ha]
    · exfalso
      have hne : g'.own p ≠ x.2.own p := fun h ↦ ha (hacc p (.inl (h ▸ hp)))
      rcases (hlg.1 p hne).1 with h | h | h
      · exact ha (hacc p (.inl h))
      · exact ha (hacc p (.inr (.inr h)))
      · exact ha (hacc p (.inr (.inl h)))

end

end X86.Conc
