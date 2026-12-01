module

public import X86.Cfg.TsoRed3Ext
public import X86.Cfg.TsoRed3FlushLag

/-!
# The reduction from x86-TSO, under local external calls that leave running threads (`tsoReduction3`)

The simulation's step (`OneStepSimB`) now also carries `BufRun` (every nonempty buffer belongs to a running thread),
which every TSO move keeps when external calls leave other running threads (`move_bufRun`). Its cases: a flush of
an owned entry (`Coupled3.flush_owned`), of a lagging entry (`flushLagCase`), a step of a lagging thread
(`execLagCase`), and an enabled step of a thread that does not lag: unlocked (`inStep_unlocked`), locked
(`inStep_locked`) or an external call (`inStep_ext`). The induction is `TsoRed3Sim`'s with `BufRun` carried.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem bufRun_toT (σ : CState) : BufRun σ.toT := fun _ h ↦ absurd rfl h

theorem bufRun_setMemBuf {τ : TState} (hbr : BufRun τ) {i : Nat} (hne : τ.buf i ≠ []) (m : DataMem)
    (b : List Entry) : BufRun (τ.setMemBuf m i b) := fun k hk ↦ by
  by_cases hki : k = i
  · subst hki; exact hbr k hne
  · exact hbr k (by rw [← setBuf_ne τ.buf b hki]; exact hk)

variable [Host]

/-- **One step of the simulation, `BufRun` carried.** -/
def OneStepSimB (O : Oracle) (Q : CState × Ghost → Prop) (Qd : CState → Prop) (G : CState × Ghost → Prop) : Prop :=
  ∀ x mid, dstep3 O x mid → (∀ m, mid m → G m) →
    ∀ τ l y N, BufRun τ → Coupled3 O τ x l y → BufBelow τ N → NoQX O Q τ x →
      tstep O τ fun τ' ↦ BufRun τ' ∧ Next O Q Qd x y τ N mid τ'

/-- **Every enabled move keeps `BufRun`** when external calls leave other running threads. -/
theorem move_bufRun {O : Oracle} (hkr : KeepsRunning O) {τ : TState} (hbr : BufRun τ) {mv : Move}
    (hen : enabled O τ mv) {P : TState → Prop} (h : move O τ mv P) : move O τ mv fun τ' ↦ BufRun τ' ∧ P τ' := by
  cases mv with
  | flush i =>
    obtain ⟨e, es, hi⟩ : ∃ e es, τ.buf i = e :: es := by
      cases hb : τ.buf i with
      | nil => exact absurd hb hen
      | cons e es => exact ⟨e, es, rfl⟩
    have br := bufRun_setMemBuf hbr hen
    change tflush τ i P at h
    show tflush τ i fun τ' ↦ BufRun τ' ∧ P τ'
    unfold tflush at h ⊢
    rw [hi] at h ⊢
    exact ⟨fun ha ↦ ⟨(h.1 ha).1, br _ _, (h.1 ha).2⟩, fun hna ↦ ⟨fun he ↦ ⟨br _ _, (h.2 hna).1 he⟩,
      fun p b hp ↦ ⟨((h.2 hna).2 p b hp).1, br _ _, ((h.2 hna).2 p b hp).2⟩⟩⟩
  | exec j =>
    change texec O τ j P at h
    show texec O τ j fun τ' ↦ BufRun τ' ∧ P τ'
    intro t ht hs
    obtain ⟨h1, h2, h3⟩ := h t ht hs
    obtain ⟨t', ht', _, hor⟩ := hen
    rw [ht] at ht'
    cases ht'
    refine ⟨fun hx ↦ ⟨(h1 hx).1, fun σ' hc ↦ ⟨fun k hk ↦ ?_, (h1 hx).2 σ' hc⟩⟩,
      fun hx hlk ↦ step1_imp (h2 hx hlk) fun s' hp ↦ ⟨fun k hk ↦ ?_, hp⟩,
      fun hx hlk ↦ step1_imp (h3 hx hlk) fun s' ⟨hk, hp⟩ ↦ ⟨hk, fun k hk' ↦ ?_, hp⟩⟩
    · have hbj : τ.buf j = [] := hor.resolve_right fun h ↦ h.1 hx
      change (if (τ.c.threads k).isSome then τ.buf k else []) ≠ [] at hk
      split at hk
      · obtain ⟨tk, htk, hsk⟩ := hbr k hk
        have hkj : k ≠ j := fun h ↦ by rw [h, hbj] at hk; exact hk rfl
        exact ⟨tk, hkr _ _ _ _ hc k hkj tk htk hsk, hsk⟩
      · exact absurd rfl hk
    · obtain ⟨tk, htk, hsk⟩ := hbr k hk
      by_cases hkj : k = j
      · subst hkj
        exact ⟨{ t with cpu := s'.data, pc := s'.pc }, by simp [CState.after, setThread], hs⟩
      · exact ⟨tk, by simp [CState.after, setThread, hkj, htk], hsk⟩
    · by_cases hkj : k = j
      · subst hkj
        exact ⟨{ t with cpu := s'.data, pc := s'.pc }, by simp [TState.exec, setThread], hs⟩
      · obtain ⟨tk, htk, hsk⟩ := hbr k (by rw [← setBuf_ne τ.buf _ hkj]; exact hk')
        exact ⟨tk, by simp [TState.exec, setThread, hkj, htk], hsk⟩

/-- **The simulation's step.** -/
theorem oneStepB (hF : KrakenFrame) (hC : KrakenFrameConv) (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores)
    {O : Oracle} (hkr : KeepsRunning O) {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G) :
    OneStepSimB O Q Qd G := by
  intro x mid ht hm τ l y N hbr hc hb hg
  refine ⟨hc.enabled_exists ht.1, fun mv hmv ↦ move_bufRun hkr hbr hmv ?_⟩
  cases mv with
  | flush i =>
    obtain ⟨e, es, hi⟩ : ∃ e es, τ.buf i = e :: es := by
      cases h : τ.buf i with
      | nil => exact absurd h hmv
      | cons e es => exact ⟨e, es, rfl⟩
    by_cases hop : ownedPrefix x.2 i (τ.buf i) = []
    · exact flushLagCase hK hS hQ hG x mid ht hm τ l y N hc hb hg i e es hi hop
    · rw [hi] at hop
      refine tflush_imp (hc.flush_owned hb hi (ownedEntry_of_ownedPrefix_ne hop)) fun τ' ⟨hc', hb', hlt⟩ ↦ ?_
      exact .inr ⟨x, l, y, hc', .inl ⟨rfl, .inr ⟨rfl, hb', hlt⟩⟩⟩
  | exec j =>
    by_cases hj : lagOf j l = []
    · intro t ht' hs
      obtain ⟨t1, ht1, _, hor⟩ := hmv
      rw [ht'] at ht1
      cases ht1
      refine ⟨fun hx ↦ ?_, fun hx hlk ↦ ?_,
        fun hx hlk ↦ inStep_unlocked hF hC hK hS hQ hG ht hm hc hb hg hj ht' hs hx hlk⟩
      · exact inStep_ext hF hC hK hS hkr hQ hG ht hm hc hb hg hbr (hor.resolve_right fun h ↦ h.1 hx) ht' hs hx
      · refine inStep_locked hF hC hK hS hQ hG ht hm hc hb hg (hor.resolve_right fun h ↦ ?_) ht' hs hx hlk
        rw [hlk] at h
        exact Bool.noConfusion h.2
    · obtain ⟨t, ht', hs, hor⟩ := hmv
      have hne : τ.buf j ≠ [] := fun h ↦ by
        have h' := hc.buf j
        rw [h] at h'
        exact hj (List.append_eq_nil_iff.mp h'.symm).2
      obtain ⟨hx, hlk⟩ := hor.resolve_left hne
      intro t1 ht1 _
      rw [ht'] at ht1
      cases ht1
      refine ⟨fun h ↦ absurd h hx, fun _ h ↦ ?_,
        fun _ _ ↦ execLagCase hF hK hS hQ hG x mid ht hm τ l y N hc hb hg j hj t ht' hs hx hlk⟩
      rw [hlk] at h
      cases h

/-- **The tracked goal**: a coupling from a state of the derivation whose replay passes through `Q`, every nonempty
buffer a running thread's, the buffers empty from some thread on. -/
def TsoGoalT (O : Oracle) (Q : CState × Ghost → Prop) (τ : TState) : Prop :=
  ∃ x l y, Coupled3 O τ x l y ∧ DEventually3 O Q x ∧ ¬ NoQ O Q x l y ∧ BufRun τ ∧ ∃ N, BufBelow τ N

/-- The inner induction, at a fixed SC state, `BufRun` carried. -/
theorem reductionB_inner {O : Oracle} {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hstep : OneStepSimB O Q Qd G) (hEG : ∀ x, DEventually3 O Q x → G x) {x : CState × Ghost}
    {mid : CState × Ghost → Prop} (ht : dstep3 O x mid) (hm : ∀ m, mid m → DEventually3 O Q m)
    (ih : ∀ m, mid m → ∀ x', (x' = m ∨ Relation.TransGen (Succ (dstep3 O) Q) x' m) → ∀ τ l y N,
      BufRun τ → Coupled3 O τ x' l y → BufBelow τ N →
        TEventually O (fun τ ↦ TsoGoal3 O Qd τ ∨ TsoGoalT O Q τ) τ) :
    ∀ y, Acc (Succ (dstep3 O) Q) y → ∀ n τ l N, BufRun τ → Coupled3 O τ x l y → BufBelow τ N →
      bufTotal τ N = n → TEventually O (fun τ ↦ TsoGoal3 O Qd τ ∨ TsoGoalT O Q τ) τ := by
  intro y hy
  induction hy with
  | intro y _ ihy =>
    intro n
    induction n using Nat.strongRecOn with
    | _ n ihn =>
      intro τ l N hbr hc hb hn
      by_cases hg : NoQX O Q τ x
      · refine .step τ _ (hstep x mid ht (fun m h ↦ hEG m (hm m h)) τ l y N hbr hc hb hg) fun τ' ⟨hbr', hn'⟩ ↦ ?_
        rcases hn' with hg' | ⟨x', l', y', hc', ⟨rfl, ⟨⟨N', hb'⟩, hs⟩ | ⟨rfl, hb', hlt⟩⟩ | ⟨⟨N', hb'⟩, htg | hmid⟩⟩
        · exact .done _ (.inl hg')
        · exact ihy y' hs _ τ' l' N' hbr' hc' hb' rfl
        · exact ihn _ (hn ▸ hlt) τ' l' N hbr' hc' hb' rfl
        · cases htg with
          | single h => exact ih x' (h.2 mid ht) x' (.inl rfl) τ' l' y' N' hbr' hc' hb'
          | tail hrc hsc => exact ih _ (hsc.2 mid ht) x' (.inr hrc) τ' l' y' N' hbr' hc' hb'
        · exact ih x' hmid x' (.inl rfl) τ' l' y' N' hbr' hc' hb'
      · refine .done _ (.inr ?_)
        obtain ⟨l1, y1, hc1, hn1⟩ : ∃ l1 y1, Coupled3 O τ x l1 y1 ∧ ¬ NoQ O Q x l1 y1 :=
          Classical.byContradiction fun h ↦ hg fun l1 y1 hc1 ↦ Classical.byContradiction fun hn ↦ h ⟨l1, y1, hc1, hn⟩
        exact ⟨x, l1, y1, hc1, .step _ mid ht hm, hn1, hbr, N, hb⟩

/-- The outer induction, on the derivation at the SC state, `BufRun` carried. -/
theorem reductionB_outer {O : Oracle} {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hstep : OneStepSimB O Q Qd G) (hEG : ∀ x, DEventually3 O Q x → G x) {x : CState × Ghost}
    (he : DEventually3 O Q x) :
    ∀ x', (x' = x ∨ Relation.TransGen (Succ (dstep3 O) Q) x' x) → ∀ τ l y N,
      BufRun τ → Coupled3 O τ x' l y → BufBelow τ N →
        TEventually O (fun τ ↦ TsoGoal3 O Qd τ ∨ TsoGoalT O Q τ) τ := by
  induction he with
  | done x hq =>
    intro x' hr τ l y N hbr hc hb
    rcases hr with rfl | htg
    · exact .done _ (.inr ⟨x', l, y, hc, .done _ hq, fun h ↦ h [] l x' rfl (.nil _) hc.replay hq, hbr, N, hb⟩)
    · cases htg with
      | single h => exact (h.1 hq).elim
      | tail _ hsc => exact (hsc.1 hq).elim
  | step x mid ht hm ih =>
    intro x' hr τ l y N hbr hc hb
    rcases hr with rfl | htg
    · by_cases hg : NoQX O Q τ x'
      · exact reductionB_inner hstep hEG ht hm ih y (hc.acc_end (hc.noQ hg) (.step _ mid ht hm)) _ τ l N hbr hc hb
          rfl
      · refine .done _ (.inr ?_)
        obtain ⟨l1, y1, hc1, hn1⟩ : ∃ l1 y1, Coupled3 O τ x' l1 y1 ∧ ¬ NoQ O Q x' l1 y1 :=
          Classical.byContradiction fun h ↦ hg fun l1 y1 hc1 ↦ Classical.byContradiction fun hn ↦ h ⟨l1, y1, hc1, hn⟩
        exact ⟨x', l1, y1, hc1, .step _ mid ht hm, hn1, hbr, N, hb⟩
    · cases htg with
      | single h => exact ih x' (h.2 mid ht) x' (.inl rfl) τ l y N hbr hc hb
      | tail hrc hsc => exact ih _ (hsc.2 mid ht) x' (.inr hrc) τ l y N hbr hc hb

/-- **The tracked reduction**: what the disciplined SC machine inevitably reaches (`Q`, on SC states with a ghost),
the x86-TSO machine inevitably reaches on a coupling from a state of the derivation, or a coupling passes through
`Qd`. The re-replays after a locked or external step are disciplined in `G`, which steps on outside `Qd`
(`ClosedOut`) and holds the derivation's states. -/
theorem tsoReductionT {O : Oracle} (hkr : KeepsRunning O) (hF : KrakenFrame) (hC : KrakenFrameConv)
    (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {Q : CState × Ghost → Prop} {Qd : CState → Prop}
    {G : CState × Ghost → Prop} (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G)
    (hEG : ∀ x, DEventually3 O Q x → G x) {σ : CState} {g : Ghost} (h : DEventually3 O Q (σ, g)) :
    TEventually O (fun τ ↦ TsoGoal3 O Qd τ ∨ TsoGoalT O Q τ) σ.toT :=
  reductionB_outer (oneStepB hF hC hK hS hkr hQ hG) hEG h _ (.inl rfl) σ.toT [] (σ, g) 0 (bufRun_toT σ)
    (coupled3_toT O σ g) fun _ _ ↦ rfl

/-- **The reduction theorem** for an oracle whose calls leave other running threads. -/
theorem tsoReduction3 {O : Oracle} (hkr : KeepsRunning O) : TsoReduction3 O :=
  fun hF hC hK hS Q σ g h ↦ eventually_weaken _ _ _ _ (fun τ hτ ↦ by
      rcases hτ with hτ | ⟨x, l, y, hc, -, hn, -⟩
      · exact hτ
      · exact Classical.byContradiction fun hno ↦ hn fun l1 l2 z h1 h2 h3 hq ↦
          hno ⟨x, l, y, hc, l1, l2, z, h1, h2, h3, hq⟩)
    (tsoReductionT hkr hF hC hK hS (Q := QG Q) (Qd := Q) (fun _ h ↦ h) (closedOut_eventually O _) (fun _ h ↦ h) h)

end

end X86.Conc
