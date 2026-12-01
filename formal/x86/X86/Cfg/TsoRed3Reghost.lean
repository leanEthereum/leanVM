module

public import X86.Cfg.TsoRed3InStep

/-!
# The reduction's kit: a replay under the ghost a locked step or an external call picked

A locked step or an external call of thread `j` moves the derivation to `(σ', g')`, `g'` its choice of ownership.
The coupling's replay, transported to `(σ', g)` (the old ghost, `DReplay.transport`), is replayed again under `g'` on
the same machine states (`Replay.reghost`): each step's view under `g'` restricts the same memory, so its outcome has
a twin there (`outcome_transfer`) as long as the derivation steps, that is until a state in `Q`. Either a node of the
`g`-replay is in `Q`, or the `g'`-replay ends on the same machine state, every entry disciplined under `g'` and every
replayed thread dirty; then the coupling holds under `g'` too (`Coupled3.reghost`), as `g'` keeps every other thread's
bytes.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem OkEntry.congr {g g' : Ghost} (h : g'.own = g.own) {i : Nat} {e : Entry} :
    OkEntry g' i e ↔ OkEntry g i e := by
  unfold OkEntry OwnedEntry
  rw [h]

theorem OwnedEntry.congr' {g g' : Ghost} {k : Nat} (h : ∀ p, g'.own p = .thread k ↔ g.own p = .thread k)
    {e : Entry} : OwnedEntry g' k e ↔ OwnedEntry g k e :=
  ⟨fun h' p hp ↦ (h p).mp (h' p hp), fun h' p hp ↦ (h p).mpr (h' p hp)⟩

theorem ownedPrefix_congr' {g g' : Ghost} {k : Nat} (h : ∀ p, g'.own p = .thread k ↔ g.own p = .thread k)
    (b : List Entry) : ownedPrefix g' k b = ownedPrefix g k b := by
  unfold ownedPrefix
  congr 1
  funext e
  exact decide_eq_decide.mpr (OwnedEntry.congr' h)

/-- The buffered value a coupling's memory puts first at `p`. -/
noncomputable def armOf (g : Ghost) (b : Nat → List Entry) (p : BitVec 64) : Option UInt8 :=
  match g.own p with
  | .thread k => bufGet (ownedPrefix g k (b k)) p
  | _ => none

theorem armOf_of_thread {g : Ghost} {b : Nat → List Entry} {p : BitVec 64} {k : Nat} (h : g.own p = .thread k) :
    armOf g b p = bufGet (ownedPrefix g k (b k)) p := by
  unfold armOf
  rw [h]

theorem armOf_of_not {g : Ghost} {b : Nat → List Entry} {j : Nat} (hb : b j = []) {p : BitVec 64}
    (h : ∀ k, k ≠ j → g.own p ≠ .thread k) : armOf g b p = none := by
  unfold armOf
  cases ho : g.own p with
  | thread k =>
    by_cases hk : k = j
    · subst hk
      simp only [hb, ownedPrefix_nil, bufGet]
    · exact absurd ho (h k hk)
  | shared => rfl
  | ro => rfl
  | free => rfl

variable [Host]

theorem Replay.dirty_mono {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y)
    {k : Nat} (hk : x.2.dirty k = true) : y.2.dirty k = true := by
  induction h with
  | nil => exact hk
  | cons _ _ _ i _ _ hs _ ih =>
    refine ih ?_
    by_cases hki : k = i
    · subst hki; exact hs.dirty_self_of (.inl hk)
    · rw [hs.dirty_ne hki]; exact hk

/-- **A replay replayed again under another ghost**, on the same machine states, until a state in `Q`. -/
theorem Replay.reghost (hF : KrakenFrame) (hC : KrakenFrameConv) (hK : TsoReduction.KrakenKeeps)
    (hS : KrakenStores) {O : Oracle} {Q : CState → Prop} :
    ∀ {u uN : CState × Ghost} {l : List (Nat × Entry)}, Replay O u l uN → ∀ v : CState × Ghost, v.1 = u.1 →
      DEventually3 O (QG Q) v → FirstOk v.2 l →
      (∃ l1 l2 z, l = l1 ++ l2 ∧ Replay O u l1 z ∧ Replay O z l2 uN ∧ Q z.1) ∨
      (∃ vN, Replay O v l vN ∧ vN.1 = uN.1 ∧ ∀ k e, (k, e) ∈ l → OkEntry v.2 k e ∧ vN.2.dirty k = true) := by
  intro u uN l h
  induction h with
  | nil x => exact fun v hv _ _ ↦ .inr ⟨v, .nil v, hv, fun _ _ h ↦ by cases h⟩
  | cons u u1 uN i e l hs hr ih =>
    intro v hv hev hf
    by_cases hq : Q v.1
    · exact .inl ⟨[], _, u, rfl, .nil u, .cons _ _ _ _ _ _ hs hr, hv ▸ hq⟩
    obtain ⟨midv, htv, hmv⟩ : ∃ mid, dstep3 O v mid ∧ ∀ m, mid m → DEventually3 O (QG Q) m := by
      cases hev with
      | done _ h => exact absurd h hq
      | step _ mid ht hm => exact ⟨mid, ht, hm⟩
    have hsu := hs
    obtain ⟨t, s0, ht, hst, hx, hl, ho, rfl, rfl⟩ := hs
    have ht' : v.1.threads i = some t := hv ▸ ht
    have hsc := ((htv.2 i ⟨t, ht', hst⟩).1 t ht' hst).2.2 hx hl
    obtain ⟨s1, ho1, ⟨hok1, hmid1⟩, hpc, hdat, hent⟩ := outcome_transfer hF hC hS ho hsc fun p hp hp' ↦ by
      rw [getElem?_restrictTo_of (mem_restrictTo hp).1, getElem?_restrictTo_of (mem_restrictTo hp').1, hv]
    rw [hent] at hok1 hmid1
    have hrv : RStep O i (entryOf t (restrictTo u.1.mem (accOf u.2 i t)) s0.data.dmem) v
        (v.1.after i t ⟨{ s1.data with dmem := liftView v.1.mem (accOf v.2 i t) s1.data.dmem }, s1.pc⟩,
          { v.2 with dirty :=
            dexec.setDirty v.2 i t (entryOf t (restrictTo u.1.mem (accOf u.2 i t)) s0.data.dmem) }) :=
      ⟨t, s1, ht', hst, hx, hl, ho1, hent.symm, rfl⟩
    have hv1 : v.1.after i t ⟨{ s1.data with dmem := liftView v.1.mem (accOf v.2 i t) s1.data.dmem }, s1.pc⟩ =
        u.1.after i t ⟨{ s0.data with dmem := liftView u.1.mem (accOf u.2 i t) s0.data.dmem }, s0.pc⟩ := by
      have a : liftView v.1.mem (accOf v.2 i t) s1.data.dmem =
          v.1.mem ∪ (entryOf t (restrictTo u.1.mem (accOf u.2 i t)) s0.data.dmem).bytes := hrv.mem hK hS
      have b : liftView u.1.mem (accOf u.2 i t) s0.data.dmem =
          u.1.mem ∪ (entryOf t (restrictTo u.1.mem (accOf u.2 i t)) s0.data.dmem).bytes := hsu.mem hK hS
      have hL : liftView v.1.mem (accOf v.2 i t) s1.data.dmem =
          liftView u.1.mem (accOf u.2 i t) s0.data.dmem := by
        rw [a, b, hv]
      have hd2 : ({ s1.data with dmem := liftView u.1.mem (accOf u.2 i t) s0.data.dmem } : MachineData) =
          { s0.data with dmem := liftView u.1.mem (accOf u.2 i t) s0.data.dmem } :=
        (congrArg (fun d : MachineData ↦ { d with dmem := liftView u.1.mem (accOf u.2 i t) s0.data.dmem }) hdat).symm
      rw [hL, hd2, hpc, hv]
    have hf0 := hf i _ [] l rfl (by simp)
    have hdi : (v.1.after i t ⟨{ s1.data with dmem := liftView v.1.mem (accOf v.2 i t) s1.data.dmem }, s1.pc⟩,
        { v.2 with dirty :=
          dexec.setDirty v.2 i t (entryOf t (restrictTo u.1.mem (accOf u.2 i t)) s0.data.dmem) }).2.dirty i =
          true := by
      refine hrv.dirty_self_of ?_
      rcases hf0 with hn | hd
      · exact .inr (hok1.okEntry.shared_of_not_owned hn)
      · exact .inl hd
    rcases ih _ hv1 (hmv _ hmid1) (fun k e' l1 l2 hl' hl1 ↦ by
        by_cases hk : k = i
        · subst hk; exact .inr hdi
        · have := hf k e' (_ :: l1) l2 (by rw [hl']; rfl) fun ie hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm
            · exact Ne.symm hk
            · exact hl1 ie hm
          rw [OwnedEntry.congr hrv.own, hrv.dirty_ne hk]
          exact this) with ⟨l1, l2, z, hl', r1, r2, hz⟩ | ⟨vN, rv, hvN, hall⟩
    · exact .inl ⟨_ :: l1, l2, z, by rw [hl']; rfl, .cons _ _ _ _ _ _ hsu r1, r2, hz⟩
    · refine .inr ⟨vN, .cons _ _ _ _ _ _ hrv rv, hvN, fun k e' hm ↦ ?_⟩
      rcases List.mem_cons.mp hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hok1.okEntry, rv.dirty_mono hdi⟩
      · obtain ⟨h1, h2⟩ := hall k e' hm
        exact ⟨(OkEntry.congr hrv.own).mp h1, h2⟩

/-- **The coupling under the new ghost**: the coupling at `x0` with the `g`-replay, and the same machine state
`x'` with a ghost that keeps every other thread's bytes (or, for a thread with no buffer and no replayed step, gives it
bytes its TSO view holds as `x'` does), a `g'`-replay ending where the `g`-replay ends, its entries disciplined under
`g'` and its threads dirty, and `j`'s new bytes as `j`'s TSO view holds them. -/
theorem Coupled3.reghost (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {τ : TState}
    {x0 x' uN vN : CState × Ghost} {l : List (Nat × Entry)} (hc0 : Coupled3 O τ x0 l uN) {j : Nat}
    (hbj : τ.buf j = []) (hx : x'.1 = x0.1)
    (hown : ∀ k, k ≠ j → (∀ p, x'.2.own p = .thread k ↔ x0.2.own p = .thread k) ∨
      (τ.buf k = [] ∧ (∀ e, (k, e) ∉ l) ∧ ∀ p, (x0.2.own p = .thread k → x'.2.own p = .thread k) ∧
        (x'.2.own p = .thread k → x0.2.own p = .thread k ∨ x'.1.mem[p]? = (τ.view k)[p]?)))
    (hrv : Replay O x' l vN) (hv : vN.1 = uN.1) (hok : ∀ k e, (k, e) ∈ l → OkEntry x'.2 k e)
    (hd : ∀ k e, (k, e) ∈ l → vN.2.dirty k = true) (hnj : ∀ e, (j, e) ∉ l)
    (hviewj : ∀ p, x'.2.own p = .thread j → x'.1.mem[p]? = (τ.view j)[p]?) :
    Coupled3 O τ x' l vN where
  replay := hrv
  live := hx ▸ hc0.live
  mem p := by
    rw [hx, hc0.mem p]
    show (armOf x0.2 τ.buf p).or _ = (armOf x'.2 τ.buf p).or _
    have hnone : ∀ (g : Ghost) k, k ≠ j → τ.buf k = [] → g.own p = .thread k → armOf g τ.buf p = none :=
      fun g k _ hb ho ↦ by rw [armOf_of_thread ho, hb, ownedPrefix_nil]; rfl
    by_cases hp : ∃ k, k ≠ j ∧ x0.2.own p = .thread k
    · obtain ⟨k, hk, h0⟩ := hp
      rcases hown k hk with hi | ⟨hb, -, hk'⟩
      · rw [armOf_of_thread ((hi p).mpr h0), armOf_of_thread h0, ownedPrefix_congr' hi]
      · rw [hnone _ k hk hb h0, hnone _ k hk hb ((hk' p).1 h0)]
    · rw [armOf_of_not hbj fun k hk h ↦ hp ⟨k, hk, h⟩]
      cases ho : x'.2.own p with
      | thread k =>
        by_cases hk : k = j
        · rw [armOf_of_thread ho, hk, hbj, ownedPrefix_nil]; rfl
        · rcases hown k hk with hi | ⟨hb, -, -⟩
          · exact absurd ⟨k, hk, (hi p).mp ho⟩ hp
          · rw [hnone _ k hk hb ho]
      | shared => unfold armOf; rw [ho]
      | ro => unfold armOf; rw [ho]
      | free => unfold armOf; rw [ho]
  threads := by rw [hv]; exact hc0.threads
  view i p ho := by
    have hnl : ∀ i', (∀ e, (i', e) ∉ l) → x'.2.own p = .thread i' → ∀ ie ∈ l, p ∉ ie.2.bytes :=
      fun i' hn' ho' ie hie hp ↦ by
        rcases (hok ie.1 ie.2 hie).bytes hp with h | h <;> rw [ho'] at h
        · exact hn' ie.2 (by rw [Owner.thread.inj h]; exact hie)
        · cases h
    by_cases hi : i = j
    · subst hi
      rw [hrv.getElem?_of_not_mem hK hS (hnl i hnj ho)]
      exact hviewj p ho
    · rcases hown i hi with h | ⟨-, hn', hk'⟩
      · rw [show vN.1.mem = uN.1.mem by rw [hv]]
        exact hc0.view i p ((h p).mp ho)
      · rcases (hk' p).2 ho with h0 | hm
        · rw [show vN.1.mem = uN.1.mem by rw [hv]]
          exact hc0.view i p h0
        · rw [hrv.getElem?_of_not_mem hK hS (hnl i hn' ho)]
          exact hm
  buf k := by
    by_cases hk : k = j
    · subst hk
      have h := hc0.buf k
      rw [hbj, ownedPrefix_nil] at h ⊢
      exact h
    · rcases hown k hk with hi | ⟨hb, -, -⟩
      · rw [ownedPrefix_congr' hi]
        exact hc0.buf k
      · have h := hc0.buf k
        rw [hb, ownedPrefix_nil] at h ⊢
        exact h
  first k e l1 l2 hl hl1 := by
    have hk : k ≠ j := fun h ↦ hnj e (by rw [hl, ← h]; simp)
    rcases hown k hk with hi | ⟨-, hn', -⟩
    · rw [OwnedEntry.congr' hi]
      exact hc0.first k e l1 l2 hl hl1
    · exact absurd (by rw [hl]; simp) (hn' e)
  dirty := hd
  mapped := hc0.mapped

end

end X86.Conc
