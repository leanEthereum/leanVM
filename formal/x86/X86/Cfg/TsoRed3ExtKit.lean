module

public import X86.Cfg.TsoRed3Locked

/-!
# The reduction's kit for an external call: running threads, buffered bytes, the call's ghost

* `Replay.running_start`, `Replay.running_end`: a replayed thread runs before and after the replay.
* `armOf_some`, `bufGet_ownedPrefix_none`: the coupling's buffered value at a byte.
* `ownFrame.own_of`, `ownFrame.own_iff`, `ownFrame.new_src`: an external call's ghost keeps every other thread's
  bytes, and gives bytes only to new threads.
* `BufRun`: every nonempty buffer belongs to a running thread (an invariant of the TSO machine under
  `KeepsRunning`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- Every nonempty buffer belongs to a running thread. -/
def BufRun (τ : TState) : Prop := ∀ k, τ.buf k ≠ [] → ∃ t, τ.c.threads k = some t ∧ t.status = .run

theorem TState.eq_of {τ1 τ2 : TState} (hc : τ1.c = τ2.c) (hb : τ1.buf = τ2.buf) : τ1 = τ2 := by
  cases τ1
  cases τ2
  cases hc
  cases hb
  rfl

theorem armOf_some {g : Ghost} {b : Nat → List Entry} {p : BitVec 64} {v : UInt8} (h : armOf g b p = some v) :
    ∃ k, g.own p = .thread k ∧ bufGet (ownedPrefix g k (b k)) p = some v := by
  unfold armOf at h
  cases ho : g.own p with
  | thread k => rw [ho] at h; exact ⟨k, rfl, h⟩
  | shared => rw [ho] at h; cases h
  | ro => rw [ho] at h; cases h
  | free => rw [ho] at h; cases h

theorem bufGet_some_of_mem {b : List Entry} {p : BitVec 64} {e : Entry} (he : e ∈ b) (hp : p ∈ e.bytes) :
    bufGet b p ≠ none := by
  induction b with
  | nil => cases he
  | cons e' es ih =>
    simp only [bufGet]
    rcases List.mem_cons.mp he with rfl | he
    · cases bufGet es p with
      | some v => exact fun h ↦ by cases h
      | none =>
        rw [Option.none_or]
        rw [ExtHashMap.mem_iff_isSome_getElem?] at hp
        exact fun h ↦ by rw [h] at hp; cases hp
    · cases hg : bufGet es p with
      | some v => exact fun h ↦ by cases h
      | none => exact absurd hg (ih he)

theorem bufGet_ownedPrefix_none {g : Ghost} {k : Nat} {b : List Entry} {p : BitVec 64} (h : bufGet b p = none) :
    bufGet (ownedPrefix g k b) p = none := by
  cases hg : bufGet (ownedPrefix g k b) p with
  | none => rfl
  | some v =>
    obtain ⟨e, he, hp⟩ := mem_of_bufGet hg
    exact absurd h (bufGet_some_of_mem (mem_ownedPrefix he) hp)

/-- An external call's ghost keeps every other thread's bytes. -/
theorem ownFrame.own_of {σ : CState} {g g' : Ghost} {j : Nat} (h : ownFrame σ g g' j) (p : BitVec 64) {k : Nat}
    (hk : k ≠ j) (h0 : g.own p = .thread k) : g'.own p = .thread k := by
  refine Classical.byContradiction fun hn ↦ ?_
  rcases (h.1 p (by rw [h0]; exact hn)).1 with hm | ⟨hf, _⟩
  · exact not_movable_thread hk (h0 ▸ hm)
  · rw [h0] at hf; cases hf

/-- A byte an external call gives thread `k ≠ j` it did not have: `k` did not exist, and no thread but the caller had
it. -/
theorem ownFrame.new_src {σ : CState} {g g' : Ghost} {j : Nat} (h : ownFrame σ g g' j) {p : BitVec 64} {k : Nat}
    (hk : k ≠ j) (h' : g'.own p = .thread k) (h0 : g.own p ≠ .thread k) :
    σ.threads k = none ∧ ∀ k', k' ≠ j → g.own p ≠ .thread k' := by
  have hne : g'.own p ≠ g.own p := by rw [h']; exact fun e ↦ h0 e.symm
  refine ⟨?_, fun k' hk' e ↦ ?_⟩
  · rcases (h.1 p hne).2 with hm | hf | ⟨k'', h1, h2⟩
    · exact absurd (h' ▸ hm) (not_movable_thread hk)
    · rw [h'] at hf; cases hf
    · rw [h'] at h1; rw [Owner.thread.inj h1]; exact h2
  · rcases (h.1 p hne).1 with hm | ⟨hf, _⟩
    · exact not_movable_thread hk' (e ▸ hm)
    · rw [e] at hf; cases hf

/-- An external call's ghost keeps every other existing thread's bytes. -/
theorem ownFrame.own_iff {σ : CState} {g g' : Ghost} {j : Nat} (h : ownFrame σ g g' j) (p : BitVec 64) {k : Nat}
    (hk : k ≠ j) (hn : σ.threads k ≠ none) : g'.own p = .thread k ↔ g.own p = .thread k := by
  refine ⟨fun h' ↦ Classical.byContradiction fun h0 ↦ hn (h.new_src hk h' h0).1, h.own_of p hk⟩

variable [Host]

theorem RStep.running {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x') {k : Nat}
    {t : Thread} (ht : x.1.threads k = some t) (hs : t.status = .run) :
    ∃ t', x'.1.threads k = some t' ∧ t'.status = .run := by
  by_cases hk : k = i
  · subst hk
    obtain ⟨t0, s0, ht0, hs0, _, _, _, _, rfl⟩ := h
    exact ⟨{ t0 with cpu := { s0.data with dmem := liftView x.1.mem (accOf x.2 k t0) s0.data.dmem }, pc := s0.pc },
      by simp [CState.after, setThread], hs0⟩
  · exact ⟨t, by rw [h.threads_ne hk]; exact ht, hs⟩

theorem Replay.running {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y)
    {k : Nat} {t : Thread} (ht : x.1.threads k = some t) (hs : t.status = .run) :
    ∃ t', y.1.threads k = some t' ∧ t'.status = .run := by
  induction h generalizing t with
  | nil => exact ⟨t, ht, hs⟩
  | cons _ _ _ _ _ _ hr _ ih =>
    obtain ⟨t1, ht1, hs1⟩ := hr.running ht hs
    exact ih ht1 hs1

theorem Replay.running_start {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y)
    {k : Nat} {e : Entry} (hm : (k, e) ∈ l) : ∃ t, x.1.threads k = some t ∧ t.status = .run := by
  induction h with
  | nil => cases hm
  | cons x x1 _ i e' _ hs _ ih =>
    by_cases hk : k = i
    · subst hk
      obtain ⟨t, _, ht, hst, _⟩ := hs
      exact ⟨t, ht, hst⟩
    · rcases List.mem_cons.mp hm with heq | hm
      · exact absurd (Prod.mk.inj heq).1 hk
      · rw [← hs.threads_ne hk]
        exact ih hm

theorem Replay.running_end {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y)
    {k : Nat} {e : Entry} (hm : (k, e) ∈ l) : ∃ t, y.1.threads k = some t ∧ t.status = .run := by
  obtain ⟨t, ht, hs⟩ := h.running_start hm
  exact h.running ht hs

/-- A byte the start of a replay does not map is in no entry. -/
theorem Replay.not_mem_bytes (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle}
    {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y) {p : BitVec 64} (hp : p ∉ x.1.mem) :
    ∀ ie ∈ l, p ∉ ie.2.bytes := by
  induction h with
  | nil => intro _ h; cases h
  | cons x x1 _ i e _ hs _ ih =>
    intro ie hie
    rcases List.mem_cons.mp hie with rfl | hie
    · exact fun h ↦ hp (hs.bytes_mem hS h)
    · exact ih (fun h ↦ hp ((hs.mem_iff hK hS p).mp h)) ie hie

/-- A coupling's TSO state: a replayed thread runs. -/
theorem Coupled3.running {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) {k : Nat} {e : Entry} (hm : (k, e) ∈ l) :
    ∃ t, τ.c.threads k = some t ∧ t.status = .run := by
  obtain ⟨t, ht, hs⟩ := hc.replay.running_end hm
  obtain ⟨t', ht', heq⟩ := normThreads_some hc.threads ht
  exact ⟨t', ht', by rw [← hs, heq]; rfl⟩

end

end X86.Conc
