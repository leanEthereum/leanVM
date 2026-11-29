module

public import X86.Cfg.TsoKraken

/-!
# One thread on the x86-TSO machine is Kraken's machine

A sanity check of `TsoState`'s machine: with one thread and no external function, whatever Kraken's semantics
inevitably reaches, the x86-TSO machine inevitably reaches in the thread's view, under every schedule of its
instructions and flushes (`teventually_of_single`).

The proof: an instruction's entry makes the view Kraken's outcome (`bufMem_push_entryOf`), a flush leaves the view as
it was (`bufMem_flush_atomic`, `_empty`, `_byte`) and shrinks the buffer (`bufSize`), so between two instructions
there are finitely many flushes. A flush faults on a byte that is not data memory; none is, because every buffered
byte was data memory of the view when the instruction wrote it (Kraken's step keeps the domain of memory,
`krakenSameDom`) and so is data memory (`SingleInv.mapped`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- A view's byte is memory's or a buffered one. -/
theorem mem_bufMem {b : List Entry} {m : DataMem} {p : BitVec 64} (h : p ∈ bufMem b m) :
    p ∈ m ∨ ∃ e ∈ b, p ∈ e.bytes := by
  induction b generalizing m with
  | nil => exact .inl h
  | cons e es ih =>
    rcases ih h with h | ⟨e', he', hp⟩
    · rcases ExtHashMap.mem_union_iff.mp h with h | h
      · exact .inl h
      · exact .inr ⟨e, List.mem_cons_self, h⟩
    · exact .inr ⟨e', List.mem_cons_of_mem _ he', hp⟩

/-- Memories with one domain keep each other's bytes. -/
theorem kept_of_dom {d d' : DataMem} (h : ∀ p, p ∈ d' ↔ p ∈ d) : Kept d d' := by
  intro p hp
  rw [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?] at hp ⊢
  exact (h p).mpr hp

/-- **The single-thread invariant**: thread 0 is `t`, running, alone; only its buffer holds entries, and every byte
it buffers is data memory. -/
structure SingleInv (τ : TState) (t : Thread) : Prop where
  single : Single τ.c t
  others : ∀ j, j ≠ 0 → τ.buf j = []
  mapped : ∀ e ∈ τ.buf 0, ∀ p ∈ e.bytes, p ∈ τ.c.mem

theorem setBuf_self (bs : Nat → List Entry) (i : Nat) (b : List Entry) : setBuf bs i b i = b := by
  simp [setBuf]

theorem setBuf_ne (bs : Nat → List Entry) {i j : Nat} (b : List Entry) (h : j ≠ i) : setBuf bs i b j = bs j := by
  simp [setBuf, h]

/-- A flush keeps the invariant: memory only grows, the buffer's rest is part of the old one. -/
theorem SingleInv.flush {τ : TState} {t : Thread} (hi : SingleInv τ t) {m : DataMem} (hm : ∀ p, p ∈ τ.c.mem → p ∈ m)
    {es : List Entry} (hes : ∀ e ∈ es, ∀ p ∈ e.bytes, p ∈ τ.c.mem) : SingleInv (τ.setMemBuf m 0 es) t where
  single := hi.single
  others j hj := by
    show setBuf τ.buf 0 es j = []
    rw [setBuf_ne _ _ hj]
    exact hi.others j hj
  mapped e he p hp := by
    change e ∈ setBuf τ.buf 0 es 0 at he
    rw [setBuf_self] at he
    exact hm p (hes e he p hp)

variable [Host]

/-- An unlocked instruction keeps the invariant: memory is unchanged, and the entry's bytes are bytes of the outcome,
whose domain is the view's. -/
theorem SingleInv.exec {τ : TState} {t : Thread} (hi : SingleInv τ t) (s' : MachineState)
    (hd : ∀ p, p ∈ s'.data.dmem ↔ p ∈ τ.view 0) :
    SingleInv (τ.exec 0 t s' (entryOf t (τ.view 0) s'.data.dmem)) { t with cpu := s'.data, pc := s'.pc } where
  single := ⟨by simp [TState.exec, setThread], hi.single.2.1, fun j hj ↦ by
    simp only [TState.exec, setThread, hj, ↓reduceIte]
    exact hi.single.2.2 j hj⟩
  others j hj := by
    show setBuf τ.buf 0 _ j = []
    rw [setBuf_ne _ _ hj]
    exact hi.others j hj
  mapped e he p hp := by
    change e ∈ setBuf τ.buf 0 (pushEntry (τ.buf 0) (entryOf t (τ.view 0) s'.data.dmem)) 0 at he
    rw [setBuf_self] at he
    show p ∈ τ.c.mem
    unfold pushEntry at he
    split at he
    · exact hi.mapped e he p hp
    · rcases List.mem_append.mp he with he | he
      · exact hi.mapped e he p hp
      · rw [List.mem_singleton.mp he] at hp
        have hp' : p ∈ s'.data.dmem := ExtHashMap.mem_of_mem_filter hp
        rcases mem_bufMem ((hd p).mp hp') with h | ⟨e', he', h⟩
        · exact h
        · exact hi.mapped e' he' p h

/-- What the single thread reaches: `post` on its view. -/
def SingleReach (post : MachineState → Prop) (τ : TState) : Prop :=
  ∃ t, SingleInv τ t ∧ post (t.view (τ.view 0))

/-- **A step of Kraken's machine, made under every schedule of its flushes**: if Kraken's step from the view reaches
`mid`, and from each `mid` state the TSO machine reaches `SingleReach post`, so it does from the state, by induction
on the buffer's size. -/
theorem teventually_single_step {post mid : MachineState → Prop} {s : MachineState} (hstep : step1 Host.exe s mid)
    (ih : ∀ s', mid s' → ∀ τ t, SingleInv τ t → t.view (τ.view 0) = s' →
      TEventually Oracle.none (SingleReach post) τ) :
    ∀ n τ t, bufSize (τ.buf 0) < n → SingleInv τ t → t.view (τ.view 0) = s →
      TEventually Oracle.none (SingleReach post) τ := by
  intro n
  induction n with
  | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
    intro τ t hb hi hv
    have hs0 := hi.single
    refine step_cps _ _ _ ⟨?_, fun m hm ↦ ?_⟩
    · by_cases h0 : τ.buf 0 = []
      · exact ⟨.exec 0, t, hs0.1, hs0.2.1, .inl h0⟩
      · exact ⟨.flush 0, h0⟩
    cases m with
    | exec i =>
      obtain ⟨t1, ht1, -, hen⟩ := hm
      have hi0 : i = 0 := Classical.byContradiction fun hne ↦ by rw [hs0.2.2 i hne] at ht1; cases ht1
      subst hi0
      intro t' ht' _
      rw [hs0.1] at ht'
      obtain rfl := Option.some.inj ht'
      rw [hs0.1] at ht1
      obtain rfl := Option.some.inj ht1
      have hdom := krakenSameDom s mid hstep
      subst hv
      refine ⟨fun hx ↦ hx.elim, fun _ hl ↦ ?_, fun _ hl ↦ ?_⟩
      · have h0 : τ.buf 0 = [] := by
          rcases hen with h | ⟨_, h⟩
          · exact h
          · rw [hl] at h; cases h
        have hvm : τ.view 0 = τ.c.mem := by simp [TState.view, h0, bufMem]
        rw [← hvm]
        refine step1_imp hdom fun s' ⟨_, hm'⟩ ↦ ih s' hm' _ _ ⟨single_after hs0 s', hi.others, ?_⟩ ?_
        · intro e he
          rw [show ({ τ with c := τ.c.after 0 t s' } : TState).buf 0 = [] from h0] at he
          cases he
        · show ({ t with cpu := s'.data, pc := s'.pc } : Thread).view (bufMem (τ.buf 0) s'.data.dmem) = s'
          rw [h0]
          rfl
      · refine step1_imp hdom fun s' ⟨hd, hm'⟩ ↦ ⟨kept_of_dom hd, ih s' hm' _ _ (hi.exec s' hd) ?_⟩
        show ({ t with cpu := s'.data, pc := s'.pc } : Thread).view
          (bufMem (setBuf τ.buf 0 (pushEntry (τ.buf 0) (entryOf t (bufMem (τ.buf 0) τ.c.mem) s'.data.dmem)) 0)
            τ.c.mem) = s'
        rw [setBuf_self, bufMem_push_entryOf t (kept_of_dom hd)]
        rfl
    | flush i =>
      have hi0 : i = 0 := Classical.byContradiction fun hne ↦ hm (hi.others i hne)
      subst hi0
      show tflush τ 0 _
      unfold tflush
      have hmap := hi.mapped
      cases hb0 : τ.buf 0 with
      | nil => trivial
      | cons e es =>
        rw [hb0] at hmap hb
        have hes : ∀ e' ∈ es, ∀ p ∈ e'.bytes, p ∈ τ.c.mem := fun e' he' ↦ hmap e' (List.mem_cons_of_mem _ he')
        have hv' : bufMem (e :: es) τ.c.mem = τ.view 0 := by rw [TState.view, hb0]
        simp only [bufSize] at hb
        refine ⟨fun _ ↦ ⟨fun p hp ↦ hmap e List.mem_cons_self p hp, ?_⟩, fun _ ↦ ⟨fun hem ↦ ?_, fun p b hpb ↦ ?_⟩⟩
        · refine ihn _ t ?_ (hi.flush (fun p hp ↦ ExtHashMap.mem_union_iff.mpr (.inl hp)) hes) ?_
          · show bufSize (setBuf τ.buf 0 es 0) < n
            rw [setBuf_self]
            omega
          · show t.view (bufMem (setBuf τ.buf 0 es 0) (τ.c.mem ∪ e.bytes)) = s
            rw [setBuf_self, bufMem_flush_atomic, hv', hv]
        · refine ihn _ t ?_ (hi.flush (fun _ h ↦ h) hes) ?_
          · show bufSize (setBuf τ.buf 0 es 0) < n
            rw [setBuf_self]
            omega
          · show t.view (bufMem (setBuf τ.buf 0 es 0) τ.c.mem) = s
            rw [setBuf_self, bufMem_flush_empty hem, hv', hv]
        · have hpe : p ∈ e.bytes := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
          refine ⟨hmap e List.mem_cons_self p hpe, ?_⟩
          have hr : ∀ e' ∈ restAfter e es p, ∀ q ∈ e'.bytes, q ∈ τ.c.mem := by
            intro e' he' q hq
            unfold restAfter at he'
            split at he'
            · exact hes e' he' q hq
            · rcases List.mem_cons.mp he' with rfl | he'
              · exact hmap e List.mem_cons_self q (ExtHashMap.mem_erase.mp hq).2
              · exact hes e' he' q hq
          refine ihn _ t ?_ (hi.flush (fun _ h ↦ ExtHashMap.mem_insert.mpr (.inr h)) hr) ?_
          · show bufSize (setBuf τ.buf 0 (restAfter e es p) 0) < n
            rw [setBuf_self]
            have := bufSize_restAfter hpb es
            simp only [bufSize] at this
            omega
          · show t.view (bufMem (setBuf τ.buf 0 (restAfter e es p) 0) (τ.c.mem.insert p b)) = s
            rw [setBuf_self, bufMem_flush_byte hpb, hv', hv]

/-- **One thread with no external function on the x86-TSO machine is Kraken's machine**: what inevitably reaches
`post` in Kraken's semantics inevitably reaches it in the thread's view, under every schedule of its instructions and
of its buffer's flushes, with no fault. -/
theorem teventually_of_single {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) post s) :
    ∀ τ t, SingleInv τ t → t.view (τ.view 0) = s → TEventually Oracle.none (SingleReach post) τ := by
  induction h with
  | done s hp => exact fun τ t hi hv ↦ .done _ ⟨t, hi, hv ▸ hp⟩
  | step s mid hstep _ ih =>
    exact fun τ t hi hv ↦
      teventually_single_step hstep ih _ τ t (Nat.lt_succ_self _) hi hv

/-- **From a machine with no buffered store**: the single-thread machine of `ConcState`, run on x86-TSO. -/
theorem teventually_of_single_toT {post : MachineState → Prop} {σ : CState} {t : Thread} (hs : Single σ t)
    (h : Eventually (step1 Host.exe) post (t.view σ.mem)) :
    TEventually Oracle.none (fun τ ↦ ∃ t', Single τ.c t' ∧ post (t'.view (τ.view 0))) σ.toT :=
  eventually_weaken _ _ _ _ (fun _ ⟨t', hi, hp⟩ ↦ ⟨t', hi.single, hp⟩)
    (teventually_of_single h σ.toT t ⟨hs, fun _ _ ↦ rfl, fun _ he ↦ by cases he⟩ rfl)

end

end X86.Conc
