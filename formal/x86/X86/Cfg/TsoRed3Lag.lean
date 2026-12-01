module

public import X86.Cfg.TsoRed3Kit2
public import X86.Cfg.TsoRed3Cases

/-!
# The reduction, a step of a lagging thread (case 3, `execLagCase`)

A thread `j` with a replayed entry is dirty at the replay's end `y`, so its disciplined view there is its own bytes,
the `ro` bytes and a plain `mov` store's destination. Its TSO view agrees with `y`'s memory on the first two (its own
bytes by `Coupled3.view`; `ro` bytes no entry stores), and a `mov` store reads no memory: `step_transfer` gives its
TSO step only the outcomes of its SC step at `y`, with the same entry. The coupling then grows by that replayed step
(`Coupled3.push`), the SC state staying put and the replay's end a forced successor.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- After a step of thread `j` the buffers are empty past `N + j`. -/
theorem bufBelow_exec {τ : TState} {N : Nat} (hb : BufBelow τ N) (j : Nat) (t : Thread) (s' : MachineState)
    (e : Entry) : BufBelow (τ.exec j t s' e) (N + j + 1) := fun k hk ↦ by
  show setBuf τ.buf j _ k = []
  rw [setBuf_ne _ _ (by omega)]
  exact hb k (by omega)

variable [Host]

theorem UnlockedOk.bytes {g : Ghost} {i : Nat} {t : Thread} {e : Entry} (h : UnlockedOk g i t e) {p : BitVec 64}
    (hp : p ∈ e.bytes) : g.own p = .thread i ∨ g.own p = .shared := by
  rcases h with h | ⟨_, _, h⟩
  · exact .inl (h p hp)
  · exact h p hp

theorem RStep.threads_ne {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x')
    {k : Nat} (hk : k ≠ i) : x'.1.threads k = x.1.threads k := by
  obtain ⟨t, s0, _, _, _, _, _, _, rfl⟩ := h
  simp [CState.after, setThread, hk]

theorem RStep.dirty_ne {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x')
    {k : Nat} (hk : k ≠ i) : x'.2.dirty k = x.2.dirty k := by
  obtain ⟨t, s0, _, _, _, _, _, _, rfl⟩ := h
  simp [dexec.setDirty, hk]

theorem RStep.live {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x') :
    x'.1.live = x.1.live := by
  obtain ⟨t, s0, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- Outside `Q` the replay's end is outside `Q` and takes a step. -/
theorem Coupled3.end_step {O : Oracle} {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G) {τ : TState}
    {x y : CState × Ghost} {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (hg : NoQX O Q τ x)
    {mid : CState × Ghost → Prop} (ht : dstep3 O x mid) (hm : ∀ m, mid m → G m) :
    ¬ Q y ∧ ∃ mid', dstep3 O y mid' := by
  have hqy : ¬ Q y := hc.noQ hg l [] y (List.append_nil l).symm hc.replay (.nil y)
  refine ⟨hqy, ?_⟩
  rcases hc.end_desc (hc.noQ hg) with rfl | h
  · exact ⟨mid, ht⟩
  · obtain ⟨mid', ht', -⟩ := hG _ (StepsIn.transGen hG hQ ⟨mid, ht, hm⟩ h) fun h' ↦ hqy (hQ _ h')
    exact ⟨mid', ht'⟩

/-- **The coupling grows by a replayed step of thread `j`** at the replay's end, appending the entry its TSO step
buffered. -/
theorem Coupled3.push (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {τ : TState}
    {x y y1 : CState × Ghost} {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) {j : Nat} {e : Entry}
    (hrs : RStep O j e y y1) {t : Thread} {s' : MachineState}
    (hop : ownedPrefix x.2 j (pushEntry (τ.buf j) e) = ownedPrefix x.2 j (τ.buf j))
    (hfirst : (∃ e0, (j, e0) ∈ l) ∨ ¬ OwnedEntry x.2 j e) (hdj : y1.2.dirty j = true)
    (hthr : normThreads y1.1.threads j = normThreads (τ.exec j t s' e).c.threads j)
    (hbytes : ∀ p, p ∈ e.bytes → x.2.own p = .thread j ∨ x.2.own p = .shared)
    (hmap : ∀ p, p ∈ e.bytes → p ∈ τ.c.mem) :
    Coupled3 O (τ.exec j t s' e) x (l ++ [(j, e)]) y1 where
  replay := hc.replay.append (.cons _ _ _ _ _ _ hrs (.nil _))
  live := hc.live
  mem p := by
    have hk : ∀ k, ownedPrefix x.2 k (setBuf τ.buf j (pushEntry (τ.buf j) e) k) = ownedPrefix x.2 k (τ.buf k) :=
      fun k ↦ by
        by_cases hk : k = j
        · subst hk; rw [setBuf_self, hop]
        · rw [setBuf_ne _ _ hk]
    rw [hc.mem p]
    show _ = (match x.2.own p with
      | .thread k => bufGet (ownedPrefix x.2 k (setBuf τ.buf j (pushEntry (τ.buf j) e) k)) p
      | _ => none).or τ.c.mem[p]?
    cases x.2.own p with
    | thread k => simp only [hk]
    | shared => rfl
    | ro => rfl
    | free => rfl
  threads := by
    funext k
    by_cases hk : k = j
    · subst hk; exact hthr
    · show Option.map Thread.norm (y1.1.threads k) = Option.map Thread.norm (setThread τ.c.threads j _ k)
      rw [hrs.threads_ne hk]
      simp only [setThread, hk, ↓reduceIte]
      exact congrFun hc.threads k
  view i p ho := by
    rw [hrs.mem hK hS, ExtHashMap.getElem?_union]
    show _ = (bufMem (setBuf τ.buf j (pushEntry (τ.buf j) e) i) τ.c.mem)[p]?
    by_cases hi : i = j
    · subst hi
      rw [setBuf_self, getElem?_bufMem_push, hc.view i p ho]
      rfl
    · have hn : p ∉ e.bytes := fun hp ↦ by
        rcases hbytes p hp with h | h <;> rw [ho] at h
        · exact hi (Owner.thread.inj h)
        · cases h
      rw [ExtHashMap.getElem?_eq_none hn, Option.none_or, setBuf_ne _ _ hi]
      exact hc.view i p ho
  buf k := by
    show setBuf τ.buf j (pushEntry (τ.buf j) e) k =
      ownedPrefix x.2 k (setBuf τ.buf j (pushEntry (τ.buf j) e) k) ++ lagOf k (l ++ [(j, e)])
    by_cases hk : k = j
    · subst hk
      have h := hc.buf k
      rw [setBuf_self, hop, lagOf_append_self, ← pushEntry_append, ← h]
    · rw [setBuf_ne _ _ hk, lagOf_append_ne hk]
      exact hc.buf k
  first k e' l1 l2 h hl1 := by
    rcases append_singleton_split h with ⟨l2', hl⟩ | ⟨hl, hb, _⟩
    · exact hc.first k e' l1 l2' hl hl1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
      rcases hfirst with ⟨e0, he0⟩ | hn
      · exact absurd rfl (hl1 (k, e0) (hl ▸ he0))
      · exact hn
  dirty k e' hm := by
    by_cases hk : k = j
    · subst hk; exact hdj
    · rcases List.mem_append.mp hm with hm | hm
      · rw [hrs.dirty_ne hk]; exact hc.dirty k e' hm
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact absurd hm.1 hk
  mapped k e' he' p hp := by
    change e' ∈ setBuf τ.buf j (pushEntry (τ.buf j) e) k at he'
    by_cases hk : k = j
    · subst hk
      rw [setBuf_self] at he'
      rcases mem_pushEntry he' with h | rfl
      · exact hc.mapped k e' h p hp
      · exact hmap p hp
    · rw [setBuf_ne _ _ hk] at he'
      exact hc.mapped k e' he' p hp

/-- A buffer with a lag is not its owned prefix. -/
theorem Coupled3.ownedPrefix_ne {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) {j : Nat} (hj : lagOf j l ≠ []) : ownedPrefix x.2 j (τ.buf j) ≠ τ.buf j := by
  intro heq
  have h := hc.buf j
  rw [heq] at h
  have h2 := congrArg List.length h
  rw [List.length_append] at h2
  exact hj (List.eq_nil_of_length_eq_zero (by omega))

/-- **Case 3**: a step of a lagging thread. -/
theorem execLagCase (hF : KrakenFrame) (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle}
    {Q : CState × Ghost → Prop} {Qd : CState → Prop} {G : CState × Ghost → Prop}
    (hQ : ∀ z, Qd z.1 → Q z) (hG : ClosedOut O (QG Qd) G) : ExecLagCase O Q Qd G := by
  intro x mid ht hm τ l y N hc hb hg j hj t htj hs hx hlk
  obtain ⟨e0, he0⟩ := exists_mem_of_lagOf_ne hj
  have hdj : y.2.dirty j = true := hc.dirty j e0 he0
  obtain ⟨hqy, mid', hty⟩ := hc.end_step hQ hG hg ht hm
  obtain ⟨t', hyt, ht'⟩ := normThreads_some_at (congrFun hc.threads j) htj
  generalize t'.cpu.dmem = d at ht'
  subst ht'
  have hown : y.2.own = x.2.own := hc.replay.own
  have hok : ∀ i e, (i, e) ∈ l → OkEntry x.2 i e := hc.replay.ok ((hc.noQ hg).mono hQ) hG (fun _ ↦ ⟨mid, ht, hm⟩)
  have hsc : step1 Host.exe (t.view (restrictTo y.1.mem (accOf y.2 j t))) fun s ↦
      UnlockedOk y.2 j t (entryOf t (restrictTo y.1.mem (accOf y.2 j t)) s.data.dmem) ∧ True :=
    step1_imp (((hty.2 j ⟨_, hyt, hs⟩).1 _ hyt hs).2.2 hx hlk) fun s h ↦ ⟨h.1, trivial⟩
  have hag : ∀ p, accOf y.2 j t p → y.1.mem[p]? = (τ.view j)[p]? ∨
      (movStoreAt t.pc = true ∧ (p ∈ y.1.mem → p ∈ τ.view j)) := by
    intro p hp
    rcases hp with ho | ho | ⟨_, hl | ⟨_, hd⟩ | ⟨hmv, _⟩⟩
    · exact .inl (hc.view j p (hown ▸ ho))
    · have ho' : x.2.own p = .ro := hown ▸ ho
      refine .inl ?_
      have hnb : ∀ i e, OkEntry x.2 i e → p ∉ e.bytes := fun i e he hp ↦ by
        rcases he.bytes hp with h | h <;> rw [ho'] at h <;> cases h
      have hnl : ∀ ie ∈ l, p ∉ ie.2.bytes := fun ie hie ↦ hnb ie.1 ie.2 (hok ie.1 ie.2 hie)
      have hnbuf : ∀ e ∈ τ.buf j, p ∉ e.bytes := fun e he ↦ by
        rw [hc.buf j] at he
        rcases List.mem_append.mp he with he | he
        · exact hnb j e (.inl (ownedEntry_of_mem_ownedPrefix he))
        · exact hnb j e (hok j e (mem_lagOf he))
      rw [hc.replay.getElem?_of_not_mem hK hS hnl, hc.mem p, ho', TState.view, getElem?_bufMem, bufGet_eq_none hnbuf]
    · rw [hlk] at hl; cases hl
    · rw [hdj] at hd; cases hd
    · exact .inr ⟨hmv, fun hp ↦ mem_bufMem_of_mem ((hc.mem_iff p).mp ((hc.replay.mem_iff hK hS p).mp hp))⟩
  have h2 := hK _ _ (hS t _ _ (step_transfer hF hS hag hsc)).1
  refine step1_imp h2 fun s' ⟨hkept, ⟨s0, ho, ⟨hok0, _⟩, hpc, hdat, hent⟩, hwr⟩ ↦ ⟨hkept, ?_⟩
  have hrs : RStep O j (entryOf t (τ.view j) s'.data.dmem) y
      (y.1.after j (t.withDmem d) ⟨{ s0.data with dmem := liftView y.1.mem (accOf y.2 j t) s0.data.dmem }, s0.pc⟩,
        { y.2 with dirty := dexec.setDirty y.2 j t (entryOf t (τ.view j) s'.data.dmem) }) :=
    ⟨t.withDmem d, s0, hyt, hs, hx, hlk, ho, hent, rfl⟩
  refine .inr ⟨x, _, _, hc.push hK hS hrs ?_ (.inl ⟨e0, he0⟩) ?_ ?_ ?_ ?_,
    .inl ⟨rfl, .inl ⟨⟨_, bufBelow_exec hb j t s' _⟩, rstep_succ3 hqy hrs⟩⟩⟩
  · exact ownedPrefix_push_of_ne (hc.ownedPrefix_ne hj) _
  · show dexec.setDirty y.2 j t _ j = true
    simp [dexec.setDirty, hdj]
  · show Option.map Thread.norm (setThread y.1.threads j _ j) = Option.map Thread.norm (setThread τ.c.threads j _ j)
    simp only [setThread, ↓reduceIte, Option.map_some]
    rw [← hdat, hpc]
    rfl
  · intro p hp
    rw [← hown]
    rw [hent] at hp
    exact hok0.bytes hp
  · intro p hp
    exact mem_of_mem_bufMem (hc.mapped j) (hwr p (written_of_mem_entryOf hp))

end

end X86.Conc
