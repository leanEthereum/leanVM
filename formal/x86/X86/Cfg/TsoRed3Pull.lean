module

public import X86.Cfg.TsoRed3Reghost

/-!
# The reduction's kit: reordering a disciplined replay

Disciplined replayed steps of different threads commute (`DStep.swap`): a step reads only its thread's and `ro`
bytes (a plain `mov` store reads nothing) and writes its thread's and shared bytes, so swapping two changes only the
shared bytes both write, which no replayed step reads. States equal but there are `Approx`, and a disciplined replay
transports along it (`DReplay.approx`). `DReplay.pull` brings the first `m` steps of a thread to the front.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- States equal but for the values of shared bytes and the memory threads carry. -/
def Approx (v w : CState × Ghost) : Prop :=
  v.2.own = w.2.own ∧ v.2.dirty = w.2.dirty ∧ v.1.live = w.1.live ∧
    normThreads v.1.threads = normThreads w.1.threads ∧
    ∀ p : BitVec 64, v.1.mem[p]? = w.1.mem[p]? ∨ (w.2.own p = .shared ∧ (p ∈ v.1.mem ↔ p ∈ w.1.mem))

theorem Approx.refl (v : CState × Ghost) : Approx v v := ⟨rfl, rfl, rfl, rfl, fun _ ↦ .inl rfl⟩

theorem Approx.trans {u v w : CState × Ghost} (h1 : Approx u v) (h2 : Approx v w) : Approx u w := by
  refine ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1, fun p ↦ ?_⟩
  rcases h1.2.2.2.2 p with h | ⟨hs, hd⟩ <;> rcases h2.2.2.2.2 p with h' | ⟨hs', hd'⟩
  · exact .inl (h.trans h')
  · exact .inr ⟨hs', by rw [ExtHashMap.mem_iff_isSome_getElem?, h, ← ExtHashMap.mem_iff_isSome_getElem?]; exact hd'⟩
  · exact .inr ⟨by rw [← h2.1]; exact hs, by
      rw [hd, ExtHashMap.mem_iff_isSome_getElem?, h', ← ExtHashMap.mem_iff_isSome_getElem?]⟩
  · exact .inr ⟨hs', hd.trans hd'⟩

variable [Host]

/-- A disciplined step's shared bytes are a plain `mov` store's. -/
theorem mov_of_shared {g : Ghost} {i : Nat} {t : Thread} {p : BitVec 64}
    (hd : movStoreAt t.pc = true ∨ g.dirty i = true) (hl : lockedAt t.pc = false) (ha : accOf g i t p)
    (hs : g.own p = .shared) : movStoreAt t.pc = true := by
  rcases hd with h | h
  · exact h
  · rcases ha with h1 | h1 | ⟨_, h2 | ⟨_, h3⟩ | ⟨h4, _⟩⟩
    · rw [h1] at hs; cases hs
    · rw [h1] at hs; cases hs
    · rw [hl] at h2; cases h2
    · rw [h] at h3; cases h3
    · exact h4

theorem thread_of_acc {g : Ghost} {i k : Nat} {t : Thread} {p : BitVec 64} (ha : accOf g i t p)
    (hk : g.own p = .thread k) : k = i := by
  rcases ha with h | h | ⟨h, _⟩ <;> rw [hk] at h
  · exact Owner.thread.inj h
  · cases h
  · cases h

theorem DReplay.append {O : Oracle} {x y z : CState × Ghost} {l1 l2 : List (Nat × Entry)}
    (h1 : DReplay O x l1 y) (h2 : DReplay O y l2 z) : DReplay O x (l1 ++ l2) z := by
  induction h1 with
  | nil => exact h2
  | cons _ _ _ _ _ _ hs _ ih => exact .cons _ _ _ _ _ _ hs (ih h2)

/-- **A disciplined step transported along `Approx`.** -/
theorem DStep.approx (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {i : Nat} {e : Entry}
    {w w1 v : CState × Ghost} (h : DStep O i e w w1) (ha : Approx v w) :
    ∃ v1, DStep O i e v v1 ∧ Approx v1 w1 := by
  obtain ⟨hown, hdir, hlive, hthr, hmem⟩ := ha
  obtain ⟨v1, hr, hth1, hoth, hlive1, hown1, hdi, hdo⟩ := h.1.transport hS (congrFun hthr i) hown
    (congrFun hdir i) fun t p ht hacc ↦ by
      rcases hmem p with he | ⟨hs, hd⟩
      · exact .inl he
      · exact .inr ⟨mov_of_shared (h.2.2 t ht) (h.1.unlocked ht).1 hacc hs, hs, hd⟩
  refine ⟨v1, ⟨hr, (OkEntry.congr hown).mpr h.2.1, fun t ht ↦ ?_⟩, ?_, ?_, ?_, ?_, fun p ↦ ?_⟩
  · obtain ⟨tw, htw, heq⟩ := normThreads_some_at (congrFun hthr i).symm ht
    rw [congrFun hdir i]
    have := h.2.2 tw htw
    rw [heq] at this
    exact this
  · rw [hown1, hown, h.1.own]
  · funext k
    by_cases hk : k = i
    · subst hk; exact hdi
    · rw [hdo k hk, h.1.dirty_ne hk, congrFun hdir k]
  · rw [hlive1, hlive, h.1.live]
  · funext k
    by_cases hk : k = i
    · subst hk; exact hth1
    · show Option.map Thread.norm (v1.1.threads k) = Option.map Thread.norm (w1.1.threads k)
      rw [hoth k hk, h.1.threads_ne hk]
      exact congrFun hthr k
  · rw [hr.mem hK hS, h.1.mem hK hS, h.1.own]
    by_cases hp : p ∈ e.bytes
    · left
      rw [ExtHashMap.getElem?_union, ExtHashMap.getElem?_union]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hp)
      rw [hb]
      rfl
    · rw [getElem?_union_of_not_mem hp, getElem?_union_of_not_mem hp, mem_union_iff_of (fun h ↦ absurd h hp),
        mem_union_iff_of (fun h ↦ absurd h hp)]
      exact hmem p

/-- **A disciplined replay transported along `Approx`.** -/
theorem DReplay.approx (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {w wN : CState × Ghost}
    {l : List (Nat × Entry)} (h : DReplay O w l wN) :
    ∀ v, Approx v w → ∃ vN, DReplay O v l vN ∧ Approx vN wN := by
  induction h with
  | nil x => exact fun v ha ↦ ⟨v, .nil v, ha⟩
  | cons _ _ _ _ _ _ hs _ ih =>
    intro v ha
    obtain ⟨v1, hs1, ha1⟩ := hs.approx hK hS ha
    obtain ⟨vN, hr, haN⟩ := ih v1 ha1
    exact ⟨vN, .cons _ _ _ _ _ _ hs1 hr, haN⟩

/-- **Disciplined steps of different threads commute**, up to `Approx`. -/
theorem DStep.swap (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {k i : Nat}
    {ek ei : Entry} {w w1 w2 : CState × Ghost} (hk : DStep O k ek w w1) (hi : DStep O i ei w1 w2) (hne : k ≠ i) :
    ∃ w1' w2', DStep O i ei w w1' ∧ DStep O k ek w1' w2' ∧ Approx w2' w2 := by
  have hown1 : w1.2.own = w.2.own := hk.1.own
  obtain ⟨w1', hr1, hth1, hoth1, hlive1, howna, hdi1, hdo1⟩ := hi.1.transport hS (v := w)
    (by simp only [normThreads, hk.1.threads_ne (Ne.symm hne)]) hown1.symm (hk.1.dirty_ne (Ne.symm hne)).symm
    fun t p ht hacc ↦ by
      rw [hk.1.mem hK hS]
      by_cases hp : p ∈ ek.bytes
      · rcases hk.2.1.bytes hp with h | h
        · exact absurd (thread_of_acc hacc (hown1 ▸ h)) hne
        · exact .inr ⟨mov_of_shared (hi.2.2 t ht) (hi.1.unlocked ht).1 hacc (hown1 ▸ h), hown1 ▸ h,
            (mem_union_iff_of (hk.1.bytes_mem hS)).symm⟩
      · exact .inl (getElem?_union_of_not_mem hp).symm
  obtain ⟨w2', hr2, hth2, hoth2, hlive2, hownb, hdi2, hdo2⟩ := hk.1.transport hS (v := w1')
    (by simp only [normThreads, hoth1 k hne]) howna (hdo1 k hne)
    fun t p ht hacc ↦ by
      rw [hr1.mem hK hS]
      by_cases hp : p ∈ ei.bytes
      · rcases hi.2.1.bytes hp with h | h
        · exact absurd (thread_of_acc hacc (hown1 ▸ h)).symm hne
        · exact .inr ⟨mov_of_shared (hk.2.2 t ht) (hk.1.unlocked ht).1 hacc (hown1 ▸ h), hown1 ▸ h,
            mem_union_iff_of fun h ↦ (hr1.bytes_mem hS h)⟩
      · exact .inl (getElem?_union_of_not_mem hp)
  refine ⟨w1', w2', ⟨hr1, (OkEntry.congr hown1).mp hi.2.1, fun t ht ↦ ?_⟩,
    ⟨hr2, (OkEntry.congr howna).mpr hk.2.1, fun t ht ↦ ?_⟩, ?_, ?_, ?_, ?_, fun p ↦ ?_⟩
  · rw [← hk.1.dirty_ne (Ne.symm hne)]
    exact hi.2.2 t (by rw [hk.1.threads_ne (Ne.symm hne)]; exact ht)
  · rw [hdo1 k hne]
    exact hk.2.2 t (by rw [← hoth1 k hne]; exact ht)
  · rw [hownb, howna, hi.1.own, hown1]
  · funext m
    by_cases hmk : m = k
    · subst hmk; rw [hdi2, hi.1.dirty_ne hne]
    · by_cases hmi : m = i
      · subst hmi; rw [hdo2 m hmk, hdi1]
      · rw [hdo2 m hmk, hdo1 m hmi, hi.1.dirty_ne hmi, hk.1.dirty_ne hmk]
  · rw [hlive2, hlive1, hi.1.live, hk.1.live]
  · funext m
    by_cases hmk : m = k
    · subst hmk
      rw [hth2]
      simp only [normThreads, hi.1.threads_ne hne]
    · by_cases hmi : m = i
      · subst hmi
        rw [← hth1]
        simp only [normThreads, hoth2 m hmk]
      · simp only [normThreads, hoth2 m hmk, hoth1 m hmi, hi.1.threads_ne hmi, hk.1.threads_ne hmk]
  · rw [hr2.mem hK hS, hr1.mem hK hS, hi.1.mem hK hS, hk.1.mem hK hS, hi.1.own, hown1]
    simp only [ExtHashMap.getElem?_union]
    by_cases hpk : p ∈ ek.bytes <;> by_cases hpi : p ∈ ei.bytes
    · refine .inr ⟨?_, ?_⟩
      · rcases hk.2.1.bytes hpk with h | h
        · rcases hi.2.1.bytes hpi with h' | h'
          · rw [hown1, h] at h'; exact absurd (Owner.thread.inj h') hne
          · rw [hown1] at h'; exact h'
        · exact h
      · exact ⟨fun _ ↦ ExtHashMap.mem_union_of_right hpi, fun _ ↦ ExtHashMap.mem_union_of_right hpk⟩
    · left
      rw [ExtHashMap.getElem?_eq_none hpi, Option.none_or, Option.none_or]
    · left
      rw [ExtHashMap.getElem?_eq_none hpk, Option.none_or, Option.none_or]
    · left
      rw [ExtHashMap.getElem?_eq_none hpk, ExtHashMap.getElem?_eq_none hpi]

/-- **The first step of thread `i` pulled to the front** of a disciplined replay. -/
theorem DReplay.pull_first (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {i : Nat}
    {e : Entry} : ∀ (A : List (Nat × Entry)) {x y : CState × Ghost} {B : List (Nat × Entry)},
    DReplay O x (A ++ (i, e) :: B) y → (∀ ie ∈ A, ie.1 ≠ i) →
    ∃ x1 y', DStep O i e x x1 ∧ DReplay O x1 (A ++ B) y' ∧ Approx y' y := by
  intro A
  induction A with
  | nil =>
    intro x y B h _
    cases h with
    | cons _ x1 _ _ _ _ hs hr => exact ⟨x1, y, hs, hr, Approx.refl y⟩
  | cons ke A ih =>
    intro x y B h hA
    obtain ⟨k, ek⟩ := ke
    rw [List.cons_append] at h
    cases h with
    | cons _ xk _ _ _ _ hs hr =>
      obtain ⟨xki, y'', hsi, hr'', ha''⟩ := ih hr fun ie hm ↦ hA ie (List.mem_cons_of_mem _ hm)
      obtain ⟨x1, x2, hs1, hs2, ha2⟩ := hs.swap hK hS hsi (hA (k, ek) List.mem_cons_self)
      obtain ⟨y3, hr3, ha3⟩ := hr''.approx hK hS x2 ha2
      exact ⟨x1, y3, hs1, .cons _ _ _ _ _ _ hs2 hr3, ha3.trans ha''⟩

/-- **The first `m` steps of thread `i` pulled to the front**: the other threads' steps keep their order. -/
theorem DReplay.pull (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {i : Nat}
    {x y : CState × Ghost} {l : List (Nat × Entry)} (h : DReplay O x l y) :
    ∀ m, m ≤ (l.filter fun ie ↦ ie.1 == i).length →
      ∃ (P : List Entry) (x1 : CState × Ghost) (l' : List (Nat × Entry)) (y' : CState × Ghost), P.length = m ∧
        DReplay O x (P.map (i, ·)) x1 ∧ DReplay O x1 l' y' ∧ Approx y' y ∧
        (∀ k, k ≠ i → (l'.filter fun ie ↦ ie.1 == k) = l.filter fun ie ↦ ie.1 == k) ∧
        (l.filter fun ie ↦ ie.1 == i) = P.map (i, ·) ++ l'.filter fun ie ↦ ie.1 == i := by
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨[], x, l, y, rfl, .nil x, h, Approx.refl y, fun _ _ ↦ rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨P, x1, l', y', hlen, hP, hl', ha, hf, hfi⟩ := ih (by omega)
    have hne : (l'.filter fun ie ↦ ie.1 == i) ≠ [] := fun h0 ↦ by
      rw [hfi, h0, List.append_nil, List.length_map] at hm
      omega
    obtain ⟨ie, hie⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hie1, hie2⟩ := List.mem_filter.mp hie
    have hi : ie.1 = i := by simpa using hie2
    obtain ⟨A, e', B, rfl, hA⟩ := exists_first (i := i) (e := ie.2) (by rw [← hi]; exact hie1)
    obtain ⟨x2, y'', hs, hr, ha'⟩ := hl'.pull_first hK hS A hA
    have hfA : (A.filter fun ie ↦ ie.1 == i) = [] :=
      List.filter_eq_nil_iff.mpr fun ie hm ↦ by simpa using hA ie hm
    refine ⟨P ++ [e'], x2, A ++ B, y'', by simp [hlen], ?_, hr, ha'.trans ha, fun k hk ↦ ?_, ?_⟩
    · rw [List.map_append]
      exact hP.append (.cons _ _ _ _ _ _ hs (.nil _))
    · rw [← hf k hk, List.filter_append, List.filter_append, List.filter_cons_of_neg (by simpa using Ne.symm hk)]
    · rw [hfi, List.filter_append, List.filter_append, hfA, List.filter_cons_of_pos (by simp), List.map_append]
      simp

end

end X86.Conc
