module

public import X86.Cfg.TsoRed3Pull

/-!
# The reduction's kit for a flush of a lagging entry: buffers as pushes, replays up to their threads' order

* Buffers built by pushes (`pushes`): appending, a nonempty first entry, membership.
* A coupling depends on its replay only through each thread's steps in order (`Coupled3.of_filter`): a reordered
  replay keeping every thread's order, ending `Approx` where the old one ends, is a coupling of the same TSO state.
* A replay of one thread's steps stores its entries (`Replay.mem_single`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- A buffer built by pushes, empty entries dropped. -/
def pushes (xs : List Entry) : List Entry := xs.foldl pushEntry []

theorem foldl_pushEntry_append_left (a b xs : List Entry) :
    xs.foldl pushEntry (a ++ b) = a ++ xs.foldl pushEntry b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, pushEntry_append, ih]

theorem pushes_append (T D : List Entry) : pushes (T ++ D) = pushes T ++ pushes D := by
  unfold pushes
  rw [List.foldl_append, ← foldl_pushEntry_append_left, List.append_nil]

theorem pushes_cons {e : Entry} (he : e.bytes.isEmpty = false) (T : List Entry) :
    pushes (e :: T) = e :: pushes T := by
  unfold pushes
  rw [List.foldl_cons, show pushEntry [] e = [e] ++ [] by simp [pushEntry, he], foldl_pushEntry_append_left]
  rfl

theorem mem_foldl_pushEntry' {T b : List Entry} {e : Entry} (h : e ∈ T.foldl pushEntry b) : e ∈ b ∨ e ∈ T := by
  induction T generalizing b with
  | nil => exact .inl h
  | cons x T ih =>
    rcases ih h with h | h
    · rcases mem_pushEntry h with h | h
      · exact .inl h
      · exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_pushes {T : List Entry} {e : Entry} (h : e ∈ pushes T) : e ∈ T :=
  (mem_foldl_pushEntry' h).resolve_left (by simp)

theorem ownedPrefix_of_all {g : Ghost} {i : Nat} {b : List Entry} (h : ∀ e ∈ b, OwnedEntry g i e) :
    ownedPrefix g i b = b := by
  induction b with
  | nil => rfl
  | cons e es ih =>
    rw [ownedPrefix_cons _ (h e List.mem_cons_self), ih fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')]

theorem dropWhile_head {α : Type} {p : α → Bool} {l r : List α} {d : α} (h : l.dropWhile p = d :: r) :
    p d = false := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · rename_i ha
      cases h
      simpa using ha

theorem bufGet_append (A B : List Entry) (p : BitVec 64) : bufGet (A ++ B) p = (bufGet B p).or (bufGet A p) := by
  induction A with
  | nil => simp [bufGet]
  | cons a A ih => simp only [List.cons_append, bufGet, ih, Option.or_assoc]

theorem filter_split {l l1 l2 : List (Nat × Entry)} {k : Nat} {e : Entry} (h : l = l1 ++ (k, e) :: l2)
    (hl1 : ∀ ie ∈ l1, ie.1 ≠ k) : (l.filter fun ie ↦ ie.1 == k) = (k, e) :: l2.filter fun ie ↦ ie.1 == k := by
  have hf : (l1.filter fun ie ↦ ie.1 == k) = [] := List.filter_eq_nil_iff.mpr fun ie hm ↦ by simpa using hl1 ie hm
  rw [h, List.filter_append, hf, List.nil_append, List.filter_cons_of_pos (by simp)]

theorem split_of_filter {l r : List (Nat × Entry)} {k : Nat} {e : Entry}
    (h : (l.filter fun ie ↦ ie.1 == k) = (k, e) :: r) :
    ∃ l1 l2, l = l1 ++ (k, e) :: l2 ∧ ∀ ie ∈ l1, ie.1 ≠ k := by
  have hm : (k, e) ∈ l := (List.mem_filter.mp (h ▸ List.mem_cons_self)).1
  obtain ⟨l1, e', l2, hl, hl1⟩ := exists_first hm
  have h2 := filter_split hl hl1
  rw [h] at h2
  obtain ⟨-, rfl⟩ := Prod.mk.inj (List.cons.inj h2).1
  exact ⟨l1, l2, hl, hl1⟩

theorem lagOf_of_filter {l l2 : List (Nat × Entry)} {k : Nat}
    (h : (l2.filter fun ie ↦ ie.1 == k) = l.filter fun ie ↦ ie.1 == k) : lagOf k l2 = lagOf k l := by
  unfold lagOf
  rw [h]

theorem lagOf_eq_pushes (k : Nat) (l : List (Nat × Entry)) :
    lagOf k l = pushes ((l.filter fun ie ↦ ie.1 == k).map (·.2)) := by
  unfold lagOf pushes
  rw [List.foldl_map]

theorem armOf_congr {g g' : Ghost} (h : g'.own = g.own) (b : Nat → List Entry) (p : BitVec 64) :
    armOf g' b p = armOf g b p := by
  unfold armOf
  rw [h]
  simp only [ownedPrefix_congr h]

variable [Host]

theorem Replay.live {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y) :
    y.1.live = x.1.live := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ hs _ ih => exact ih.trans hs.live

/-- **A replay of one thread's steps stores its entries** over memory. -/
theorem Replay.mem_single (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {i : Nat}
    (P : List Entry) {x x1 : CState × Ghost} (h : Replay O x (P.map (i, ·)) x1) (p : BitVec 64) :
    x1.1.mem[p]? = (bufGet (pushes P) p).or x.1.mem[p]? := by
  induction P generalizing x with
  | nil => cases h; simp [pushes, bufGet]
  | cons e P ih =>
    cases h with
    | cons _ x' _ _ _ _ hs hr =>
      rw [ih hr, hs.mem hK hS, ExtHashMap.getElem?_union]
      unfold pushes
      rw [List.foldl_cons, ← List.append_nil (pushEntry [] e), foldl_pushEntry_append_left, bufGet_append,
        bufGet_pushEntry]
      simp only [bufGet, Option.or_none, Option.or_assoc]

/-- **A coupling up to its threads' order**: a replay with each thread's steps as in the coupling's, ending
`Approx` where it ends, is a coupling of the same TSO state. -/
theorem Coupled3.of_filter {O : Oracle} {τ : TState} {x y y2 : CState × Ghost} {l l2 : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) (hr : Replay O x l2 y2) (ha : Approx y2 y)
    (hf : ∀ k, (l2.filter fun ie ↦ ie.1 == k) = l.filter fun ie ↦ ie.1 == k) : Coupled3 O τ x l2 y2 where
  replay := hr
  live := hc.live
  mem := hc.mem
  threads := ha.2.2.2.1.trans hc.threads
  view i p ho := by
    rcases ha.2.2.2.2 p with h | ⟨hs, _⟩
    · rw [h]; exact hc.view i p ho
    · rw [hc.replay.own, ho] at hs; cases hs
  buf k := by rw [lagOf_of_filter (hf k)]; exact hc.buf k
  first k e l1 l3 h hl1 := by
    have h2 := filter_split h hl1
    rw [hf k] at h2
    obtain ⟨m1, m2, hm, hm1⟩ := split_of_filter h2
    exact hc.first k e m1 m2 hm hm1
  dirty k e hm := by
    rw [ha.2.1]
    have : (k, e) ∈ l2.filter fun ie ↦ ie.1 == k := List.mem_filter.mpr ⟨hm, by simp⟩
    rw [hf k] at this
    exact hc.dirty k e (List.mem_filter.mp this).1
  mapped := hc.mapped

end

end X86.Conc
