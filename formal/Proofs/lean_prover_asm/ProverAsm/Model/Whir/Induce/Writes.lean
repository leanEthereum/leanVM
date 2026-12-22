module

public import ProverAsm.Model.Whir.Induce.Sparse

/-!
# Writes into buffers, and chunked loops

The passes of the sparse induction write their buffers element by element (`set!` in loops) and
run their tasks as `parallel::for_each_chunk` (`forEachChunk`). Here:

- `foldl_set_getD`, `foldl2_set_getD`: a loop of writes whose every value is `V` at its index
  leaves `V` at each index it writes and the old value elsewhere;
- `forEachChunk_inv`: the chunks run the tasks `0, 1, …, n - 1` in order, each chunk from the
  initial scratch, so an invariant over the tasks done that holds for any scratch of the right form
  holds at the end;
- `extract_contains_true`: `slice.contains(&true)` on a range.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

/-! ## Writes -/

theorem getD_setBang' {β : Type} (a : Array β) (i n : Nat) (v d : β) :
    (a.set! i v).getD n d = if i = n ∧ i < a.size then v else a.getD n d := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = n
  · subst h
    by_cases hi : i < a.size <;> simp [hi]
  · simp [h]

theorem size_foldl_set {α β : Type} (f : α → Nat) (g : α → β) :
    ∀ (l : List α) (a : Array β), (l.foldl (fun a x ↦ a.set! (f x) (g x)) a).size = a.size
  | [], _ => rfl
  | x :: l, a => by
    rw [List.foldl_cons, size_foldl_set f g l, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- **A loop of writes**, each value `V` at its index. -/
theorem foldl_set_getD {α β : Type} (f : α → Nat) (g : α → β) (V : Nat → β) (d : β) :
    ∀ (l : List α) (a : Array β), (∀ x ∈ l, f x < a.size) → (∀ x ∈ l, g x = V (f x)) → ∀ i,
      ((∃ x ∈ l, f x = i) → (l.foldl (fun a x ↦ a.set! (f x) (g x)) a).getD i d = V i) ∧
      ((¬ ∃ x ∈ l, f x = i) → (l.foldl (fun a x ↦ a.set! (f x) (g x)) a).getD i d = a.getD i d)
  | [], a, _, _, i => by simp
  | x :: l, a, hf, hg, i => by
    rw [List.foldl_cons]
    have hsz : (a.set! (f x) (g x)).size = a.size := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    have ih := foldl_set_getD f g V d l (a.set! (f x) (g x))
      (fun y hy ↦ by rw [hsz]; exact hf y (List.mem_cons_of_mem _ hy))
      (fun y hy ↦ hg y (List.mem_cons_of_mem _ hy)) i
    refine ⟨fun ⟨y, hy, hyi⟩ ↦ ?_, fun hn ↦ ?_⟩
    · by_cases hl : ∃ z ∈ l, f z = i
      · exact ih.1 hl
      · rw [ih.2 hl, getD_setBang']
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [ite_of_pos ⟨hyi, hf y (List.mem_cons_self ..)⟩, hg y (List.mem_cons_self ..), hyi]
        · exact absurd ⟨y, hy', hyi⟩ hl
    · rw [ih.2 (fun ⟨z, hz, hzi⟩ ↦ hn ⟨z, List.mem_cons_of_mem _ hz, hzi⟩), getD_setBang',
        ite_of_neg (fun h ↦ hn ⟨x, List.mem_cons_self .., h.1⟩)]

/-- **A doubly nested loop of writes** over `c < A`, `e < B`. -/
theorem foldl2_set_getD {β : Type} (A B : Nat) (F : Nat → Nat → Nat) (G : Nat → Nat → β) (V : Nat → β)
    (d : β) (a : Array β) (hF : ∀ c < A, ∀ e < B, F c e < a.size)
    (hG : ∀ c < A, ∀ e < B, G c e = V (F c e)) (i : Nat) :
    ((∃ c < A, ∃ e < B, F c e = i) →
      ((List.range A).foldl (fun a c ↦ (List.range B).foldl (fun a e ↦ a.set! (F c e) (G c e)) a) a).getD i d
        = V i) ∧
    ((¬ ∃ c < A, ∃ e < B, F c e = i) →
      ((List.range A).foldl (fun a c ↦ (List.range B).foldl (fun a e ↦ a.set! (F c e) (G c e)) a) a).getD i d
        = a.getD i d) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih' := ih (fun c hc e he ↦ hF c (by omega) e he) (fun c hc e he ↦ hG c (by omega) e he)
    have hsz : ((List.range A).foldl (fun a c ↦ (List.range B).foldl (fun a e ↦ a.set! (F c e) (G c e)) a)
        a).size = a.size := by
      clear ih ih' hF hG
      induction A with
      | zero => rfl
      | succ A ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, size_foldl_set, ih]
    have hin := foldl_set_getD (F A) (G A) V d (List.range B) _
      (fun e he ↦ by rw [hsz]; exact hF A (by omega) e (List.mem_range.mp he))
      (fun e he ↦ hG A (by omega) e (List.mem_range.mp he)) i
    simp only [List.mem_range] at hin
    refine ⟨fun ⟨c, hc, e, he, hci⟩ ↦ ?_, fun hn ↦ ?_⟩
    · by_cases hA : ∃ e < B, F A e = i
      · exact hin.1 (by obtain ⟨e, he, h⟩ := hA; exact ⟨e, he, h⟩)
      · rw [hin.2 (fun ⟨e, he, h⟩ ↦ hA ⟨e, he, h⟩)]
        exact ih'.1 ⟨c, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | h
          · exact h
          · subst h; exact absurd ⟨e, he, hci⟩ hA, e, he, hci⟩
    · rw [hin.2 (fun ⟨e, he, h⟩ ↦ hn ⟨A, by omega, e, he, h⟩),
        ih'.2 (fun ⟨c, hc, e, he, h⟩ ↦ hn ⟨c, by omega, e, he, h⟩)]

theorem size_foldl2_set {β : Type} (A B : Nat) (F : Nat → Nat → Nat) (G : Nat → Nat → β) (a : Array β) :
    ((List.range A).foldl (fun a c ↦ (List.range B).foldl (fun a e ↦ a.set! (F c e) (G c e)) a) a).size =
      a.size := by
  induction A with
  | zero => rfl
  | succ A ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, size_foldl_set, ih]

/-! ## Chunked loops -/

theorem foldl_range'_inv {σ β : Type} (body : σ × β → Nat → σ × β) (Q : σ → Prop) (I : Nat → β → Prop)
    (n : Nat) (hstep : ∀ sc o w, w < n → Q sc → I w o → Q (body (sc, o) w).1 ∧ I (w + 1) (body (sc, o) w).2) :
    ∀ (len s : Nat) (st : σ × β), s + len ≤ n → Q st.1 → I s st.2 →
      Q ((List.range' s len).foldl body st).1 ∧ I (s + len) ((List.range' s len).foldl body st).2
  | 0, s, st, _, hq, hi => ⟨hq, hi⟩
  | len + 1, s, st, hl, hq, hi => by
    rw [List.range'_succ, List.foldl_cons]
    obtain ⟨sc, o⟩ := st
    have := hstep sc o s (by omega) hq hi
    have r := foldl_range'_inv body Q I n hstep len (s + 1) _ (by omega) this.1 this.2
    rwa [show s + 1 + len = s + (len + 1) by omega] at r

/-- **The chunks run the tasks in order**: an invariant `I w` of the output after the tasks
below `w`, kept by each task from any scratch satisfying `Q`, holds after `forEachChunk`. -/
theorem forEachChunk_inv {σ β : Type} (n chunk : Nat) (hc : 0 < chunk) (scratch : σ)
    (body : σ × β → Nat → σ × β) (out : β) (Q : σ → Prop) (I : Nat → β → Prop) (hQ : Q scratch)
    (hstep : ∀ sc o w, w < n → Q sc → I w o → Q (body (sc, o) w).1 ∧ I (w + 1) (body (sc, o) w).2)
    (h0 : I 0 out) : I n (forEachChunk n chunk scratch body out) := by
  have hall : ∀ C, I (min n (C * chunk)) ((List.range C).foldl (fun out c ↦
      ((List.range' (c * chunk) (min chunk (n - c * chunk))).foldl body (scratch, out)).2) out) := by
    intro C
    induction C with
    | zero => simpa using h0
    | succ C ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hle : n ≤ C * chunk
      · -- The chunk is empty.
        rw [show min chunk (n - C * chunk) = 0 by omega, List.range'_zero, List.foldl_nil]
        rwa [show min n ((C + 1) * chunk) = min n (C * chunk) by rw [Nat.succ_mul]; omega]
      · rw [show min n (C * chunk) = C * chunk by omega] at ih
        have r := (foldl_range'_inv body Q I n hstep (min chunk (n - C * chunk)) (C * chunk) (scratch, _)
          (by omega) hQ ih).2
        rwa [show C * chunk + min chunk (n - C * chunk) = min n ((C + 1) * chunk) by
          rw [Nat.succ_mul]; omega] at r
  have := hall ((n + chunk - 1) / chunk)
  rwa [show min n ((n + chunk - 1) / chunk * chunk) = n by
    have h1 := Nat.div_add_mod (n + chunk - 1) chunk
    have h2 := Nat.mod_lt (n + chunk - 1) hc
    have : n ≤ (n + chunk - 1) / chunk * chunk := by rw [Nat.mul_comm]; omega
    omega] at this

/-! ## `contains(&true)` on a slice -/

theorem extract_contains_true (a : Array Bool) (s e : Nat) (h : e ≤ a.size) :
    (a.extract s e).contains true = true ↔ ∃ i, s ≤ i ∧ i < e ∧ a.getD i false = true := by
  rw [Array.contains_iff_mem, Array.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hv⟩
    simp only [Array.size_extract] at hi
    refine ⟨s + i, by omega, by omega, ?_⟩
    rw [Array.getElem_extract] at hv
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hv]
  · rintro ⟨i, hs, he, hv⟩
    refine ⟨i - s, by simp; omega, ?_⟩
    rw [Array.getElem_extract]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at hv
    rw [← hv]
    congr 1
    omega

end ProverAsm.Model.Whir.Induce

end
