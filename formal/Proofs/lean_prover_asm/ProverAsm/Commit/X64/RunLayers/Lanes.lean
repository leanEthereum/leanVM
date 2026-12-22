module

public import ProverAsm.Commit.X64.RunLayers.Bfly
public import ProverAsm.Commit.X64.RunLayers.Rows

/-!
# `run_layers`' fused closures: a group's lanes between the butterflies

A fused closure runs its schedule on eight lanes of a group at a time, four to a 256-bit word, and
keeps each row's words where it likes: in a YMM register, in a frame slot, or not yet computed (a
bottom row's `v + u'` is often taken when it is stored). Between two cuts some butterflies happen,
multiplied or skipped by their twiddle's test.

- `Shape.val`: row `j`'s word of lane `l` of group `r` after the schedule's first `m` butterflies;
  `val_succ_top`, `val_succ_bot`, `val_skip` step it, `val_out` is the schedule's result.
- `LanesAt`: the words `src (m, j, h) t` (lane `t` of half `h`) are those of the list `L`; `LanesG`,
  the same of ghosts `gh b m j h t`.
- `entryOk`, `lanes_step`: an edge's ghosts `σ` carry `LanesAt` to `LanesG`: each entry of the new
  cut's list kept, or the top or the bottom of the butterfly that made it, from the current words of
  its two rows, as xors of the same leaves (`XorEq`).
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters

set_option Elab.async false

@[expose] public section

theorem length_runSchedule (sch : List (Nat × Nat × Nat)) (t : Array K) (x : List K) :
    (runSchedule sch t x).length = x.length := by
  induction sch generalizing x with
  | nil => rfl
  | cons b sch ih =>
    obtain ⟨tp, bt, k⟩ := b
    simp only [runSchedule, List.foldl_cons] at ih ⊢
    rw [ih, List.length_set, List.length_set]

/-- The schedule's first `m + 1` butterflies: the first `m`, then butterfly `m`. -/
theorem runSchedule_take_succ {sch : List (Nat × Nat × Nat)} {m tp bt k : Nat}
    (hm : sch[m]? = some (tp, bt, k)) (t : Array K) (x : List K) :
    runSchedule (sch.take (m + 1)) t x =
      let y := runSchedule (sch.take m) t x
      let o := bfly (t.getD k 0) (y.getD tp 0) (y.getD bt 0)
      (y.set tp o.1).set bt o.2 := by
  simp only [runSchedule, List.take_add_one, hm, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- Rows `j` untouched by the butterflies from `a` to `b`. -/
def noTouch (sch : List (Nat × Nat × Nat)) (j a b : Nat) : Bool :=
  (List.range' a (b - a)).all fun m => match sch[m]? with
    | some x => x.1 != j && x.2.1 != j
    | none => true

namespace Shape

variable (s : Shape)

/-- **Row `j`'s word of lane `l` of group `r`** after the schedule's first `m` butterflies, from the
input `d0`. -/
def val (d0 : DataMem) (r l m j : Nat) : K :=
  (runSchedule (s.sched.take m) s.tws ((List.range s.k).map fun i ↦ s.inAt d0 (i * s.q + r) l)).getD j 0

variable {s} {d0 : DataMem} {r l : Nat}

theorem length_val (m : Nat) :
    (runSchedule (s.sched.take m) s.tws ((List.range s.k).map fun i ↦ s.inAt d0 (i * s.q + r) l)).length =
      s.k := by
  rw [length_runSchedule, List.length_map, List.length_range]

theorem val_zero {j : Nat} (hj : j < s.k) : s.val d0 r l 0 j = s.inAt d0 (j * s.q + r) l := by
  simp [val, runSchedule, hj]

/-- After the whole schedule: the lane's output. -/
theorem val_out (j : Nat) : s.val d0 r l s.sched.length j = (s.out d0 r l).getD j 0 := by
  simp only [val, out, List.take_length]

/-- **A butterfly's top row.** -/
theorem val_succ_top {m tp bt k : Nat} (hm : s.sched[m]? = some (tp, bt, k)) (htp : tp < s.k)
    (hne : tp ≠ bt) :
    s.val d0 r l (m + 1) tp =
      (bfly (s.tws.getD k 0) (s.val d0 r l m tp) (s.val d0 r l m bt)).1 := by
  have hl := length_val (s := s) (d0 := d0) (r := r) (l := l) m
  simp only [val, runSchedule_take_succ hm, List.getD_eq_getElem?_getD, List.getElem?_set,
    hl, Ne.symm hne, htp, ↓reduceIte, Option.getD_some]

/-- **A butterfly's bottom row.** -/
theorem val_succ_bot {m tp bt k : Nat} (hm : s.sched[m]? = some (tp, bt, k)) (hbt : bt < s.k) :
    s.val d0 r l (m + 1) bt =
      (bfly (s.tws.getD k 0) (s.val d0 r l m tp) (s.val d0 r l m bt)).2 := by
  have hl := length_val (s := s) (d0 := d0) (r := r) (l := l) m
  simp only [val, runSchedule_take_succ hm, List.getD_eq_getElem?_getD, List.getElem?_set,
    List.length_set, hl, hbt, ↓reduceIte, Option.getD_some]

/-- **A row a butterfly does not touch.** -/
theorem val_succ_other {m j : Nat} (hm : ∀ x, s.sched[m]? = some x → x.1 ≠ j ∧ x.2.1 ≠ j) :
    s.val d0 r l (m + 1) j = s.val d0 r l m j := by
  cases h : s.sched[m]? with
  | none =>
    simp only [val, List.take_add_one, h, Option.toList_none, List.append_nil]
  | some x =>
    obtain ⟨tp, bt, k⟩ := x
    obtain ⟨h1, h2⟩ := hm _ h
    simp only [val, runSchedule_take_succ h, List.getD_eq_getElem?_getD, List.getElem?_set,
      h1, h2, ↓reduceIte]

/-- **A row untouched from `a` to `b`.** -/
theorem val_skip {j a b : Nat} (h : noTouch s.sched j a b = true) (hab : a ≤ b) :
    s.val d0 r l b j = s.val d0 r l a j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : noTouch s.sched j a (a + n) = true := by
      simp only [noTouch, List.all_eq_true, List.mem_range'_1] at h ⊢
      exact fun m hm => h m ⟨hm.1, by omega⟩
    rw [← Nat.add_assoc, val_succ_other fun x hx => ?_, ih hn (by omega)]
    simp only [noTouch, List.all_eq_true, List.mem_range'_1] at h
    have := h (a + n) ⟨by omega, by omega⟩
    rw [hx] at this
    simpa using this

end Shape

/-- Ghost `(m, j, h, t)` from base `b`: lane `t` of half `h` of row `j`, made by the `m`-th butterfly
(`0`: the input). -/
def gh (b m j h t : Nat) : Nat := b + 4 * (16 * m + 2 * j + h) + t

section
variable [Kraken.Labels]

/-- **The words `src`** of the entries `(m, j, h)` of `L`: lane `t` of half `h` of row `j` after `m`
butterflies, lanes `c …` of group `r` below `lim` (a tail's lanes past `n` are padding). -/
def LanesAt (s : Shape) (d0 : DataMem) (r c lim : Nat) (src : Nat → Nat → Nat → Nat → Sym) (E : Env)
    (L : List (Nat × Nat × Nat)) : Prop :=
  ∀ e ∈ L, ∀ t < 4, c + 4 * e.2.2 + t < lim →
    kOf (src e.1 e.2.1 e.2.2 t) E = s.val d0 r (c + 4 * e.2.2 + t) e.1 e.2.1

/-- **The ghosts from `b`** of the entries of `L`. -/
def LanesG (s : Shape) (d0 : DataMem) (r c lim b : Nat) (g : Nat → BitVec 64)
    (L : List (Nat × Nat × Nat)) : Prop :=
  ∀ e ∈ L, ∀ t < 4, c + 4 * e.2.2 + t < lim →
    kg g (gh b e.1 e.2.1 e.2.2 t) = s.val d0 r (c + 4 * e.2.2 + t) e.1 e.2.1

/-- The ghosts from `b` as words. -/
def ghS (b : Nat) (m j h t : Nat) : Sym := .var (gh b m j h t)

theorem LanesG.at {s : Shape} {d0 : DataMem} {r c lim b : Nat} {E : Env} {L : List (Nat × Nat × Nat)}
    (h : LanesG s d0 r c lim b E.vars L) : LanesAt s d0 r c lim (ghS b) E L := h

end

/-- The current word of row `j`, half `h`, before butterfly `p`: an entry of `L` no butterfly since
touched. -/
def cur (sch : List (Nat × Nat × Nat)) (L : List (Nat × Nat × Nat)) (j h p : Nat) :
    Option (Nat × Nat × Nat) :=
  L.find? fun e => e.2.1 == j && e.2.2 == h && decide (e.1 ≤ p) && noTouch sch j e.1 p

theorem cur_spec {sch : List (Nat × Nat × Nat)} {L : List (Nat × Nat × Nat)} {j h p : Nat}
    {e : Nat × Nat × Nat} (he : cur sch L j h p = some e) :
    e ∈ L ∧ e.2.1 = j ∧ e.2.2 = h ∧ e.1 ≤ p ∧ noTouch sch j e.1 p = true := by
  have h1 := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨List.mem_of_find?_eq_some he, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- A butterfly's top lane `t`: multiplied by the twiddle `T k` (`f k`) or kept, from the rows'
words `eu`, `ev`. -/
def topS (T : Nat → Sym) (f : Nat → Bool) (src : Nat → Nat → Nat → Nat → Sym)
    (eu ev : Nat × Nat × Nat) (k t : Nat) : Sym :=
  if f k then mulQ (T k) (src eu.1 eu.2.1 eu.2.2) (src ev.1 ev.2.1 ev.2.2) t else src eu.1 eu.2.1 eu.2.2 t

/-- **An entry `(m, j, h)` of the new cut's list under the edge `σ`**: kept, or made by butterfly
`m - 1`, its top or its bottom (from the top inline, or from the top's word in the old list). -/
def entryOk (b : Nat) (s : Shape) (LA : List (Nat × Nat × Nat)) (src : Nat → Nat → Nat → Nat → Sym)
    (σ : List (Nat × Sym)) (T : Nat → Sym) (f : Nat → Bool) : Nat × Nat × Nat → Bool
  | (m, j, h) =>
    (LA.contains (m, j, h) && (List.range 4).all fun t => sv σ (gh b m j h t) == src m j h t) ||
    match m with
    | 0 => false
    | p + 1 =>
      match s.sched[p]? with
      | some (tp, bt, k) =>
        match cur s.sched LA tp h p, cur s.sched LA bt h p with
        | some eu, some ev =>
          decide (tp < s.k) && decide (bt < s.k) && tp != bt &&
            ((j == tp && (List.range 4).all fun t =>
                XorEq (sv σ (gh b (p + 1) j h t)) (topS T f src eu ev k t)) ||
              (j == bt && (List.range 4).all fun t =>
                XorEq (sv σ (gh b (p + 1) j h t))
                    (.bin .xor .W64 (topS T f src eu ev k t) (src ev.1 ev.2.1 ev.2.2 t)) ||
                  (LA.contains (p + 1, tp, h) && XorEq (sv σ (gh b (p + 1) j h t))
                    (.bin .xor .W64 (src (p + 1) tp h t) (src ev.1 ev.2.1 ev.2.2 t)))))
        | _, _ => false
      | none => false

section
variable [Kraken.Labels]

/-- **An edge's lanes**: the old cut's words `LanesAt`, the new cut's ghosts `LanesG`, each entry
`entryOk`; the twiddles `T k` where the edge multiplies (`f k`), zero where it skips. -/
theorem lanes_step {s : Shape} {d0 : DataMem} {r c lim b : Nat} {src : Nat → Nat → Nat → Nat → Sym}
    {E : Env} {LA LB : List (Nat × Nat × Nat)} {σ : List (Nat × Sym)} {T : Nat → Sym}
    {f : Nat → Bool} (hA : LanesAt s d0 r c lim src E LA)
    (hT : ∀ k, f k = true → K.ofLane (UInt64.ofBitVec ((T k).eval E)) = s.tws.getD k 0)
    (hz : ∀ k, f k = false → s.tws.getD k 0 = 0) (hchk : LB.all (entryOk b s LA src σ T f) = true) :
    LanesG s d0 r c lim b (gOf σ E) LB := by
  rintro ⟨m, j, h⟩ he t ht hlim
  have hok := List.all_eq_true.mp hchk _ he
  show kOf (sv σ (gh b m j h t)) E = _
  simp only [entryOk, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hok
  rcases hok with ⟨hm, hk⟩ | hok
  · rw [hk t ht]
    exact hA _ hm t ht hlim
  obtain _ | p := m
  · simp at hok
  simp only at hok
  split at hok
  · rename_i tp bt k hs
    split at hok
    · rename_i eu ev hu hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
        List.all_eq_true, List.mem_range, List.contains_iff_mem] at hok
      obtain ⟨⟨⟨htp, hbt⟩, hne⟩, hok⟩ := hok
      obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := cur_spec hu
      obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := cur_spec hv
      -- the rows' words before the butterfly
      have eU : kOf (src eu.1 eu.2.1 eu.2.2 t) E = s.val d0 r (c + 4 * h + t) p tp := by
        have := hA _ hu1 t ht (by rw [hu3]; exact hlim)
        rw [show s.val d0 r (c + 4 * eu.2.2 + t) eu.1 eu.2.1 = s.val d0 r (c + 4 * h + t) eu.1 tp by
          rw [hu2, hu3]] at this
        exact this.trans (Shape.val_skip hu5 hu4).symm
      have eV : kOf (src ev.1 ev.2.1 ev.2.2 t) E = s.val d0 r (c + 4 * h + t) p bt := by
        have := hA _ hv1 t ht (by rw [hv3]; exact hlim)
        rw [show s.val d0 r (c + 4 * ev.2.2 + t) ev.1 ev.2.1 = s.val d0 r (c + 4 * h + t) ev.1 bt by
          rw [hv2, hv3]] at this
        exact this.trans (Shape.val_skip hv5 hv4).symm
      have eT : kOf (topS T f src eu ev k t) E =
          (bfly (s.tws.getD k 0) (s.val d0 r (c + 4 * h + t) p tp)
            (s.val d0 r (c + 4 * h + t) p bt)).1 := by
        unfold topS
        cases hf : f k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eU, hz k hf, bfly_fst, zero_mul, add_zero]
        · simp only [↓reduceIte]
          rw [(bfly_mul (us := src eu.1 eu.2.1 eu.2.2) (vs := src ev.1 ev.2.1 ev.2.2) ht (hT k hf)).1,
            eU, eV]
      rcases hok with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · rw [kOf_xorEq (hx t ht), eT, Shape.val_succ_top hs htp hne]
      · rw [Shape.val_succ_bot hs hbt, bfly_snd, ← bfly_fst]
        rcases hx t ht with hx | ⟨hm, hx⟩
        · rw [kOf_xorEq hx, kOf_bxor, eT, eV]
        · rw [kOf_xorEq hx, kOf_bxor, eV, hA _ hm t ht hlim, Shape.val_succ_top hs htp hne]
    · simp at hok
  · simp at hok

end

end

end ProverAsm.Commit.X64.RunLayers
