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
  `val_succ_top`, `val_succ_bot`, `val_succ_other` step it, `val_out` is the schedule's result.
- `LanesAt`: the words `src (m, j, h) t` (lane `t` of half `h`) are those of the list `L`; `LanesG`,
  the same of ghosts `gh b m j h t`.
- `expS`, `entryOk`, `lanes_step`: an edge's ghosts `σ` carry `LanesAt` to `LanesG`: each entry of
  the new cut's list the lanes the butterflies since the old cut's make from its words, up to the
  order of xors (`xeq`).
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

/-- **A word of a block's row's chunk at lane `c`** (region `nR + j`, `8w` bytes), not yet done,
the block where the closure reads it: the input's. -/
theorem ld_blk [Kraken.Labels] {E : Env} {i c w nR : Nat}
    (hin : s.inPtr + BitVec.ofNat 64 (8 * s.start) = s.blk)
    (hrows : s.Rows d0 E.mem0 i c) (hi : i < s.q) (hc : c + w ≤ s.n) {j o : Nat} (hj : j < s.k)
    (hreg : E.regions[nR + j]? = some (s.row j i + BitVec.ofNat 64 (8 * c), 8 * w)) (ho : o < w) :
    K.ofLane (UInt64.ofBitVec (E.load (nR + j) (8 * o) 8)) = s.inAt d0 (j * s.q + i) (c + o) := by
  rw [load_eq, Env.base_eq hreg]
  show kAt E.mem0 _ = _
  rw [row_chunk, addr_add,
    show 8 * ((j * s.q + i) * s.n + c) + 8 * o = 8 * ((j * s.q + i) * s.n + (c + o)) by ring]
  have he := (hrows i hi (c + o) (by omega) j hj).2 (by unfold Done; omega)
  unfold blkAt at he
  rw [he, inAt, ← hin, addr_add]
  congr 2
  ring

/-- **A word of the source's row's chunk at lane `c`** (region `nR + j`, `8w` bytes), the source's
block as at the entry `d0`, the closure reading it: the input's. -/
theorem ld_src [Kraken.Labels] {E : Env} {i c w nR : Nat} {p : BitVec 64} (hin : s.inPtr = p)
    (hsame : ∀ x < 8 * s.be, E.mem0.get? (s.srcBlk p + BitVec.ofNat 64 x) =
      d0.get? (s.srcBlk p + BitVec.ofNat 64 x))
    (hi : i < s.q) (hc : c + w ≤ s.n) {j o : Nat} (hj : j < s.k)
    (hreg : E.regions[nR + j]? = some (s.srow p j i + BitVec.ofNat 64 (8 * c), 8 * w)) (ho : o < w) :
    K.ofLane (UInt64.ofBitVec (E.load (nR + j) (8 * o) 8)) = s.inAt d0 (j * s.q + i) (c + o) := by
  rw [load_eq, Env.base_eq hreg]
  show kAt E.mem0 _ = _
  rw [srow_chunk, addr_add,
    show 8 * ((j * s.q + i) * s.n + c) + 8 * o = 8 * ((j * s.q + i) * s.n + (c + o)) by ring]
  have hw := word_in (s := s) (r := j * s.q + i) (l := c + o) (slab_row_lt hj hi) (by omega)
  unfold kAt
  rw [wordOf_congr (d := d0) fun x hx => by
    rw [addr_add]
    exact hsame _ (by omega)]
  rw [inAt, hin, srcBlk, addr_add]
  congr 3
  ring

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

/-- Four lanes' words. -/
def srcL (src : Nat → Nat → Nat → Nat → Sym) (m j h : Nat) : List Sym := (List.range 4).map (src m j h)

/-- A butterfly's top lanes: multiplied by the twiddle `T` (`mul`) or kept, from the rows' lanes
`u`, `v`. -/
def topL (T : Sym) (mul : Bool) (u v : List Sym) : List Sym :=
  (List.range 4).map fun t =>
    if mul then mulQ T (u.getD · (.lit 0)) (v.getD · (.lit 0)) t else u.getD t (.lit 0)

/-- A butterfly's bottom lanes: its top's plus `v`. -/
def botL (top v : List Sym) : List Sym :=
  (List.range 4).map fun t => .bin .xor .W64 (top.getD t (.lit 0)) (v.getD t (.lit 0))

/-- **Row `j`'s lanes `c + 4h …` after `m` butterflies, as the edge makes them** from the old cut's
words `src` of the entries `LA`: an entry, or made by butterfly `m - 1` (its twiddle `T k`,
multiplied when `f k`) from its rows' lanes, or, a row it does not touch, as before it. A bottom
takes its top from `LA` when it is there. -/
def expS (sch : List (Nat × Nat × Nat)) (kk : Nat) (LA : List (Nat × Nat × Nat))
    (src : Nat → Nat → Nat → Nat → Sym) (T : Nat → Sym) (f : Nat → Bool) :
    Nat → Nat → Nat → Option (List Sym)
  | 0, j, h => if LA.contains (0, j, h) then some (srcL src 0 j h) else none
  | p + 1, j, h =>
    if LA.contains (p + 1, j, h) then some (srcL src (p + 1) j h) else
    match sch[p]? with
    | none => none
    | some (tp, bt, k) =>
      if j = tp ∨ j = bt then
        if tp < kk ∧ bt < kk ∧ tp ≠ bt then
          match expS sch kk LA src T f p bt h with
          | some v =>
            match (if LA.contains (p + 1, tp, h) then some (srcL src (p + 1) tp h)
                else (expS sch kk LA src T f p tp h).map fun u => topL (T k) (f k) u v) with
            | some top => some (if j = tp then top else botL top v)
            | none => none
          | none => none
        else none
      else expS sch kk LA src T f p j h

/-- **An entry `(m, j, h)` of the new cut's list under the edge `σ`**: its ghosts the lanes `expS`
makes, up to the order of xors (`xeq`, `1000` levels deep). -/
def entryOk (b : Nat) (sch : List (Nat × Nat × Nat)) (kk : Nat) (LA : List (Nat × Nat × Nat))
    (src : Nat → Nat → Nat → Nat → Sym) (σ : List (Nat × Sym)) (T : Nat → Sym) (f : Nat → Bool) :
    Nat × Nat × Nat → Bool
  | (m, j, h) =>
    match expS sch kk LA src T f m j h with
    | some l => (List.range 4).all fun t => xeq 1000 (sv σ (gh b m j h t)) (l.getD t (.lit 0))
    | none => false

/-- **The stores of the lanes after the schedule**: the leaf `Sy` writes to region `nR + j`, at
`32h + 8t`, a word whose lane is the one `expS` makes for the schedule's end, up to the order of
xors. -/
def storesOk (sch : List (Nat × Nat × Nat)) (kk nR : Nat) (LA : List (Nat × Nat × Nat))
    (src : Nat → Nat → Nat → Nat → Sym) (T : Nat → Sym) (f : Nat → Bool) (Sy : SState) : Bool :=
  (List.range kk).all fun j => (List.range 2).all fun h =>
    match expS sch kk LA src T f sch.length j h with
    | some l => (List.range 4).all fun t =>
        match findWrite (nR + j) (32 * h + 8 * t) Sy.mem with
        | some (w, 0) => xeq 1000 w (l.getD t (.lit 0)) &&
            (List.range 8).all fun u => decide (findWrite (nR + j) (32 * h + 8 * t + u) Sy.mem = some (w, u))
        | _ => false
    | none => false

theorem getD_range4 {g : Nat → Sym} {t : Nat} (ht : t < 4) {d : Sym} :
    ((List.range 4).map g).getD t d = g t := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]

section
variable [Kraken.Labels]

/-- **`expS`'s lanes are the schedule's.** -/
theorem expS_sound {s : Shape} {d0 : DataMem} {r c lim : Nat} {src : Nat → Nat → Nat → Nat → Sym}
    {E : Env} {LA : List (Nat × Nat × Nat)} {T : Nat → Sym} {f : Nat → Bool}
    (hA : LanesAt s d0 r c lim src E LA)
    (hT : ∀ k, f k = true → K.ofLane (UInt64.ofBitVec ((T k).eval E)) = s.tws.getD k 0)
    (hz : ∀ k, f k = false → s.tws.getD k 0 = 0) {sch : List (Nat × Nat × Nat)} {kk : Nat}
    (hsch : s.sched = sch) (hkk : s.k = kk) :
    ∀ m j h l, expS sch kk LA src T f m j h = some l → ∀ t < 4, c + 4 * h + t < lim →
      kOf (l.getD t (.lit 0)) E = s.val d0 r (c + 4 * h + t) m j := by
  have hsrc : ∀ m j h, (m, j, h) ∈ LA → ∀ t < 4, c + 4 * h + t < lim →
      kOf ((srcL src m j h).getD t (.lit 0)) E = s.val d0 r (c + 4 * h + t) m j :=
    fun m j h he t ht hl => by rw [srcL, getD_range4 ht]; exact hA _ he t ht hl
  intro m
  induction m with
  | zero =>
    intro j h l hl t ht hlim
    simp only [expS] at hl
    split at hl
    · cases hl
      exact hsrc 0 j h (List.contains_iff_mem.mp (by assumption)) t ht hlim
    · cases hl
  | succ p ih =>
    intro j h l hl t ht hlim
    simp only [expS] at hl
    split at hl
    · cases hl
      exact hsrc _ j h (List.contains_iff_mem.mp (by assumption)) t ht hlim
    split at hl
    · cases hl
    rename_i tp bt k hs
    rw [← hsch] at hs
    split at hl
    · rename_i hj
      split at hl
      · rename_i hk
        obtain ⟨htp, hbt, hne⟩ := hk
        rw [← hkk] at htp hbt
        split at hl
        · rename_i v hv
          have eV := ih bt h v hv t ht hlim
          split at hl
          · rename_i top htop
            -- the top's lanes
            have eT : kOf (top.getD t (.lit 0)) E = s.val d0 r (c + 4 * h + t) (p + 1) tp := by
              split at htop
              · cases htop
                exact hsrc _ tp h (List.contains_iff_mem.mp (by assumption)) t ht hlim
              · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp htop
                have eU := ih tp h u hu t ht hlim
                rw [topL, getD_range4 ht, Shape.val_succ_top hs htp hne]
                cases hf : f k
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [eU, hz k hf, bfly_fst, zero_mul, add_zero]
                · simp only [↓reduceIte]
                  rw [(bfly_mul (us := (u.getD · (.lit 0))) (vs := (v.getD · (.lit 0))) ht (hT k hf)).1,
                    eU, eV]
            cases hl
            split
            · rename_i hjt
              subst hjt
              exact eT
            · rename_i hjt
              have hjb : j = bt := hj.resolve_left hjt
              subst hjb
              rw [botL, getD_range4 ht, kOf_bxor, eT, eV, Shape.val_succ_bot hs hbt,
                Shape.val_succ_top hs htp hne, bfly_snd, bfly_fst]
          · cases hl
        · cases hl
      · cases hl
    · rename_i hj
      rw [Shape.val_succ_other fun x hx => ?_]
      · exact ih j h l hl t ht hlim
      · rw [hs] at hx
        cases hx
        exact ⟨fun e => hj (.inl e.symm), fun e => hj (.inr e.symm)⟩

/-- **An edge's lanes**: the old cut's words `LanesAt`, the new cut's ghosts `LanesG`, each entry
`entryOk`; the twiddles `T k` where the edge multiplies (`f k`), zero where it skips. -/
theorem lanes_step {s : Shape} {d0 : DataMem} {r c lim b : Nat} {src : Nat → Nat → Nat → Nat → Sym}
    {E : Env} {LA LB : List (Nat × Nat × Nat)} {σ : List (Nat × Sym)} {T : Nat → Sym}
    {f : Nat → Bool} (hA : LanesAt s d0 r c lim src E LA)
    (hT : ∀ k, f k = true → K.ofLane (UInt64.ofBitVec ((T k).eval E)) = s.tws.getD k 0)
    (hz : ∀ k, f k = false → s.tws.getD k 0 = 0) {sch : List (Nat × Nat × Nat)} {kk : Nat}
    (hsch : s.sched = sch) (hkk : s.k = kk) (hchk : LB.all (entryOk b sch kk LA src σ T f) = true) :
    LanesG s d0 r c lim b (gOf σ E) LB := by
  rintro ⟨m, j, h⟩ he t ht hlim
  have hok := List.all_eq_true.mp hchk _ he
  show kOf (sv σ (gh b m j h t)) E = _
  simp only [entryOk] at hok
  split at hok
  · rename_i l hl
    have hx := List.all_eq_true.mp hok t (List.mem_range.mpr ht)
    rw [kOf_xeq hx]
    exact expS_sound hA hT hz hsch hkk m j h l hl t ht hlim
  · cases hok

/-- **The stored words** are the schedule's outputs. -/
theorem stores_sound {s : Shape} {d0 : DataMem} {r c lim : Nat} {src : Nat → Nat → Nat → Nat → Sym}
    {E : Env} {LA : List (Nat × Nat × Nat)} {T : Nat → Sym} {f : Nat → Bool}
    (hA : LanesAt s d0 r c lim src E LA)
    (hT : ∀ k, f k = true → K.ofLane (UInt64.ofBitVec ((T k).eval E)) = s.tws.getD k 0)
    (hz : ∀ k, f k = false → s.tws.getD k 0 = 0) {sch : List (Nat × Nat × Nat)} {kk nR : Nat}
    (hsch : s.sched = sch) (hkk : s.k = kk) {Sy : SState}
    (hst : storesOk sch kk nR LA src T f Sy = true) :
    ∀ j < kk, ∀ h < 2, ∀ t < 4, ∃ w, (∀ u < 8, findWrite (nR + j) (32 * h + 8 * t + u) Sy.mem = some (w, u)) ∧
      (c + 4 * h + t < lim → kOf w E = (s.out d0 r (c + 4 * h + t)).getD j 0) := by
  intro j hj h hh t ht
  have h1 := List.all_eq_true.mp hst j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 h (List.mem_range.mpr hh)
  split at h2
  · rename_i l hl
    have h3 := List.all_eq_true.mp h2 t (List.mem_range.mpr ht)
    split at h3
    · rename_i w hw
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h3
      refine ⟨w, h3.2, fun hlim => ?_⟩
      rw [kOf_xeq h3.1, expS_sound hA hT hz hsch hkk _ j h l hl t ht hlim, ← hsch, Shape.val_out]
    · cases h3
  · cases h2

end

end

end ProverAsm.Commit.X64.RunLayers
