/-
  Aggregation.Guest.Packed.MNet

  Lane networks over columns held in several chunks: `Net`'s stages within every chunk, and swaps
  and selects between chunks, lane by lane.
-/

module

public import Aggregation.Guest.Packed.Join
public import Aggregation.Guest.Packed.Chunks

/-!
# Networks over chunked columns

The kernel refuses `Nat.pow 2 k` past `k = 2^24` (its numeral cap, `LEAN_NAT_MAX_SIZE`, bounds the
base's size times the exponent), and the lane tests build their masks with it, so a column of more than
`2^18` lanes of 64 bits is held in **chunks**: a list `A` whose chunk `b` holds lanes `[b·n, (b + 1)·n)`
(`Chunks.lane A w n i`). A stage (`MStage`) moves lanes at a distance `D`:

* within chunks (`inter = false`, `D = d`): `Net`'s swap or select in every chunk, chunk `b`
  steered by control chunk `K[b]`; `swapOk` and `selOk` keep every move inside its chunk;
* between chunks (`inter = true`, `D = d·n`): lane `j` of chunk `b` with lane `j` of chunk `b + d`
  (a swap, steered by chunk `b`'s control) or of chunk `b - d` (a select, steered by chunk `b`'s),
  a few bitwise operations on whole chunks, no shift.

`MNet.run_spec` has `Net.run_spec`'s shape: one map `σ` of `[0, m·n)`, fixed by the control alone,
moves the lanes of every column of `m` chunks, onto when every stage swaps. A network too large for
one declaration is cut into pieces between columns given as literals, each piece its own
`run_spec`; their maps compose (`Into.comp`, `Onto.comp`).

A lane check over chunks is `allOne` on each (`allOneM`, `allOneM_spec`); the next lane crosses a
chunk's border through `nextChunk` (`lane_nextChunk`), and `nextMask` marks the lanes that have
one. `sortJoinOkM` is `Join`'s sort join over chunks (`joinM_spec`).

A stage builds each chunk's new value once, as an entry of a list (`tab`), so the kernel shares it
between the chunks that read it.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- A stage over columns of chunks of `n` lanes: a swap (`swap`) or a select, at distance `d` lanes
within every chunk (`inter = false`) or `d` chunks between them (`inter = true`), lane `j` of chunk
`b` steered by bit `s` of lane `j` of control chunk `K[b]`. -/
structure MStage where
  swap : Bool
  inter : Bool
  d : ℕ
  K : List ℕ
  s : ℕ

/-- The chunks `f 0, …, f (m - 1)`. -/
def tab (m : ℕ) (f : ℕ → ℕ) : List ℕ := List.map f (List.range m)

namespace MStage

/-- Chunk `b`'s control mask. -/
def C (w n : ℕ) (g : MStage) (b : ℕ) : ℕ := ctl w n (List.getD g.K b 0) g.s

/-- What chunks `b` and `b + d` exchange: their difference where chunk `b`'s control is set. -/
def X (w n : ℕ) (g : MStage) (A : List ℕ) (b : ℕ) : ℕ :=
  Nat.land (Nat.xor (List.getD A b 0) (List.getD A (Nat.add b g.d) 0)) (C w n g b)

/-- Chunk `b` after the stage, `Xs` the exchanges `X` of every chunk. -/
def chunk (w n : ℕ) (g : MStage) (A Xs : List ℕ) (b : ℕ) : ℕ :=
  Bool.rec
    (Bool.rec (sel w n g.d (C w n g b) (List.getD A b 0)) (swapIn w n g.d (C w n g b) (List.getD A b 0)) g.swap)
    (Bool.rec
      (Nat.xor (List.getD A b 0) (Nat.land (Nat.xor (List.getD A b 0) (List.getD A (Nat.sub b g.d) 0)) (C w n g b)))
      (Nat.xor (Nat.xor (List.getD A b 0) (List.getD Xs b 0))
        (Bool.rec (List.getD Xs (Nat.sub b g.d) 0) 0 (Nat.blt b g.d)))
      g.swap)
    g.inter

/-- The `m` chunks after the stage. -/
def apply (w n m : ℕ) (g : MStage) (A : List ℕ) : List ℕ := tab m (chunk w n g A (tab m (X w n g A)))

/-- Chunk `b`'s control is valid: within chunks `Net`'s checks; between chunks, a swap's partner
chunk exists and the swaps are disjoint, a select's source chunk exists. -/
def okAt (w n m : ℕ) (g : MStage) (b : ℕ) : Bool :=
  Bool.rec
    (Bool.rec (selOk w g.d (C w n g b)) (swapOk w n g.d (C w n g b)) g.swap)
    (Bool.rec (Nat.ble g.d b || Nat.beq (C w n g b) 0)
      ((Nat.blt (Nat.add b g.d) m || Nat.beq (C w n g b) 0) &&
        Nat.beq (Nat.land (C w n g b) (C w n g (Nat.add b g.d))) 0)
      g.swap)
    g.inter

/-- The control of global lane `i`. -/
def cl (w n : ℕ) (g : MStage) (i : ℕ) : Bool := (Chunks.lane g.K w n i).testBit g.s

/-- The distance in lanes. -/
def dist (n : ℕ) (g : MStage) : ℕ := if g.inter then g.d * n else g.d

/-- Where the stage takes global lane `i` from. -/
def σ (w n : ℕ) (g : MStage) (i : ℕ) : ℕ :=
  if g.swap then swapσ (g.cl w n) (g.dist n) i else selσ (g.cl w n) (g.dist n) i

end MStage

namespace MNet

/-- The stages in order, over `m` chunks. -/
def run (w n m : ℕ) (st : List MStage) (A : List ℕ) : List ℕ := List.foldl (fun A g ↦ MStage.apply w n m g A) A st

/-- Every stage's control is valid on every chunk. -/
def ok (w n m : ℕ) (st : List MStage) : Bool := List.all st fun g ↦ List.all (List.range m) (MStage.okAt w n m g)

end MNet

/-- The swaps of `cl` at distance `d` are disjoint and inside `[0, N)`. -/
def SwapsIn (N d : ℕ) (cl : ℕ → Bool) : Prop :=
  (∀ i < N, d ≤ i → ¬ (cl i = true ∧ cl (i - d) = true)) ∧ ∀ i < N, cl i = true → i + d < N

/-- The selects of `cl` at distance `d` read inside `[0, N)`. -/
def SelsIn (N d : ℕ) (cl : ℕ → Bool) : Prop := ∀ i < N, cl i = true → d ≤ i

/-! ## Maps -/

theorem Into.comp {N : ℕ} {σ τ : ℕ → ℕ} (h1 : Into N σ) (h2 : Into N τ) : Into N (σ ∘ τ) :=
  fun i hi ↦ h1 _ (h2 i hi)

theorem Onto.comp {N : ℕ} {σ τ : ℕ → ℕ} (h1 : Onto N σ) (h2 : Onto N τ) : Onto N (σ ∘ τ) := fun j hj ↦ by
  obtain ⟨k, hk, rfl⟩ := h1 j hj
  obtain ⟨i, hi, rfl⟩ := h2 k hk
  exact ⟨i, hi, rfl⟩

section Maps

variable {N d : ℕ} {cl : ℕ → Bool}

theorem SwapsIn.lt (h : SwapsIn N d cl) {i : ℕ} (hi : i < N) : swapσ cl d i < N := by
  unfold swapσ; split_ifs with h1 h2
  · exact h.2 i hi h1
  · omega
  · exact hi

theorem SwapsIn.invol (h : SwapsIn N d cl) {i : ℕ} (hi : i < N) : swapσ cl d (swapσ cl d i) = i := by
  obtain ⟨hd, hin⟩ := h
  by_cases c : cl i = true
  · have h1 := hin i hi c
    have h2 : cl (i + d) = false := by
      have := hd (i + d) h1 (by omega); rw [Nat.add_sub_cancel] at this; simpa [c] using this
    have e1 : swapσ cl d i = i + d := by simp [swapσ, c]
    have e2 : swapσ cl d (i + d) = i := by simp [swapσ, h2, c]
    rw [e1, e2]
  · by_cases c' : d ≤ i ∧ cl (i - d) = true
    · have e1 : swapσ cl d i = i - d := by simp [swapσ, c, c']
      have e2 : swapσ cl d (i - d) = i := by simp [swapσ, c'.2, Nat.sub_add_cancel c'.1]
      rw [e1, e2]
    · have e1 : swapσ cl d i = i := by simp [swapσ, c, c']
      rw [e1, e1]

theorem SwapsIn.onto (h : SwapsIn N d cl) : Onto N (swapσ cl d) := fun _ hj ↦ ⟨_, h.lt hj, h.invol hj⟩

theorem SelsIn.lt (_ : SelsIn N d cl) {i : ℕ} (hi : i < N) : selσ cl d i < N := by
  unfold selσ; split_ifs <;> omega

end Maps

/-! ## Stages -/

variable {w n m : ℕ}

theorem getD_tab {f : ℕ → ℕ} {b : ℕ} (hb : b < m) : (tab m f).getD b 0 = f b := by
  simp [tab, List.getD_eq_getElem?_getD, hb]

theorem div_mod_add (hn : 0 < n) {b j : ℕ} (hj : j < n) : (n * b + j) / n = b ∧ (n * b + j) % n = j :=
  ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

theorem add_inj (hn : 0 < n) {a b x y : ℕ} (hx : x < n) (hy : y < n) (h : n * a + x = n * b + y) : a = b ∧ x = y := by
  have h1 := div_mod_add hn (b := a) hx
  have h2 := div_mod_add hn (b := b) hy
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem lt_mul_of {b j : ℕ} (hb : b < m) (hj : j < n) : n * b + j < m * n := by
  have : n * (b + 1) ≤ n * m := Nat.mul_le_mul_left n hb
  rw [Nat.mul_succ] at this; rw [Nat.mul_comm m]; omega

theorem split_lt (hn : 0 < n) {i : ℕ} (hi : i < m * n) : i / n < m ∧ i % n < n ∧ n * (i / n) + i % n = i :=
  ⟨(Nat.div_lt_iff_lt_mul hn).2 hi, Nat.mod_lt _ hn, Nat.div_add_mod i n⟩

theorem lane_chunks_add (hn : 0 < n) (A : List ℕ) {b j : ℕ} (hj : j < n) :
    Chunks.lane A w n (n * b + j) = lane (A.getD b 0) w j := by
  unfold Chunks.lane; rw [(div_mod_add hn hj).1, (div_mod_add hn hj).2]

namespace MStage

variable {g : MStage}

/-- Chunk `b`'s control, lane by lane. -/
def ccl (w : ℕ) (g : MStage) (b j : ℕ) : Bool := (lane (g.K.getD b 0) w j).testBit g.s

theorem cl_add (hn : 0 < n) {b j : ℕ} (hj : j < n) : g.cl w n (n * b + j) = g.ccl w b j := by
  unfold cl ccl; rw [lane_chunks_add hn _ hj]

theorem isCtl_C (hw : 0 < w) (hs : g.s < w) (b : ℕ) : IsCtl w n (g.ccl w b) (g.C w n b) := isCtl_ctl hw hs _

theorem lane_C (hw : 0 < w) (hs : g.s < w) (b : ℕ) {j : ℕ} (hj : j < n) {x : ℕ} (hx : x < 2 ^ w) :
    x &&& lane (g.C w n b) w j = if g.ccl w b j then x else 0 := by
  rw [(isCtl_C (n := n) hw hs b).2 j hj, and_mask hx]

theorem ccl_off (hw : 0 < w) (hs : g.s < w) {b j : ℕ} (hj : j < n) (h : g.C w n b = 0) : g.ccl w b j = false := by
  have := (isCtl_C (n := n) hw hs b).2 j hj
  rw [h, lane_zero_left] at this
  have h1 := Nat.one_lt_two_pow hw.ne'
  cases c : g.ccl w b j
  · rfl
  · rw [c] at this; simp at this; omega

theorem ccl_disj (hw : 0 < w) (hs : g.s < w) {a b j : ℕ} (hj : j < n) (h : g.C w n a &&& g.C w n b = 0) :
    ¬ (g.ccl w a j = true ∧ g.ccl w b j = true) := by
  rintro ⟨c1, c2⟩
  have := congrArg (lane · w j) h
  simp only [lane_land, lane_zero_left, (isCtl_C (n := n) hw hs a).2 j hj, (isCtl_C (n := n) hw hs b).2 j hj,
    c1, c2, ↓reduceIte, Nat.and_self] at this
  have := Nat.one_lt_two_pow hw.ne'; omega

theorem chunk_intra (h : g.inter = false) (A Xs : List ℕ) (b : ℕ) :
    g.chunk w n A Xs b = if g.swap then swapIn w n g.d (g.C w n b) (A.getD b 0) else sel w n g.d (g.C w n b) (A.getD b 0) := by
  unfold chunk; rw [h]; cases g.swap <;> rfl

theorem chunk_inter_swap (h : g.inter = true) (h' : g.swap = true) (A Xs : List ℕ) (b : ℕ) :
    g.chunk w n A Xs b = A.getD b 0 ^^^ Xs.getD b 0 ^^^ (if b < g.d then 0 else Xs.getD (b - g.d) 0) := by
  unfold chunk; rw [h, h']
  by_cases hb : b < g.d
  · simp only [hb, ↓reduceIte, Nat.blt_eq.mpr hb]; rfl
  · rw [ite_eq_right hb, show Nat.blt b g.d = false from Bool.eq_false_iff.mpr fun h ↦ hb (Nat.blt_eq.mp h)]; rfl

theorem chunk_inter_sel (h : g.inter = true) (h' : g.swap = false) (A Xs : List ℕ) (b : ℕ) :
    g.chunk w n A Xs b = A.getD b 0 ^^^ ((A.getD b 0 ^^^ A.getD (b - g.d) 0) &&& g.C w n b) := by
  unfold chunk; rw [h, h']; rfl

/-- **A stage within chunks.** -/
theorem spec_intra (hw : 0 < w) (hn : 0 < n) (hs : g.s < w) (hi : g.inter = false)
    (hok : ∀ b < m, g.okAt w n m b = true) (A : List ℕ) (hA : ∀ b < m, A.getD b 0 < 2 ^ (w * n)) :
    (if g.swap then SwapsIn (m * n) g.d (g.cl w n) else SelsIn (m * n) g.d (g.cl w n)) ∧
      ∀ b < m, (g.apply w n m A).getD b 0 < 2 ^ (w * n) ∧
        ∀ j < n, lane ((g.apply w n m A).getD b 0) w j = Chunks.lane A w n (g.σ w n (n * b + j)) := by
  have hd : g.dist n = g.d := by simp [dist, hi]
  unfold σ; rw [hd]
  cases hsw : g.swap
  · -- selects
    have hk : ∀ b < m, ∀ j < n, g.ccl w b j = true → g.d ≤ j := fun b hb ↦ by
      have := hok b hb; simp only [okAt, hi, hsw] at this
      exact selOk_spec hw (isCtl_C hw hs b) this
    refine ⟨fun i hi c ↦ ?_, fun b hb ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := split_lt hn hi
      rw [← h3, cl_add hn h2] at c
      have := hk _ h1 _ h2 c; omega
    · rw [apply, getD_tab hb, chunk_intra hi, hsw]; exact sel_lt (isCtl_C hw hs b)
    · have hk' := (isCtl_C (n := n) hw hs b)
      have hs' : selOk w g.d (g.C w n b) = true := by have := hok b hb; simpa [okAt, hi, hsw] using this
      rw [apply, getD_tab hb, chunk_intra hi, hsw]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sel_spec hw hk' hs' hj]
      unfold selσ; rw [cl_add hn hj]
      split_ifs with c
      · have := hk b hb j hj c
        rw [show n * b + j - g.d = n * b + (j - g.d) by omega, lane_chunks_add hn _ (by omega)]
      · rw [lane_chunks_add hn _ hj]
  · -- swaps
    have hsk : ∀ b < m, swapOk w n g.d (g.C w n b) = true := fun b hb ↦ by
      have := hok b hb; simpa [okAt, hi, hsw] using this
    have hin : ∀ b < m, ∀ j < n, g.ccl w b j = true → j + g.d < n := fun b hb ↦
      (swapOk_spec hw (isCtl_C hw hs b) (hsk b hb)).2
    have hdis : ∀ b < m, ∀ j < n, g.d ≤ j → ¬ (g.ccl w b j = true ∧ g.ccl w b (j - g.d) = true) := fun b hb ↦
      (swapOk_spec hw (isCtl_C hw hs b) (hsk b hb)).1
    -- a set lane's partner is in its chunk
    have back : ∀ b < m, ∀ j < n, (g.d ≤ n * b + j ∧ g.cl w n (n * b + j - g.d) = true) ↔
        (g.d ≤ j ∧ g.ccl w b (j - g.d) = true) := by
      intro b hb j hj
      constructor
      · rintro ⟨h1, h2⟩
        have hlt : n * b + j - g.d < m * n := by have := lt_mul_of hb hj; omega
        obtain ⟨b1, j1, e1⟩ := split_lt hn hlt
        rw [← e1, cl_add hn j1] at h2
        have := hin _ b1 _ j1 h2
        obtain ⟨e0, e⟩ := add_inj (a := (n * b + j - g.d) / n) (b := b) hn
          (by omega : (n * b + j - g.d) % n + g.d < n) hj (by omega)
        exact ⟨by omega, by rw [e0] at h2; rw [show j - g.d = (n * b + j - g.d) % n by omega]; exact h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        rw [show n * b + j - g.d = n * b + (j - g.d) by omega, cl_add hn (by omega)]; exact h2
    have hS : SwapsIn (m * n) g.d (g.cl w n) := by
      refine ⟨fun i hi hdi ⟨c1, c2⟩ ↦ ?_, fun i hi c ↦ ?_⟩
      · obtain ⟨h1, h2, h3⟩ := split_lt hn hi
        rw [← h3] at hdi c1 c2
        rw [cl_add hn h2] at c1
        obtain ⟨h4, h5⟩ := (back _ h1 _ h2).1 ⟨hdi, c2⟩
        exact hdis _ h1 _ h2 h4 ⟨c1, h5⟩
      · obtain ⟨h1, h2, h3⟩ := split_lt hn hi
        rw [← h3, cl_add hn h2] at c
        have := hin _ h1 _ h2 c
        have := lt_mul_of h1 (show i % n + g.d < n from this)
        omega
    refine ⟨hS, fun b hb ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
    · rw [apply, getD_tab hb, chunk_intra hi, hsw]; exact swapIn_lt (isCtl_C hw hs b) (hA b hb)
    · rw [apply, getD_tab hb, chunk_intra hi, hsw]
      simp only [↓reduceIte]
      rw [swapIn_spec hw (isCtl_C hw hs b) (hsk b hb) hj]
      have hσ : swapσ (g.cl w n) g.d (n * b + j) = n * b + swapσ (g.ccl w b) g.d j := by
        unfold swapσ; rw [cl_add hn hj]
        by_cases c : g.ccl w b j = true
        · simp only [c, ↓reduceIte]; omega
        · simp only [c, Bool.false_eq_true, ↓reduceIte]
          by_cases c' : g.d ≤ j ∧ g.ccl w b (j - g.d) = true
          · rw [ite_eq_left ((back b hb j hj).2 c'), ite_eq_left c']; omega
          · rw [ite_eq_right (fun h ↦ c' ((back b hb j hj).1 h)), ite_eq_right c']
      rw [hσ, lane_chunks_add hn _ (swapσ_lt hw (isCtl_C hw hs b) (hsk b hb) hj)]

/-- **A stage between chunks.** -/
theorem spec_inter (hw : 0 < w) (hn : 0 < n) (hs : g.s < w) (hi : g.inter = true)
    (hok : ∀ b < m, g.okAt w n m b = true) (A : List ℕ) (hA : ∀ b < m, A.getD b 0 < 2 ^ (w * n)) :
    (if g.swap then SwapsIn (m * n) (g.d * n) (g.cl w n) else SelsIn (m * n) (g.d * n) (g.cl w n)) ∧
      ∀ b < m, (g.apply w n m A).getD b 0 < 2 ^ (w * n) ∧
        ∀ j < n, lane ((g.apply w n m A).getD b 0) w j = Chunks.lane A w n (g.σ w n (n * b + j)) := by
  have hd : g.dist n = g.d * n := by simp [dist, hi]
  have hCl : ∀ b, g.C w n b < 2 ^ (w * n) := fun b ↦ (isCtl_C hw hs b).1
  unfold σ; rw [hd]
  cases hsw : g.swap
  · -- selects from chunk `b - d`
    have hk : ∀ b < m, b < g.d → g.C w n b = 0 := fun b hb hbd ↦ by
      have := hok b hb; simp only [okAt, hi, hsw] at this
      simpa [Nat.not_le.mpr hbd] using this
    have hk' : ∀ b < m, ∀ j < n, g.ccl w b j = true → g.d ≤ b := fun b hb j hj c ↦ by
      by_contra hbd
      rw [ccl_off hw hs hj (hk b hb (by omega))] at c; cases c
    refine ⟨fun i hi c ↦ ?_, fun b hb ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := split_lt hn hi
      rw [← h3, cl_add hn h2] at c
      have := hk' _ h1 _ h2 c
      have := Nat.mul_le_mul_right n this
      rw [Nat.mul_comm (i / n)] at this; omega
    · rw [apply, getD_tab hb, chunk_inter_sel hi hsw]
      exact Nat.xor_lt_two_pow (hA b hb) (Nat.and_lt_two_pow _ (hCl b))
    · rw [apply, getD_tab hb, chunk_inter_sel hi hsw]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [lane_xor, lane_land, lane_xor, lane_C hw hs b hj (Nat.xor_lt_two_pow (lane_lt _ _ _) (lane_lt _ _ _))]
      unfold selσ; rw [cl_add hn hj]
      split_ifs with c
      · have := hk' b hb j hj c
        rw [show n * b + j - g.d * n = n * (b - g.d) + j by rw [Nat.mul_sub, Nat.mul_comm g.d]; have := Nat.mul_le_mul_left n this; omega,
          lane_chunks_add hn _ hj, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · rw [Nat.xor_zero, lane_chunks_add hn _ hj]
  · -- swaps with chunk `b + d`
    have hk1 : ∀ b < m, ∀ j < n, g.ccl w b j = true → b + g.d < m := fun b hb j hj c ↦ by
      have := hok b hb; simp only [okAt, hi, hsw, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at this
      rcases this.1 with h | h
      · exact h
      · rw [ccl_off hw hs hj h] at c; cases c
    have hk2 : ∀ b < m, ∀ j < n, ¬ (g.ccl w b j = true ∧ g.ccl w (b + g.d) j = true) := fun b hb j hj ↦ by
      have := hok b hb; simp only [okAt, hi, hsw, Bool.and_eq_true, Nat.beq_eq] at this
      exact ccl_disj hw hs hj this.2
    have hS : SwapsIn (m * n) (g.d * n) (g.cl w n) := by
      refine ⟨fun i hi hdi ⟨c1, c2⟩ ↦ ?_, fun i hi c ↦ ?_⟩
      · obtain ⟨h1, h2, h3⟩ := split_lt hn hi
        have hbd : g.d ≤ i / n := by
          by_contra h; have := Nat.mul_le_mul_left n (show i / n + 1 ≤ g.d by omega)
          rw [Nat.mul_succ, Nat.mul_comm n g.d] at this; omega
        have e : i - g.d * n = n * (i / n - g.d) + i % n := by
          rw [Nat.mul_sub, Nat.mul_comm g.d]; have := Nat.mul_le_mul_left n hbd; omega
        rw [e, cl_add hn h2] at c2
        rw [← h3, cl_add hn h2] at c1
        exact hk2 (i / n - g.d) (by omega) _ h2 ⟨c2, by rw [Nat.sub_add_cancel hbd]; exact c1⟩
      · obtain ⟨h1, h2, h3⟩ := split_lt hn hi
        rw [← h3, cl_add hn h2] at c
        have := lt_mul_of (hk1 _ h1 _ h2 c) h2
        rw [Nat.mul_add, Nat.mul_comm n g.d] at this; omega
    have hX : ∀ b < m, ∀ j < n, lane ((tab m (g.X w n A)).getD b 0) w j =
        if g.ccl w b j then lane (A.getD b 0) w j ^^^ lane (A.getD (b + g.d) 0) w j else 0 := fun b hb j hj ↦ by
      rw [getD_tab hb]
      show lane ((A.getD b 0 ^^^ A.getD (b + g.d) 0) &&& g.C w n b) w j = _
      rw [lane_land, lane_xor,
        lane_C hw hs b hj (Nat.xor_lt_two_pow (lane_lt _ _ _) (lane_lt _ _ _))]
    refine ⟨hS, fun b hb ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
    · rw [apply, getD_tab hb, chunk_inter_swap hi hsw]
      have hXl : ∀ c < m, (tab m (g.X w n A)).getD c 0 < 2 ^ (w * n) := fun c hc ↦ by
        rw [getD_tab hc]; exact Nat.and_lt_two_pow _ (hCl c)
      refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hA b hb) (hXl b hb)) ?_
      split_ifs
      · exact Nat.two_pow_pos _
      · exact hXl _ (by omega)
    · rw [apply, getD_tab hb, chunk_inter_swap hi hsw]
      simp only [↓reduceIte]
      have hlz : ∀ x : ℕ, lane (if b < g.d then 0 else x) w j = if b < g.d then 0 else lane x w j := fun x ↦ by
        split_ifs <;> simp
      rw [lane_xor, lane_xor, hlz, hX b hb j hj]
      unfold swapσ; rw [cl_add hn hj]
      by_cases c : g.ccl w b j = true
      · have h1 := hk1 b hb j hj c
        rw [ite_eq_left c, ite_eq_left c, show n * b + j + g.d * n = n * (b + g.d) + j by rw [Nat.mul_add, Nat.mul_comm g.d]; omega,
          lane_chunks_add hn _ hj]
        have : (if b < g.d then 0 else lane ((tab m (g.X w n A)).getD (b - g.d) 0) w j) = 0 := by
          split_ifs with hbd
          · rfl
          · rw [hX _ (by omega) j hj]
            have := hk2 (b - g.d) (by omega) j hj
            rw [Nat.sub_add_cancel (by omega)] at this
            rw [ite_eq_right (fun h ↦ this ⟨h, c⟩)]
        rw [this, Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · rw [ite_eq_right c, ite_eq_right c, Nat.xor_zero]
        by_cases c' : g.d * n ≤ n * b + j ∧ g.cl w n (n * b + j - g.d * n) = true
        · have hbd : g.d ≤ b := by
            by_contra h; have := Nat.mul_le_mul_left n (show b + 1 ≤ g.d by omega)
            rw [Nat.mul_succ, Nat.mul_comm n g.d] at this; omega
          have e : n * b + j - g.d * n = n * (b - g.d) + j := by
            rw [Nat.mul_sub, Nat.mul_comm g.d]; have := Nat.mul_le_mul_left n hbd; omega
          have c2 := c'.2
          rw [e, cl_add hn hj] at c2
          rw [ite_eq_left c', e, lane_chunks_add hn _ hj, ite_eq_right (by omega), hX _ (by omega) j hj, ite_eq_left c2,
            Nat.sub_add_cancel hbd, Nat.xor_comm (lane (A.getD (b - g.d) 0) w j), ← Nat.xor_assoc, Nat.xor_self,
            Nat.zero_xor]
        · rw [ite_eq_right c', lane_chunks_add hn _ hj]
          split_ifs with hbd
          · rw [Nat.xor_zero]
          · rw [hX _ (by omega) j hj]
            have e : n * b + j - g.d * n = n * (b - g.d) + j := by
              rw [Nat.mul_sub, Nat.mul_comm g.d]; have := Nat.mul_le_mul_left n (show g.d ≤ b by omega); omega
            have : g.ccl w (b - g.d) j = false := by
              by_contra h
              refine c' ⟨?_, ?_⟩
              · have := Nat.mul_le_mul_left n (show g.d ≤ b by omega); rw [Nat.mul_comm n g.d] at this; omega
              · rw [e, cl_add hn hj]; simpa using h
            rw [ite_eq_right (by simp [this]), Nat.xor_zero]

/-- **A stage moves every column's lanes by `σ`**, into `[0, m·n)`, onto when it swaps. -/
theorem spec (hw : 0 < w) (hn : 0 < n) (hs : g.s < w) (hok : (List.range m).all (g.okAt w n m) = true) :
    Into (m * n) (g.σ w n) ∧ (g.swap = true → Onto (m * n) (g.σ w n)) ∧
      ∀ A : List ℕ, (∀ b < m, A.getD b 0 < 2 ^ (w * n)) → (∀ b < m, (g.apply w n m A).getD b 0 < 2 ^ (w * n)) ∧
        ∀ i < m * n, Chunks.lane (g.apply w n m A) w n i = Chunks.lane A w n (g.σ w n i) := by
  have hok' : ∀ b < m, g.okAt w n m b = true := fun b hb ↦ by
    simp only [List.all_eq_true, List.mem_range] at hok; exact hok b hb
  have key : (if g.swap then SwapsIn (m * n) (g.dist n) (g.cl w n) else SelsIn (m * n) (g.dist n) (g.cl w n)) ∧
      ∀ A : List ℕ, (∀ b < m, A.getD b 0 < 2 ^ (w * n)) → ∀ b < m, (g.apply w n m A).getD b 0 < 2 ^ (w * n) ∧
        ∀ j < n, lane ((g.apply w n m A).getD b 0) w j = Chunks.lane A w n (g.σ w n (n * b + j)) := by
    cases hi : g.inter
    · have hd : g.dist n = g.d := by simp [dist, hi]
      rw [hd]
      exact ⟨(spec_intra hw hn hs hi hok' [] (by simp)).1, fun A hA ↦ (spec_intra hw hn hs hi hok' A hA).2⟩
    · have hd : g.dist n = g.d * n := by simp [dist, hi]
      rw [hd]
      exact ⟨(spec_inter hw hn hs hi hok' [] (by simp)).1, fun A hA ↦ (spec_inter hw hn hs hi hok' A hA).2⟩
  obtain ⟨hmap, hlanes⟩ := key
  have hinto : Into (m * n) (g.σ w n) := fun i hi ↦ by
    unfold σ; split_ifs at hmap ⊢
    · exact hmap.lt hi
    · exact SelsIn.lt hmap hi
  refine ⟨hinto, fun hsw ↦ ?_, fun A hA ↦ ⟨fun b hb ↦ (hlanes A hA b hb).1, fun i hi ↦ ?_⟩⟩
  · rw [ite_eq_left hsw] at hmap
    intro j hj; obtain ⟨i, hi, he⟩ := hmap.onto j hj
    exact ⟨i, hi, by unfold σ; rw [ite_eq_left hsw]; exact he⟩
  · obtain ⟨h1, h2, h3⟩ := split_lt hn hi
    rw [← h3, lane_chunks_add hn _ h2]
    exact (hlanes A hA _ h1).2 _ h2

end MStage

/-- **A network over chunked columns moves lanes by one map, the same for every column**: lane `i`
of the output is lane `σ i` of the input, `σ` into `[0, m·n)`, onto when every stage swaps. -/
theorem MNet.run_spec (hw : 0 < w) (hn : 0 < n) : ∀ (st : List MStage), (∀ g ∈ st, g.s < w) → MNet.ok w n m st = true →
    ∃ σ : ℕ → ℕ, Into (m * n) σ ∧ ((∀ g ∈ st, g.swap = true) → Onto (m * n) σ) ∧
      ∀ A : List ℕ, (∀ b < m, A.getD b 0 < 2 ^ (w * n)) → (∀ b < m, (MNet.run w n m st A).getD b 0 < 2 ^ (w * n)) ∧
        ∀ i < m * n, Chunks.lane (MNet.run w n m st A) w n i = Chunks.lane A w n (σ i)
  | [], _, _ => ⟨id, fun i hi ↦ hi, fun _ j hj ↦ ⟨j, hj, rfl⟩, fun A hA ↦ ⟨hA, fun _ _ ↦ rfl⟩⟩
  | g :: st, hs, hok => by
    simp only [MNet.ok, List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨σ, hin, hon, hrun⟩ := MNet.run_spec hw hn st (fun g' h ↦ hs g' (List.mem_cons_of_mem _ h)) hok.2
    obtain ⟨gin, gon, glanes⟩ := MStage.spec hw hn (hs g List.mem_cons_self) hok.1
    have e : ∀ A, MNet.run w n m (g :: st) A = MNet.run w n m st (g.apply w n m A) := fun _ ↦ rfl
    refine ⟨g.σ w n ∘ σ, gin.comp hin, fun h ↦ (gon (h g List.mem_cons_self)).comp
      (hon fun g' h' ↦ h g' (List.mem_cons_of_mem _ h')), fun A hA ↦ ?_⟩
    obtain ⟨b1, l1⟩ := glanes A hA
    obtain ⟨b2, l2⟩ := hrun _ b1
    exact ⟨by rw [e]; exact b2, fun i hi ↦ by rw [e, l2 i hi, l1 _ (hin i hi)]; rfl⟩

/-! ## Checks over chunks -/

section Checks

/-- Chunk `b` of the column of next lanes: lane `j` is lane `n·b + j + 1` of `A` (`lane_nextChunk`). -/
def nextChunk (w n : ℕ) (A : List ℕ) (b : ℕ) : ℕ :=
  Nat.lor (Nat.shiftRight (List.getD A b 0) w)
    (Nat.shiftLeft (Nat.mod (List.getD A (Nat.add b 1) 0) (Nat.pow 2 w)) (Nat.mul w (Nat.sub n 1)))

/-- Chunk `b` of the column whose lane `i` is `1` when lane `i + 1` is among the `m·n`, else `0`. -/
def nextMask (w n m b : ℕ) : ℕ := Bool.rec (ones w (Nat.sub n 1)) (ones w n) (Nat.blt (Nat.add b 1) m)

/-- **Every lane of every chunk `b < m` of a check is `1`**, `X b k` chunk `b` of column `k`. -/
def allOneM (w n m : ℕ) (X : ℕ → ℕ → ℕ) (e : LExp) : Bool := List.all (List.range m) fun b ↦ allOne w n (X b) e

/-- The join's check on chunked sorted columns `K'` and `D'`. -/
def joinOkM (w n m : ℕ) (K' D' : List ℕ) : Bool :=
  allOneM w n m (fun b k ↦ [K'.getD b 0, D'.getD b 0, nextChunk w n K' b, nextChunk w n D' b, nextMask w n m b].getD k 0)
    (LExp.joinE (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

/-- **Sorted by a network over chunks, joined**: `sortJoinOk` over `m` chunks. -/
def sortJoinOkM (w n m : ℕ) (st : List MStage) (K D : List ℕ) : Bool :=
  MNet.ok w n m st && joinOkM w n m (MNet.run w n m st K) (MNet.run w n m st D)

theorem allOneM_spec (hw : 2 ≤ w) {X : ℕ → ℕ → ℕ} {e : LExp} (h : allOneM w n m X e = true) :
    ∀ b < m, ∀ j < n, LExp.evalLane w (fun k ↦ lane (X b k) w j) e = 1 := fun b hb ↦ by
  simp only [allOneM, List.all_eq_true, List.mem_range] at h
  exact allOne_spec hw (h b hb)

theorem lane_nextChunk (hn : 0 < n) {A : List ℕ} {b j : ℕ} (hA : A.getD b 0 < 2 ^ (w * n)) (hj : j < n) :
    lane (nextChunk w n A b) w j = Chunks.lane A w n (n * b + j + 1) := by
  show lane ((A.getD b 0 >>> w) ||| ((A.getD (b + 1) 0 % 2 ^ w) <<< (w * (n - 1)))) w j = _
  rw [lane_lor, lane_shiftRight, lane_shiftLeft]
  by_cases hjn : j + 1 < n
  · rw [ite_eq_right (by omega), Nat.or_zero, Nat.add_assoc, lane_chunks_add hn _ hjn]
  · have hj' : j = n - 1 := by omega
    rw [ite_eq_left (by omega), lane_eq_zero_of_lt hA (by omega), Nat.zero_or, hj', Nat.sub_self, lane_zero_right,
      Nat.mod_mod, show n * b + (n - 1) + 1 = n * (b + 1) + 0 by rw [Nat.mul_succ]; omega,
      lane_chunks_add hn _ hn, lane_zero_right]

theorem lane_nextMask (hw : 0 < w) {b j : ℕ} (hb : b < m) (hj : j < n) :
    lane (nextMask w n m b) w j = if n * b + j + 1 < m * n then 1 else 0 := by
  unfold nextMask
  by_cases h : b + 1 < m
  · rw [show Nat.blt (Nat.add b 1) m = true from Nat.blt_eq.mpr h,
      ite_eq_left (by have := lt_mul_of h hj; rw [Nat.mul_succ] at this; omega)]
    exact lane_ones hw hj
  · rw [show Nat.blt (Nat.add b 1) m = false from Bool.eq_false_iff.mpr fun h' ↦ h (Nat.blt_eq.mp h')]
    have hm : m = b + 1 := by omega
    subst hm
    by_cases hj' : j < n - 1
    · rw [ite_eq_left (by rw [Nat.succ_mul, Nat.mul_comm]; omega)]; exact lane_ones hw hj'
    · rw [ite_eq_right (by rw [Nat.succ_mul, Nat.mul_comm]; omega)]
      exact lane_eq_zero_of_lt (ones_lt hw) (show n - 1 ≤ j by omega)

/-- **A sort join over chunks**: when the network sorts and the join's check holds, any two input rows
of the same key carry the same data (keys and data below `2^(w-1)`). -/
theorem joinM_spec (hw : 2 ≤ w) (hn : 0 < n) {st : List MStage} (hs : ∀ g ∈ st, g.s < w)
    (hsw : ∀ g ∈ st, g.swap = true) {K D : List ℕ} (hK : ∀ b < m, K.getD b 0 < 2 ^ (w * n))
    (hD : ∀ b < m, D.getD b 0 < 2 ^ (w * n)) (hk : ∀ a < m * n, Chunks.lane K w n a < 2 ^ (w - 1))
    (hd : ∀ a < m * n, Chunks.lane D w n a < 2 ^ (w - 1)) (h : sortJoinOkM w n m st K D = true) :
    ∀ a c, a < m * n → c < m * n → Chunks.lane K w n a = Chunks.lane K w n c →
      Chunks.lane D w n a = Chunks.lane D w n c := by
  have hw0 : 0 < w := by omega
  simp only [sortJoinOkM, Bool.and_eq_true] at h
  obtain ⟨σ, hin, hon, hrun⟩ := MNet.run_spec hw0 hn st hs h.1
  obtain ⟨bK, rK⟩ := hrun K hK
  obtain ⟨bD, rD⟩ := hrun D hD
  have hc := allOneM_spec hw h.2
  set g := fun i ↦ Chunks.lane K w n (σ i)
  set E := fun i ↦ Chunks.lane D w n (σ i)
  have hmod : ∀ {x : ℕ}, x < 2 ^ (w - 1) → x % 2 ^ (w - 1) = x := fun hx ↦ Nat.mod_eq_of_lt hx
  have step : ∀ i, i + 1 < m * n → g i ≤ g (i + 1) ∧ (g i = g (i + 1) → E i = E (i + 1)) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := split_lt hn (show i < m * n by omega)
    have hl := hc _ h1 _ h2
    have ev : ∀ k, LExp.evalLane w (fun k ↦ lane ([(MNet.run w n m st K).getD (i / n) 0, (MNet.run w n m st D).getD (i / n) 0,
        nextChunk w n (MNet.run w n m st K) (i / n), nextChunk w n (MNet.run w n m st D) (i / n),
        nextMask w n m (i / n)].getD k 0) w (i % n)) (.var k) =
        lane ([(MNet.run w n m st K).getD (i / n) 0, (MNet.run w n m st D).getD (i / n) 0,
          nextChunk w n (MNet.run w n m st K) (i / n), nextChunk w n (MNet.run w n m st D) (i / n),
          nextMask w n m (i / n)].getD k 0) w (i % n) :=
      fun k ↦ Nat.mod_eq_of_lt (lane_lt _ _ _)
    have := LExp.joinE_spec hw hl (by rw [ev]; simp [lane_nextMask hw0 h1 h2, h3, hi])
    simp only [ev, List.getD_cons_zero, List.getD_cons_succ, lane_nextChunk hn (bK _ h1) h2,
      lane_nextChunk hn (bD _ h1) h2, h3] at this
    rw [← lane_chunks_add hn _ h2, ← lane_chunks_add hn _ h2, h3, rK i (by omega), rD i (by omega),
      rK (i + 1) hi, rD (i + 1) hi] at this
    rw [hmod (hk _ (hin i (by omega))), hmod (hk _ (hin (i + 1) hi)), hmod (hd _ (hin i (by omega))),
      hmod (hd _ (hin (i + 1) hi))] at this
    exact this
  intro a c ha hc' hac
  obtain ⟨i, hi, rfl⟩ := hon hsw a ha
  obtain ⟨j, hj, rfl⟩ := hon hsw c hc'
  have run := join_run (g := g) (D := E) (fun i h ↦ (step i h).1) (fun i h ↦ (step i h).2)
  rcases Nat.le_total i j with hij | hij
  · exact run i j hij hj hac
  · exact (run j i hij hi hac.symm).symm

end Checks

end
end LeanVM.Guest.Packed
