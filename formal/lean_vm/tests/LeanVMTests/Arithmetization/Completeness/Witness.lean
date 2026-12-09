import LeanVM.Arithmetization.Completeness.Theorem
import LeanVMTests.Arithmetization.Completeness.Fixture
import LeanVM.Arithmetization.Completeness.Witness

/-!
# Tests: the witness and completeness

The parts, in order:

* No witness represents a run over the row cap
* Constraint completeness
* The prover data of the witness
-/

/-!
## No witness represents a run over the row cap

A valid execution is unbounded: its steps are limited only by the memory `κ ≤ 30`, and `JUMP` loads
the frame pointer from memory, so frames `g^(4 j)` can fill all `2^30` cells. For every program
that starts with forty-one `SET_CONSTANT [g^0] g` and a `JUMP [g^1, g^2, g^3]` and has a
sentinel slot (`Shape`), the run that loops over `2^28` frames, forty-one steps each, is a valid
execution of `41 * 2^28 + 1` steps (`long_run_valid`).

A witness that satisfies `Caps` has at most `2^30` rows in each of its eight tables, and one that
represents a trace has a row for every step of it, with the state it steps from: distinct steps of
a run that halts are distinct states, so distinct rows. Hence a witness that satisfies `Caps` and
represents a valid trace has at most `8 * 2^30` steps in the trace (`steps_le_rows`), and no
witness represents the long run (`completeness_fails_on_long_run`). So the row cap `hrows` of
`constraintCompleteness_rows` cannot be dropped (`completeness_needs_rows`).
-/

namespace LeanVMTests.Arithmetization.Completeness.LongRun

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open Air.Flat (EnsembleWitness)
open LeanVMTests.Arithmetization.Completeness.Fixture

/-- The number of frames. -/
def J : ℕ := 2 ^ 28

/-- The image, at `κ = 30`, for the sentinel counter `fin`. -/
def img (fin : K) : MemoryImage 30 := fun n ↦
  if (n : ℕ) % 4 = 2 then (if (n : ℕ) / 4 = J - 1 then ofK fin else ofK g)
  else if (n : ℕ) % 4 = 3 then
    (if (n : ℕ) / 4 = J - 1 then ofK 1 else ofK (addressOfIndex (4 * ((n : ℕ) / 4 + 1))))
  else ofK g

/-- The memory of `2^30` cells holds `4 J` cells, `J` frames of four. -/
theorem two_pow_30 : (2 : ℕ) ^ 30 = 4 * J := by norm_num [J]

/-- Reading the address of a cell of the image gives the cell. -/
theorem read_img (fin : K) (n : ℕ) (hn : n < 2 ^ 30) :
    (img fin).read (addressOfIndex n) = some (img fin ⟨n, hn⟩) :=
  MemoryImage.read_gpow (by decide) (img fin) ⟨n, hn⟩

/-- Cell `4 j` of the image holds `g`: the operand of the `SET_CONSTANT`. -/
theorem img_cell0 (fin : K) (j : ℕ) (hj : j < J) :
    img fin ⟨4 * j, by have := two_pow_30; omega⟩ = ofK g := by
  unfold img
  simp

/-- Cell `4 j + 1` holds `g`: the `JUMP` condition, nonzero. -/
theorem img_cell1 (fin : K) (j : ℕ) (hj : j < J) :
    img fin ⟨4 * j + 1, by have := two_pow_30; omega⟩ = ofK g := by
  unfold img
  simp

/-- Cell `4 j + 2` holds `g`, the `JUMP` destination (slot `1`), except in the last frame. -/
theorem img_cell2 (fin : K) (j : ℕ) (hj : j < J) (hne : j ≠ J - 1) :
    img fin ⟨4 * j + 2, by have := two_pow_30; omega⟩ = ofK g := by
  unfold img
  have h1 : (4 * j + 2) % 4 = 2 := by omega
  have h2 : (4 * j + 2) / 4 ≠ J - 1 := by omega
  simp [h1, h2]

/-- In the last frame that cell holds the sentinel counter. -/
theorem img_cell2_last (fin : K) :
    img fin ⟨4 * (J - 1) + 2, by have := two_pow_30; unfold J at *; omega⟩ = ofK fin := by
  unfold img
  have h1 : (4 * (J - 1) + 2) % 4 = 2 := by unfold J; omega
  have h2 : (4 * (J - 1) + 2) / 4 = J - 1 := by unfold J; omega
  simp [h1, h2]

/-- Cell `4 j + 3` holds the next frame pointer `g^(4 (j + 1))`, except in the last frame. -/
theorem img_cell3 (fin : K) (j : ℕ) (hj : j < J) (hne : j ≠ J - 1) :
    img fin ⟨4 * j + 3, by have := two_pow_30; omega⟩ = ofK (addressOfIndex (4 * (j + 1))) := by
  unfold img
  have h1 : (4 * j + 3) % 4 ≠ 2 := by omega
  have h2 : (4 * j + 3) % 4 = 3 := by omega
  have h3 : (4 * j + 3) / 4 ≠ J - 1 := by omega
  have h4 : (4 * j + 3) / 4 = j := by omega
  simp [h2, h4, hne]

/-- In the last frame that cell holds `1`, the final frame pointer. -/
theorem img_cell3_last (fin : K) :
    img fin ⟨4 * (J - 1) + 3, by have := two_pow_30; unfold J at *; omega⟩ = ofK 1 := by
  unfold img
  have h2 : (4 * (J - 1) + 3) % 4 = 3 := by unfold J; omega
  have h3 : (4 * (J - 1) + 3) / 4 = J - 1 := by unfold J; omega
  simp [h2, h3]

/-- Slots `0 … 40` are `SET_CONSTANT [g^0] g`, slot `41` is `JUMP [g^1, g^2, g^3]`, and the
sentinel slot lies beyond them. -/
structure Shape (prog : LeanIsaProgram) : Prop where
  /-- The first forty-one slots set the cell at the frame pointer to `g`. -/
  sets : ∀ s, s ≤ 40 → prog.fetch (addressOfIndex s) = some (.setConstant (addressOfIndex 0)
      (ofK g))
  /-- Slot `41` jumps to slot `1` in the frame its third cell names. -/
  jump : prog.fetch (addressOfIndex 41) = some (.jump (addressOfIndex 1) (addressOfIndex 2)
      (addressOfIndex 3))
  /-- The program has at least `2^6` slots, so the sentinel is past slot `41`. -/
  big : 6 ≤ prog.logSize

/-- The sentinel counter is none of the slots `0 … 41`. -/
theorem Shape.pcFinal_ne {prog : LeanIsaProgram} (h : Shape prog) {s : ℕ} (hs : s ≤ 41) :
    prog.pcFinal ≠ addressOfIndex s := fun heq ↦
  gpow_ne_pcFinal prog (n := s) (by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h.big
    omega) heq.symm

/-! ### Steps -/

theorem set_step (prog : LeanIsaProgram) (fin : K) {s j : ℕ}
    (hs : prog.fetch (addressOfIndex s) = some (.setConstant (addressOfIndex 0) (ofK g))) (hj :
        j < J) :
    step prog (img fin) ⟨addressOfIndex s, addressOfIndex (4 * j)⟩ = some ⟨addressOfIndex (s + 1),
        addressOfIndex (4 * j)⟩ := by
  have hlt : 4 * j < 2 ^ 30 := by have := two_pow_30; omega
  have hr : (img fin).read (addressOfIndex (4 * j)) = some (ofK g) := by
    rw [read_img fin (4 * j) hlt, img_cell0 fin j hj]
  have hmul : addressOfIndex (4 * j) * addressOfIndex 0 = addressOfIndex (4 * j) := by
    show g ^ (4 * j) * g ^ 0 = g ^ (4 * j)
    rw [pow_zero, mul_one]
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex s, addressOfIndex (4 * j)⟩) hs]
  have hex := executeWith_set_of_read (read := (img fin).read) (r := ⟨addressOfIndex s, addressOfIndex (4 * j)⟩) (o := addressOfIndex 0)
    (k := ofK g) (by show (img fin).read (addressOfIndex (4 * j) * addressOfIndex 0) = _; rw [hmul]; exact hr)
  show executeWith (img fin).read ⟨addressOfIndex s, addressOfIndex (4 * j)⟩ (.setConstant
      (addressOfIndex 0) (ofK g)) = _
  rw [hex, gpow_succ]
  rfl

/-- The `JUMP` in frame `4 j` goes to slot `1` in frame `4 (j + 1)`. -/
theorem jump_loop (prog : LeanIsaProgram) (fin : K) {j : ℕ} (hj : j < J) (hne : j ≠ J - 1)
    (h41 : prog.fetch (addressOfIndex 41) = some (.jump (addressOfIndex 1) (addressOfIndex 2)
        (addressOfIndex 3))) :
    step prog (img fin) ⟨addressOfIndex 41, addressOfIndex (4 * j)⟩ = some ⟨addressOfIndex 1,
        addressOfIndex (4 * (j + 1))⟩ := by
  have hlt : ∀ o, o ≤ 3 → 4 * j + o < 2 ^ 30 := by intro o ho; have := two_pow_30; omega
  have m1 : addressOfIndex (4 * j) * addressOfIndex 1 = addressOfIndex (4 * j + 1) := (pow_add g (4
      * j) 1).symm
  have m2 : addressOfIndex (4 * j) * addressOfIndex 2 = addressOfIndex (4 * j + 2) := (pow_add g (4
      * j) 2).symm
  have m3 : addressOfIndex (4 * j) * addressOfIndex 3 = addressOfIndex (4 * j + 3) := (pow_add g (4
      * j) 3).symm
  have hc : (img fin).read (addressOfIndex (4 * j) * addressOfIndex 1) = some (ofK g) := by
    rw [m1, read_img fin _ (hlt 1 (by norm_num)), img_cell1 fin j hj]
  have hd : (img fin).read (addressOfIndex (4 * j) * addressOfIndex 2) = some (ofK g) := by
    rw [m2, read_img fin _ (hlt 2 (by norm_num)), img_cell2 fin j hj hne]
  have hf : (img fin).read (addressOfIndex (4 * j) * addressOfIndex 3) = some (ofK (addressOfIndex
      (4 * (j + 1)))) := by
    rw [m3, read_img fin _ (hlt 3 (by norm_num)), img_cell3 fin j hj hne]
  have hex := executeWith_jump_taken (read := (img fin).read) (r := ⟨addressOfIndex 41,
      addressOfIndex (4 * j)⟩)
    (oc := addressOfIndex 1) (od := addressOfIndex 2) (of := addressOfIndex 3) (c := g) (d := g) (f
        := addressOfIndex (4 * (j + 1)))
    hc hd hf g_ne_zero
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 41, addressOfIndex (4 * j)⟩) h41]
  show executeWith (img fin).read ⟨addressOfIndex 41, addressOfIndex (4 * j)⟩ (.jump (addressOfIndex
      1) (addressOfIndex 2) (addressOfIndex 3)) = _
  rw [hex, show addressOfIndex 1 = g from pow_one g]

/-- The `JUMP` in the last frame goes to the sentinel with frame pointer `1`. -/
theorem jump_last (prog : LeanIsaProgram) (fin : K)
    (h41 : prog.fetch (addressOfIndex 41) = some (.jump (addressOfIndex 1) (addressOfIndex 2)
        (addressOfIndex 3))) :
    step prog (img fin) ⟨addressOfIndex 41, addressOfIndex (4 * (J - 1))⟩ = some ⟨fin, 1⟩ := by
  have hlt : ∀ o, o ≤ 3 → 4 * (J - 1) + o < 2 ^ 30 := by
    intro o ho; have := two_pow_30; unfold J at *; omega
  have m1 : addressOfIndex (4 * (J - 1)) * addressOfIndex 1 = addressOfIndex (4 * (J - 1) + 1) :=
    (pow_add g (4 * (J - 1)) 1).symm
  have m2 : addressOfIndex (4 * (J - 1)) * addressOfIndex 2 = addressOfIndex (4 * (J - 1) + 2) :=
    (pow_add g (4 * (J - 1)) 2).symm
  have m3 : addressOfIndex (4 * (J - 1)) * addressOfIndex 3 = addressOfIndex (4 * (J - 1) + 3) :=
    (pow_add g (4 * (J - 1)) 3).symm
  have hJ : J - 1 < J := by unfold J; omega
  have hc : (img fin).read (addressOfIndex (4 * (J - 1)) * addressOfIndex 1) = some (ofK g) := by
    rw [m1, read_img fin _ (hlt 1 (by norm_num)), img_cell1 fin (J - 1) hJ]
  have hd : (img fin).read (addressOfIndex (4 * (J - 1)) * addressOfIndex 2) = some (ofK fin) := by
    rw [m2, read_img fin _ (hlt 2 (by norm_num)), img_cell2_last fin]
  have hf : (img fin).read (addressOfIndex (4 * (J - 1)) * addressOfIndex 3) = some (ofK (1 :
      K)) := by
    rw [m3, read_img fin _ (hlt 3 (by norm_num)), img_cell3_last fin]
  have hex := executeWith_jump_taken (read := (img fin).read) (r := ⟨addressOfIndex 41,
      addressOfIndex (4 * (J - 1))⟩)
    (oc := addressOfIndex 1) (od := addressOfIndex 2) (of := addressOfIndex 3) (c := g) (d := fin)
        (f := 1) hc hd hf g_ne_zero
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 41, addressOfIndex (4 * (J - 1))⟩) h41]
  exact hex

/-! ### Runs -/

theorem run_sets (prog : LeanIsaProgram) (fin : K) (sh : Shape prog) {j : ℕ} (hj : j < J) :
    ∀ m s, s + m ≤ 41 →
      run prog (img fin) m ⟨addressOfIndex s, addressOfIndex (4 * j)⟩ = some ⟨addressOfIndex (s +
          m), addressOfIndex (4 * j)⟩ := by
  intro m
  induction m with
  | zero => intro s _; rfl
  | succ m ih =>
    intro s hs
    have hpc : (⟨addressOfIndex s, addressOfIndex (4 * j)⟩ : Registers K).pc ≠ prog.pcFinal :=
      fun h ↦ sh.pcFinal_ne (by omega) h.symm
    have h1 := run_one hpc (set_step prog fin (sh.sets s (by omega)) hj)
    have h2 := ih (s + 1) (by omega)
    have := run_trans h1 h2
    rw [show 1 + m = m + 1 by omega, show s + 1 + m = s + (m + 1) by omega] at this
    exact this

/-- The 40 `SET_CONSTANT`s of an iteration. -/
theorem run_body (prog : LeanIsaProgram) (fin : K) (sh : Shape prog) {j : ℕ} (hj : j < J) :
    run prog (img fin) 40 ⟨addressOfIndex 1, addressOfIndex (4 * j)⟩ = some ⟨addressOfIndex 41,
        addressOfIndex (4 * j)⟩ :=
  run_sets prog fin sh hj 40 1 (by norm_num)

/-- Slot `41` is not the sentinel. -/
theorem pc41_ne (prog : LeanIsaProgram) (sh : Shape prog) (j : ℕ) :
    (⟨addressOfIndex 41, addressOfIndex (4 * j)⟩ : Registers K).pc ≠ prog.pcFinal :=
  fun h ↦ sh.pcFinal_ne (le_refl 41) h.symm

/-- One iteration that loops. -/
theorem run_iter (prog : LeanIsaProgram) (fin : K) (sh : Shape prog) {j : ℕ} (hj : j < J)
    (hne : j ≠ J - 1) :
    run prog (img fin) 41 ⟨addressOfIndex 1, addressOfIndex (4 * j)⟩ = some ⟨addressOfIndex 1,
        addressOfIndex (4 * (j + 1))⟩ := by
  have h := run_trans (run_body prog fin sh hj)
    (run_one (pc41_ne prog sh j) (jump_loop prog fin hj hne sh.jump))
  exact h

/-- The last iteration, which jumps to the sentinel. -/
theorem run_last (prog : LeanIsaProgram) (fin : K) (sh : Shape prog) :
    run prog (img fin) 41 ⟨addressOfIndex 1, addressOfIndex (4 * (J - 1))⟩ = some ⟨fin, 1⟩ := by
  have hJ : J - 1 < J := by unfold J; omega
  have h := run_trans (run_body prog fin sh hJ)
    (run_one (pc41_ne prog sh (J - 1)) (jump_last prog fin sh.jump))
  exact h

/-- `m` looping iterations from slot `1` in frame `0` end at slot `1` in frame `4 m`. -/
theorem run_iters (prog : LeanIsaProgram) (fin : K) (sh : Shape prog) :
    ∀ m, m ≤ J - 1 →
      run prog (img fin) (41 * m) ⟨addressOfIndex 1, addressOfIndex (4 * 0)⟩ = some ⟨addressOfIndex
          1, addressOfIndex (4 * m)⟩ := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hJ : m < J := by omega
    have := run_trans (ih (by omega)) (run_iter prog fin sh hJ (by omega))
    rw [show 41 * m + 41 = 41 * (m + 1) by ring] at this
    exact this

/-- The whole run: slot `0`, then `J - 1` looping iterations, then the last one. -/
theorem run_full (prog : LeanIsaProgram) (sh : Shape prog) :
    run prog (img prog.pcFinal) (41 * J + 1) Registers.initial = some (Registers.final prog) := by
  have hJ : 0 < J := by unfold J; omega
  have e : (Registers.initial : Registers K) = ⟨addressOfIndex 0, addressOfIndex (4 * 0)⟩ := by
    unfold Registers.initial
    rw [Nat.mul_zero]
    simp [addressOfIndex]
  have hpc : (⟨addressOfIndex 0, addressOfIndex (4 * 0)⟩ : Registers K).pc ≠ prog.pcFinal :=
    fun h ↦ sh.pcFinal_ne (by norm_num : 0 ≤ 41) h.symm
  have h0 := run_one hpc (set_step prog prog.pcFinal (sh.sets 0 (by norm_num)) hJ)
  have h1 := run_trans h0 (run_iters prog prog.pcFinal sh (J - 1) le_rfl)
  have h2 := run_trans h1 (run_last prog prog.pcFinal sh)
  rw [e, show 41 * J + 1 = 1 + 41 * (J - 1) + 41 by omega]
  exact h2

/-- Every state the run reaches, the last excepted, is at one of slots `0 … 41`. -/
theorem pc_in_slots (prog : LeanIsaProgram) (sh : Shape prog) (m : ℕ) (hm : m ≤ 41 * J)
    (r : Registers K) (h : run prog (img prog.pcFinal) m Registers.initial = some r) :
    ∃ s ≤ 41, r.pc = addressOfIndex s := by
  have hJ : 0 < J := by unfold J; omega
  have e : (Registers.initial : Registers K) = ⟨addressOfIndex 0, addressOfIndex (4 * 0)⟩ := by
    unfold Registers.initial
    rw [Nat.mul_zero]
    simp [addressOfIndex]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have : r = Registers.initial := (Option.some.inj h).symm
    exact ⟨0, by norm_num, by rw [this, e]⟩
  · obtain ⟨k, t, ht, rfl⟩ : ∃ k t, t < 41 ∧ m = 1 + 41 * k + t :=
      ⟨(m - 1) / 41, (m - 1) % 41, by omega, by omega⟩
    have hk : k ≤ J - 1 := by omega
    have hpc : (⟨addressOfIndex 0, addressOfIndex (4 * 0)⟩ : Registers K).pc ≠ prog.pcFinal :=
      fun h ↦ sh.pcFinal_ne (by norm_num : 0 ≤ 41) h.symm
    have h0 := run_one hpc (set_step prog prog.pcFinal (sh.sets 0 (by norm_num)) hJ)
    have h1 := run_trans h0 (run_iters prog prog.pcFinal sh k hk)
    have h2 := run_sets prog prog.pcFinal sh (show k < J by omega) t 1 (by omega)
    have h3 := run_trans h1 h2
    rw [e, h3] at h
    exact ⟨1 + t, by omega, by rw [← Option.some.inj h]⟩

/-- The long run takes no `KECCAK` step. -/
theorem no_keccak (prog : LeanIsaProgram) (sh : Shape prog) :
    keccakStepsInRun prog (img prog.pcFinal) (41 * J + 1) Registers.initial = [] := by
  rw [keccakStepsInRun_eq_filter (run_full prog sh), List.filter_eq_nil_iff]
  intro r hr
  obtain ⟨m, hm, hrun⟩ := List.mem_filterMap.mp hr
  obtain ⟨s, hs, hpc⟩ := pc_in_slots prog sh m (by have := List.mem_range.mp hm; omega) r hrun
  rw [hpc]
  rcases Nat.lt_or_ge s 41 with hlt | hge
  · simp [sh.sets s (by omega), LeanIsaInstruction.opcode]
  · obtain rfl : s = 41 := by omega
    simp [sh.jump, LeanIsaInstruction.opcode]

/-- **The long valid execution.**  For every program of the shape, a valid execution with more
than `8 * 2^30` steps, whose `KECCAK` table is empty, as the run has no `KECCAK` step. -/
theorem long_run_valid (prog : LeanIsaProgram) (sh : Shape prog) :
    ∃ (input : PublicInput) (t : Execution prog), ValidExecution prog input t ∧
      t.KeccakRowsExact ∧ 8 * 2 ^ 30 < t.stepCount := by
  have hJ : 0 < J := by unfold J; omega
  refine ⟨⟨![g, 0, g, 0]⟩, ⟨30, img prog.pcFinal, 41 * J + 1, []⟩,
    ⟨?_, run_full prog sh, ⟨[], by simp [no_keccak prog sh]⟩, by simp, trivial⟩, ?_, ?_⟩
  · refine ⟨by show minLogMem ≤ 30; decide, by show 30 ≤ maxLogMem; decide, ?_, ?_⟩
    · show (img prog.pcFinal).read (addressOfIndex 0) = some (E.ofLimbs g 0)
      have hc : img prog.pcFinal ⟨0, by norm_num⟩ = ofK g := img_cell0 prog.pcFinal 0 hJ
      rw [read_img prog.pcFinal 0 (by norm_num), hc, ofK_eq_ofLimbs]
    · show (img prog.pcFinal).read (addressOfIndex 1) = some (E.ofLimbs g 0)
      have hc : img prog.pcFinal ⟨1, by norm_num⟩ = ofK g := img_cell1 prog.pcFinal 0 hJ
      rw [read_img prog.pcFinal 1 (by norm_num), hc, ofK_eq_ofLimbs]
  · show (keccakStepsInRun prog (img prog.pcFinal) (41 * J + 1) Registers.initial).Perm []
    rw [no_keccak prog sh]
  · show 8 * 2 ^ 30 < 41 * J + 1
    unfold J
    norm_num

/-! ### Distinct states -/

/-- The register states of a run that halts in the final state are pairwise distinct. -/
theorem run_inj {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {n : ℕ} {r₀ rf : Registers K}
    (h : run prog L n r₀ = some rf) (hf : rf = Registers.final prog) {a b : ℕ} {r : Registers K}
    (ha : run prog L a r₀ = some r) (hb : run prog L b r₀ = some r) : a = b := by
  -- no run continues past the final state
  have hle : ∀ m s, run prog L m r₀ = some s → m ≤ n := by
    intro m s hm
    by_contra hlt
    obtain ⟨k, hk⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
    rw [hk, run_add, h] at hm
    change run prog L (k + 1) rf = some s at hm
    rw [run_succ_of_eq hf] at hm
    exact absurd hm (by simp)
  -- the case `a < b` is contradictory; symmetry gives the rest
  have key : ∀ a b : ℕ, run prog L a r₀ = some r → run prog L b r₀ = some r → a < b → False := by
    intro a b ha hb hab
    have hbn := hle b r hb
    -- from `r`: `n - a` steps reach `rf`, and `b - a` steps return to `r`
    have h1 : run prog L (n - a) r = some rf := by
      have := h
      rw [show n = a + (n - a) by omega, run_add, ha] at this
      exact this
    have h2 : run prog L (b - a) r = some r := by
      have := hb
      rw [show b = a + (b - a) by omega, run_add, ha] at this
      exact this
    have h3 : run prog L (n - a - (b - a)) r = some rf := by
      have := h1
      rw [show n - a = (b - a) + (n - a - (b - a)) by omega, run_add, h2] at this
      exact this
    obtain ⟨r₁, hr₁, hne⟩ := run_intermediate h1 (m := n - a - (b - a)) (by omega)
    rw [h3] at hr₁
    obtain rfl := Option.some.inj hr₁
    exact hne hf
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact (key a b ha hb hab).elim
  · rfl
  · exact (key b a hb ha hab).elim

/-- The `k`-th register state of a valid trace is the run's state after `k` steps. -/
theorem regs_getElem' {prog : LeanIsaProgram} {t : Execution prog}
    (h : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) (k : ℕ)
    (hk : k < t.regs.length) : run prog t.memory k Registers.initial = some t.regs[k] := by
  have hk' : k ≤ t.stepCount := by
    have := Execution.regs_length h
    omega
  rw [List.getElem_of_eq (regs_eq_map h) hk, List.getElem_map, List.getElem_range]
  exact run_stateAt h hk'

/-- Two register pairs with the same components are equal. -/
theorem regs_ext' {a b : Registers K} (h1 : a.pc = b.pc) (h2 : a.fp = b.fp) : a = b := by
  cases a; cases b; simp_all

/-! ### The counting bound -/

/-- A witness that satisfies `Caps` and represents a valid trace has at least as many rows as the
trace has steps, over its eight tables: `t.steps ≤ 8 * 2^30`. -/
theorem steps_le_rows {prog : LeanIsaProgram} {input : PublicInput}
    {κ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog κ)} {t : Execution prog}
    (hv : ValidExecution prog input t) (hc : Caps w) (hr : AssignmentRepresents w t) :
    t.stepCount ≤ 8 * 2 ^ 30 := by
  obtain ⟨-, hrun, -⟩ := hv
  have hlen : t.regs.length = t.stepCount + 1 := Execution.regs_length hrun
  have hrow : ∀ k : Fin t.stepCount, ∃ (j : Fin 8) (row : Array K), row ∈ (tableAt w j).table ∧
      rowMessagesOn (tableAt w j) row StatePull.toRaw =
        [#[(t.regs[k.val]'(by omega)).pc, (t.regs[k.val]'(by omega)).fp]] := by
    intro k
    have hk : k.val + 1 < t.regs.length := by have := k.isLt; omega
    obtain ⟨tb, htb, row, hrow, hpull, -⟩ := hr.regs_embed k hk
    obtain ⟨j, rfl⟩ := mem_tables_iff.mp htb
    exact ⟨j, row, hrow, hpull⟩
  choose j row hmem hmsg using hrow
  have hinj : Function.Injective fun k : Fin t.stepCount ↦ (⟨j k, row k⟩ : Σ _ : Fin 8, Array
      K) := by
    intro k k' h
    have hh := Sigma.mk.inj h
    have hj : j k = j k' := hh.1
    have hr' : row k = row k' := eq_of_heq hh.2
    have h1 := hmsg k
    have h2 := hmsg k'
    rw [← hj, ← hr', h1] at h2
    simp only [List.cons.injEq, and_true, Array.mk.injEq] at h2
    obtain ⟨hpc, hfp⟩ := h2
    have hreg : t.regs[k.val]'(by have := k.isLt; omega) =
        t.regs[k'.val]'(by have := k'.isLt; omega) := regs_ext' hpc hfp
    have ha := regs_getElem' hrun k.val (by have := k.isLt; omega)
    have hb := regs_getElem' hrun k'.val (by have := k'.isLt; omega)
    rw [← hreg] at hb
    exact Fin.ext (run_inj hrun rfl ha hb)
  let T : Finset (Σ _ : Fin 8, Array K) :=
    (Finset.univ : Finset (Fin 8)).sigma fun j ↦ (tableAt w j).table.toFinset
  have hlen' : ∀ j : Fin 8, (tableAt w j).table.length ≤ 2 ^ 30 :=
    fun j ↦ hc.heights (tableAt w j) (mem_tables_iff.mpr ⟨j, rfl⟩)
  calc t.stepCount = (Finset.univ : Finset (Fin t.stepCount)).card := by simp
    _ ≤ T.card := Finset.card_le_card_of_injOn (fun k ↦ (⟨j k, row k⟩ : Σ _ : Fin 8, Array K))
        (fun k _ ↦ by
          simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ,
            Finset.mem_coe, List.mem_toFinset, true_and]
          exact hmem k)
        hinj.injOn
    _ = ∑ j : Fin 8, ((tableAt w j).table.toFinset).card := Finset.card_sigma _ _
    _ ≤ ∑ _j : Fin 8, 2 ^ 30 := Finset.sum_le_sum fun j _ ↦
        (List.toFinset_card_le _).trans (hlen' j)
    _ = 8 * 2 ^ 30 := by simp


/-! ### The refutation -/

/-- **Completeness fails on long runs without the row cap.**  For every program of the shape, there is a
valid execution that no witness of `SatisfiedBy` represents. -/
theorem completeness_fails_on_long_run (prog : LeanIsaProgram) (sh : Shape prog) :
    ∃ (input : PublicInput) (t : Execution prog), ValidExecution prog input t ∧
      ¬ ∃ (κ : ℕ) (w : EnsembleWitness (leanIsaEnsemble prog κ)),
          SatisfiedBy prog input w ∧ AssignmentRepresents w t := by
  obtain ⟨input, t, hv, hex, hbig⟩ := long_run_valid prog sh
  refine ⟨input, t, hv, ?_⟩
  rintro ⟨κ, w, hsat, hrep⟩
  have hle := steps_le_rows hv hsat.caps hrep
  norm_num at hle hbig
  omega


/-- A program of `2^11` slots with the shape: `SET_CONSTANT [g^0] g` in slots `0 … 40`, the `JUMP`
in slot `41`, and `SET_CONSTANT` elsewhere, the sentinel included. -/
def shapeProg : LeanIsaProgram :=
  ⟨11, by decide, fun i ↦
    if (i : ℕ) = 41 then .jump (addressOfIndex 1) (addressOfIndex 2) (addressOfIndex 3) else .setConstant (addressOfIndex 0) (ofK g)⟩

/-- It has the shape. -/
theorem shapeProg_shape : Shape shapeProg where
  sets := fun s hs ↦ by
    have h := shapeProg.fetch_gpow ⟨s, by show s < 2 ^ 11; omega⟩
    rw [h]
    simp only [shapeProg]
    simp [show s ≠ 41 by omega]
  jump := by
    have h := shapeProg.fetch_gpow ⟨41, by show 41 < 2 ^ 11; norm_num⟩
    rw [h]
    simp [shapeProg]
  big := by decide

/-- **The row cap is load-bearing.** A program with a valid execution that no witness of
`SatisfiedBy` represents; its run has more than `2^30` rows of some opcode, so
`constraintCompleteness_rows` needs `hrows`. -/
theorem completeness_needs_rows :
    ∃ (input : PublicInput) (t : Execution shapeProg), ValidExecution shapeProg input t ∧
      ¬ (∀ op, t.runRows op ≤ 2 ^ maxLogRows) ∧
      ¬ ∃ (κ : ℕ) (w : EnsembleWitness (leanIsaEnsemble shapeProg κ)),
          SatisfiedBy shapeProg input w ∧ AssignmentRepresents w t := by
  obtain ⟨input, t, hv, hex, hbig⟩ := long_run_valid shapeProg shapeProg_shape
  have hno : ¬ ∃ (κ : ℕ) (w : EnsembleWitness (leanIsaEnsemble shapeProg κ)),
      SatisfiedBy shapeProg input w ∧ AssignmentRepresents w t := by
    rintro ⟨κ, w, hsat, hrep⟩
    have hle := steps_le_rows hv hsat.caps hrep
    norm_num at hle hbig
    omega
  refine ⟨input, t, hv, fun hrows ↦ hno ?_, hno⟩
  obtain ⟨w, hw, hrep, -⟩ := constraintCompleteness_rows hv hex hrows
  exact ⟨_, w, hw, hrep⟩

end LeanVMTests.Arithmetization.Completeness.LongRun

/-!
## Constraint completeness

`constraintCompleteness` is inhabited. The trace of `Fixture` is a valid execution, one `JUMP` to
the sentinel on an image where no `XOR` executes at all. The theorem gives it a witness that
satisfies the statement and represents the trace itself, and whose tables hold the run's rows: one
`JUMP` row, and an empty `XOR` table, which the image could not give a row anyway
(`badImage_no_xor`). A table of any number of rows, zero included, is within the caps: the protocol
pads it with public padding rows that are not on the bus.
-/

namespace LeanVMTests.Arithmetization.Completeness.Theorem

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVMTests.Arithmetization.Completeness.Fixture

/-- **Completeness at an instance.** The witness exists and represents the trace. -/
theorem bad_trace_complete :
    ∃ w : Air.Flat.EnsembleWitness (leanIsaEnsemble jumpProg badTrace.logMemorySize),
      SatisfiedBy jumpProg badInput w ∧ AssignmentRepresents w badTrace :=
  constraintCompleteness badTrace_valid badTrace_exact (by decide)

/-- The run has one row, a `JUMP`, and none of any other opcode. -/
theorem badTrace_runRows (op : Opcode) :
    badTrace.runRows op = if op = .jump then 1 else 0 := by
  have h1 : stateAt badTrace 1 = Registers.final jumpProg := by
    have := run_stateAt badTrace_valid.2.1 (k := badTrace.stepCount) le_rfl
    rw [badTrace_valid.2.1] at this
    exact (Option.some.inj this).symm
  have hregs : badTrace.regs = [Registers.initial, Registers.final jumpProg] := by
    rw [regs_eq_map badTrace_valid.2.1]
    show [stateAt badTrace 0, stateAt badTrace 1] = _
    rw [h1]
    rfl
  unfold Execution.runRows
  rw [hregs]
  cases op <;> simp [jumpProg_fetch_one, Registers.initial, LeanIsaInstruction.opcode]

/-- The witness's `XOR` table is empty and its `JUMP` table has the one row of the run. -/
theorem bad_trace_witness_rows :
    ∃ w : Air.Flat.EnsembleWitness (leanIsaEnsemble jumpProg badTrace.logMemorySize),
      SatisfiedBy jumpProg badInput w ∧ AssignmentRepresents w badTrace ∧
      (tableAt w 0).table.length = 0 ∧ (tableAt w 4).table.length = 1 := by
  obtain ⟨w, hs, hr, hlen⟩ := constraintCompleteness_rows badTrace_valid badTrace_exact
    fun op ↦ (badTrace_runRows op).trans_le (by split_ifs <;> decide)
  refine ⟨w, hs, hr, ?_, ?_⟩
  · have h := (hlen 0).trans (badTrace_runRows _)
    simp only [tableOpcode, tableOpcodes] at h
    exact h
  · have h := (hlen 4).trans (badTrace_runRows _)
    simp only [tableOpcode, tableOpcodes] at h
    exact h

end LeanVMTests.Arithmetization.Completeness.Theorem

/-!
## The prover data of the witness

`skelWitness` is never evaluated: its memory block has `2^κ` rows. Clean derives the witness's
prover data from its tables (`withDerivedData`), so the `"mem"` table is the memory block's limbs,
which are the image's words (`memRows_skelWitness`). Every test here is a statement about data
whose `"mem"` table is an image's, generic in the data, through the lemmas that rewrite and never
unfold (`imageOf_of_memRows`). The memory log-size at most `maxLogMem` is load-bearing: the data's
`imageOf` clamps it, so a memory of `2^33` cells is named as one of `2^30`.
-/

namespace LeanVMTests.Arithmetization.Completeness.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVMTests.Arithmetization.Completeness.Fixture

/-- The sentinel counter of a `2^11`-slot program, as a literal term, as in `Fixture`. -/
local notation "d₀" => (addressOfIndex 2047 : K)

/-! ### The prover data of an image -/

/-- Data whose `"mem"` table is an image's names that image, at its memory log-size `16`. -/
example (data : ProverData K) (h : memRows data = imageRows (badImage d₀)) :
    imageOf data = ⟨16, badImage d₀⟩ :=
  imageOf_of_memRows h (by decide)

/-- Such data has the `2^κ` rows of its image: it is well shaped. -/
example (data : ProverData K) (h : memRows data = imageRows (badImage d₀)) :
    WellShapedData data :=
  wellShaped_of_memRows h (by decide)

/-- The witness of the skeletons names its image: Clean derives its `"mem"` table from the
memory block. -/
example (S : List Skel) (hrows : ∀ op, Skel.count op S ≤ 2 ^ maxLogRows) :
    imageOf (skelWitness jumpProg badInput (badImage d₀) S (by decide) hrows).data =
      ⟨16, badImage d₀⟩ :=
  imageOf_skelWitness _ _ _ _ _ _

/-- A memory of `2^33` cells is named by data whose log-size is clamped to `maxLogMem`: the bound
`κ ≤ maxLogMem` of `imageOf_of_memRows` cannot be dropped. -/
example (data : ProverData K) (h : memRows data = imageRows (fun _ : Fin (2 ^ 33) ↦ (0 : E))) :
    (imageOf data).1 = maxLogMem := by
  show min (Nat.log 2 (memRows data).size) maxLogMem = _
  rw [h, imageRows, Array.size_ofFn, Nat.log_pow (by norm_num)]
  decide

example (data : ProverData K) (h : memRows data = imageRows (fun _ : Fin (2 ^ 33) ↦ (0 : E))) :
    (imageOf data).1 ≠ 33 := by
  show min (Nat.log 2 (memRows data).size) maxLogMem ≠ 33
  rw [h, imageRows, Array.size_ofFn, Nat.log_pow (by norm_num)]
  decide

end LeanVMTests.Arithmetization.Completeness.Witness
