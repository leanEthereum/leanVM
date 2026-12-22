module

public import ProverAsm.Model.Ntt.Drivers.Transform

/-!
# The encodes

The three encodes of `crates/prover/pcs/src/ntt/encode.rs`, each a `transform` with its source and
what it keeps of the codeword (`Codeword`):

- `encode_interleaved_in_place` (`encodeInPlace`): the message in the buffer's first block;
- `encode_interleaved_with` (`encodeInterleavedWith`): a row-major message held apart, its rows to
  the sink; deferred, the codeword kept before its deep layers, or only the message when every layer
  is deep;
- `encode_lane_major` (`encodeLaneMajor`): a lane-major message, its rows to the sink; with
  `Keep::Nothing` and a plan that rebuilds rows from the message, once per half of the cosets in one
  half-size buffer.

A buffer the encode allocates uninitialized (`filled_vec`) starts as an arbitrary `init`.

`encodeInPlace_col`, `encodeInterleavedWith_eq`, `encodeLaneMajor_eq`: each lane of the codeword is
the specification's `ntt` of the lane's message; `stackCodes_lane` and `levelCodes_lane` give the
lanes of the stack's and of a level's words.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- What an encode kept of its codeword (`Codeword`). -/
inductive Codeword where
  /-- All of it. -/
  | whole (words : Buf) (p : Plan)
  /-- Its state before the deep layers, rows read cyclically from a buffer of `2^logRows` rows. -/
  | beforeDeep (words : Buf) (logRows : Nat) (p : Plan)
  /-- Nothing: rows are rebuilt from the lane-major message of `nLanes` lanes. -/
  | nothing (p : Plan) (nLanes : Nat)

/-- `Keep`. -/
inductive Keep where
  | whole
  | beforeDeep
  | nothing
  deriving DecidableEq

/-- `encode_interleaved_in_place(data, num_ntts, r)` on a buffer of `2^logD` rows. -/
def encodeInPlace (pool : Pool) (logD numNtts r : Nat) (data scratch : Buf) : Buf :=
  (transform pool logD numNtts 0 (2 ^ logD) r .inPlace false false (data, scratch, [])).2.2.1

/-- `encode_interleaved_with(msg, num_ntts, r, defer_deep, on_rows)`, a message of `2^κ` rows: the
codeword kept and the blocks handed to the sink. -/
def encodeInterleavedWith (pool : Pool) (msg : Buf) (κ numNtts r : Nat) (deferDeep : Bool)
    (init scratch : Buf) : Codeword × Sunk :=
  let p := Plan.new pool.threads (κ + r) numNtts r
  let lt := p.logTask pool.threads
  if deferDeep && p.deepStart == p.start && p.fusesRows then
    let ds := deepWithMessage (AdditiveNtt.standard (κ + r)) p lt msg κ false true
      (pool.chunks (2 ^ (κ + r - lt))) (init, scratch, [])
    (.beforeDeep msg κ p, ds.2.2)
  else
    let res := transform pool (κ + r) numNtts 0 (2 ^ (κ + r)) r (.rows msg) true deferDeep (init, scratch, [])
    (if res.2.1 then .beforeDeep res.2.2.1 (κ + r) res.1 else .whole res.2.2.1 res.1, res.2.2.2.2)

/-- One half (or the whole) of `encode_lane_major`: the transform of the cosets from `first`, `held`
of them, in a buffer whose row `0` is the domain's row `first·2^κ`. -/
def laneMajorPass (pool : Pool) (msg : Array K) (nLanes numNtts κ r : Nat) (deferDeep : Bool)
    (held first : Nat) (st : Buf × Buf × Sunk) : Plan × Bool × (Buf × Buf × Sunk) :=
  let res := transform pool (κ + r) numNtts (first * 2 ^ κ) (held * 2 ^ κ) r (.lanes msg nLanes) true deferDeep
    (fun q l ↦ st.1 (q - first * 2 ^ κ) l, st.2.1, st.2.2)
  (res.1, res.2.1, fun q l ↦ res.2.2.1 (q + first * 2 ^ κ) l, res.2.2.2.1, res.2.2.2.2)

/-- `encode_lane_major(msg, n_lanes, num_ntts, r, keep, on_rows)`, a message of `nLanes` lane blocks of
`2^κ` rows: the codeword kept and the blocks handed to the sink. -/
def encodeLaneMajor (pool : Pool) (msg : Array K) (nLanes numNtts κ r : Nat) (keep : Keep)
    (init scratch : Buf) : Codeword × Sunk :=
  let p := Plan.new pool.threads (κ + r) numNtts r
  let byHalves := decide (keep = .nothing) && p.rebuildsFromLanes
  let deferDeep := !decide (keep = .whole)
  let held := 2 ^ r >>> (if byHalves then 1 else 0)
  let firsts := ((List.range (2 ^ r / held)).map (· * held)).reverse
  let run := firsts.foldl (fun (acc : Option (Plan × Bool) × (Buf × Buf × Sunk)) first ↦
    let res := laneMajorPass pool msg nLanes numNtts κ r deferDeep held first acc.2
    (some (res.1, res.2.1), res.2.2)) (none, (init, scratch, []))
  let (plan, dfr) := run.1.getD (p, false)
  (if dfr then (if byHalves then .nothing plan nLanes else .beforeDeep run.2.1 (κ + r) plan)
    else .whole run.2.1 plan, run.2.2.2)

/-! ## A lane of the codeword is the specification's `ntt` -/

/-- **A lane of the layers from `R`, on a buffer whose lane `l` is `2^R` replicas of `m`, is
`ntt` of `m`.** -/
theorem codeword_col (κ R : Nat) (hN : κ + R ≤ 63) (X : Buf) (l : Nat) (m : Array K)
    (hX : ∀ p, X p l = m.getD (p % 2 ^ κ) 0) :
    col (κ + R) (layers (AdditiveNtt.standard (κ + R)).twiddle (κ + R) R (κ + R - R) X) l =
      ntt (nttTwiddles (κ + R) κ) κ R m := by
  rw [← transformFrom_col κ R hN (fun _ ↦ m) l]
  apply Array.ext
  · simp [col]
  · intro i h1 _
    simp only [col, Array.getElem_ofFn, transformFrom]
    exact layers_congr _ _ _ _ _ _ _ _ (by omega) fun q _ ↦ hX q

theorem pow_dvd_pow_add (a b k : Nat) (h : k ≤ a + b) : 2 ^ k ∣ 2 ^ (a + b) := Nat.pow_dvd_pow 2 h

/-- The pool's plan of an encode: its layers and its task sizes lie in the domain. -/
theorem Plan.logTask_le_new (pool : Pool) (logD numNtts start : Nat) (hs : start ≤ logD) :
    (Plan.new pool.threads logD numNtts start).logTask pool.threads ≤ logD :=
  Plan.logTask_le _ _ (Plan.deepStart_le _ _ _ _ hs)

/-! ## `encode_interleaved_in_place` -/

/-- **`encode_interleaved_in_place` leaves lane `l` of the buffer holding `ntt` of the lane's
message**, the buffer's first `2^κ` rows. -/
theorem encodeInPlace_col (pool : Pool) (κ R numNtts : Nat) (hN : κ + R ≤ 63) (hn : 0 < numNtts)
    (data scratch : Buf) (l : Nat) (hl : l < numNtts) :
    col (κ + R) (encodeInPlace pool (κ + R) numNtts R data scratch) l =
      ntt (nttTwiddles (κ + R) κ) κ R (Array.ofFn (n := 2 ^ κ) fun v ↦ data v.val l) := by
  have hlt := Plan.logTask_le_new pool (κ + R) numNtts R (by omega)
  obtain ⟨-, -, hbuf, -⟩ := transform_eq pool (κ + R) numNtts 0 (2 ^ (κ + R)) R .inPlace false false
    (data, scratch, []) hn (by omega) (Nat.dvd_zero _) (Nat.pow_dvd_pow 2 (by omega)) (Or.inl ⟨rfl, rfl⟩)
    ⟨Nat.dvd_zero _, Nat.pow_dvd_pow 2 hlt⟩
  have hd : (transform pool (κ + R) numNtts 0 (2 ^ (κ + R)) R .inPlace false false (data, scratch, [])).2.1 = false :=
    rfl
  rw [← codeword_col κ R hN (Source.inPlace.buf (2 ^ (κ + R - R)) 0 numNtts data) l _ fun p ↦ by
    simp only [Source.buf, Nat.zero_add, show κ + R - R = κ by omega]
    simp [Array.getD_eq_getD_getElem?, Nat.mod_lt _ (pow_pos' κ)]]
  apply Array.ext
  · simp [col]
  · intro i h1 _
    simp only [col, Array.getElem_ofFn, encodeInPlace]
    have hi : i < 2 ^ (κ + R) := by simpa [col] using h1
    rw [hbuf i l ⟨Nat.zero_le _, by omega⟩ hl, hd]
    rfl

/-! ## `encode_interleaved_with` -/

/-- The codeword of a row-major message of `2^κ` rows, from layer `R`. -/
def rowsCodeword (κ R : Nat) (msg : Buf) : Buf :=
  layers (AdditiveNtt.standard (κ + R)).twiddle (κ + R) R (κ + R - R) fun q l ↦ msg (q % 2 ^ κ) l

/-- Its state before the layers from `deep_start`. -/
def rowsBeforeDeep (κ R ds : Nat) (msg : Buf) : Buf :=
  layers (AdditiveNtt.standard (κ + R)).twiddle (κ + R) R (ds - R) fun q l ↦ msg (q % 2 ^ κ) l

/-- The blocks a sink received: of `2^k` rows each, every block of the domain's `2^logD` rows once,
in some order, each holding the codeword `C`'s rows. -/
def SunkCodeword (logD numNtts k : Nat) (C : Buf) (sunk : Sunk) : Prop :=
  (sunk.map (·.1)).Perm ((List.range (2 ^ logD / 2 ^ k)).map (· * 2 ^ k)) ∧
    ∀ e ∈ sunk, ∀ i < 2 ^ k, ∀ l, l < numNtts → e.2 i l = C (e.1 + i) l

/-- **`encode_interleaved_with` keeps the codeword, or its state before the deep layers, and hands
the sink the codeword's rows**, for every pool. -/
theorem encodeInterleavedWith_eq (pool : Pool) (msg : Buf) (κ numNtts R : Nat) (deferDeep : Bool)
    (init scratch : Buf) (hn : 0 < numNtts) :
    let p := Plan.new pool.threads (κ + R) numNtts R
    let r := encodeInterleavedWith pool msg κ numNtts R deferDeep init scratch
    (∀ w p', r.1 = .whole w p' → p' = p ∧ ∀ q l, q < 2 ^ (κ + R) → l < numNtts →
      w q l = rowsCodeword κ R msg q l) ∧
    (∀ w lr p', r.1 = .beforeDeep w lr p' → p' = p ∧ lr ≤ κ + R ∧ ∀ q l, q < 2 ^ (κ + R) → l < numNtts →
      w (q % 2 ^ lr) l = rowsBeforeDeep κ R p.deepStart msg q l) ∧
    (∀ p' n, r.1 ≠ .nothing p' n) ∧
    ∃ k, SunkCodeword (κ + R) numNtts k (rowsCodeword κ R msg) r.2 := by
  intro p r
  have hlt := Plan.logTask_le_new pool (κ + R) numNtts R (by omega)
  have hdiv : 2 ^ (κ + R) / 2 ^ p.logTask pool.threads = 2 ^ (κ + R - p.logTask pool.threads) :=
    Nat.pow_div hlt (by omega)
  by_cases hd : (deferDeep && p.deepStart == p.start && p.fusesRows) = true
  · have hr : r = (.beforeDeep msg κ p, (deepWithMessage (AdditiveNtt.standard (κ + R)) p
        (p.logTask pool.threads) msg κ false true (pool.chunks (2 ^ (κ + R - p.logTask pool.threads)))
        (init, scratch, [])).2.2) := by
      simp only [r, encodeInterleavedWith, p] at hd ⊢; rw [ite_eq_left hd]
    have hds : p.deepStart = R := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1.2
    obtain ⟨-, outs, ho, hmap, hv⟩ := deepWithMessage_eq p (p.logTask pool.threads) msg κ false true
      (Plan.logSub_le_logTask _ _) hlt (Plan.deepStart_le _ _ _ _ (by omega)) _ (pool.ok _) (init, scratch, [])
    have hC : layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart)
        (fun q l ↦ msg (q % 2 ^ κ) l) = rowsCodeword κ R msg := by
      rw [hds]; rfl
    rw [hC] at hv
    have hpl : p.logD = κ + R := rfl
    rw [hpl, List.nil_append] at ho
    rw [hpl] at hmap
    rw [hr]
    refine ⟨fun _ _ h ↦ by simp at h, fun w lr p' h ↦ ?_, fun _ _ h ↦ by simp at h, ?_⟩
    · simp only [Codeword.beforeDeep.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, by omega, fun q l _ _ ↦ ?_⟩
      simp only [rowsBeforeDeep, hds, Nat.sub_self, layers]
    · refine ⟨p.logTask pool.threads, ?_, ?_⟩
      · show (List.map _ (deepWithMessage _ _ _ _ _ _ _ _ _).2.2).Perm _
        rw [ho, hmap, hdiv]; simp
      · show ∀ e ∈ (deepWithMessage _ _ _ _ _ _ _ _ _).2.2, _
        rw [ho]
        exact fun e he i hi l _ ↦ hv e he i hi l
  · have hd' : (deferDeep && p.deepStart == p.start && p.fusesRows) = false := by simpa using hd
    set T := transform pool (κ + R) numNtts 0 (2 ^ (κ + R)) R (.rows msg) true deferDeep (init, scratch, [])
      with hT
    have hr : r = (if T.2.1 then .beforeDeep T.2.2.1 (κ + R) T.1 else .whole T.2.2.1 T.1, T.2.2.2.2) := by
      simp only [r, encodeInterleavedWith, p] at hd' ⊢; simp only [hd', Bool.false_eq_true, ↓reduceIte, T]
    obtain ⟨hp, -, hbuf, outs, ho, hmap, hv⟩ := transform_eq pool (κ + R) numNtts 0 (2 ^ (κ + R)) R (.rows msg)
      true deferDeep (init, scratch, []) hn (by omega) (Nat.dvd_zero _) (Nat.pow_dvd_pow 2 (by omega))
      (Or.inl ⟨rfl, rfl⟩) ⟨Nat.dvd_zero _, Nat.pow_dvd_pow 2 hlt⟩
    have hX : Source.buf (.rows msg) (2 ^ (κ + R - R)) 0 numNtts init = fun q l ↦ msg (q % 2 ^ κ) l := by
      rw [show κ + R - R = κ by omega]; rfl
    rw [hX] at hbuf hv
    rw [List.nil_append] at ho
    rw [hr]
    refine ⟨fun w p' h ↦ ?_, fun w lr p' h ↦ ?_, fun p' n h ↦ ?_,
      if p.fusesRows then p.logTask pool.threads else p.logHandoverRows pool.threads, ?_, ?_⟩
    · cases hT1 : T.2.1 <;> simp only [hT1, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Codeword.whole.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hp, fun q l hq hl ↦ ?_⟩
      rw [hbuf q l ⟨Nat.zero_le _, by omega⟩ hl, hT1]
      rfl
    · cases hT1 : T.2.1 <;> simp only [hT1, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Codeword.beforeDeep.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨hp, le_rfl, fun q l hq hl ↦ ?_⟩
      rw [Nat.mod_eq_of_lt hq, hbuf q l ⟨Nat.zero_le _, by omega⟩ hl, hT1]
      rfl
    · cases hT1 : T.2.1 <;> simp [hT1] at h
    · show (List.map _ T.2.2.2.2).Perm _
      rw [ho, hmap, ite_eq_left rfl]
      simp only [Nat.zero_add]
      exact .refl _
    · rw [ho]; exact hv

/-! ## `encode_lane_major` -/

/-- The codeword of a lane-major message of `n` lane blocks of `2^κ` rows, `numNtts` lanes a row. -/
def lanesCodeword (κ R : Nat) (msg : Array K) (n numNtts : Nat) : Buf :=
  layers (AdditiveNtt.standard (κ + R)).twiddle (κ + R) R (κ + R - R) fun q l ↦
    laneWord msg n (2 ^ κ) numNtts (q % 2 ^ κ) l

/-- Its state before the layers from `deep_start`. -/
def lanesBeforeDeep (κ R ds : Nat) (msg : Array K) (n numNtts : Nat) : Buf :=
  layers (AdditiveNtt.standard (κ + R)).twiddle (κ + R) R (ds - R) fun q l ↦
    laneWord msg n (2 ^ κ) numNtts (q % 2 ^ κ) l

/-- **A pass of `encode_lane_major` leaves its cosets holding the codeword**, or deferred its state
before the deep layers, and hands the sink their rows. -/
theorem laneMajorPass_eq (pool : Pool) (msg : Array K) (n numNtts κ R : Nat) (deferDeep : Bool)
    (held first : Nat) (st : Buf × Buf × Sunk) (hn : 0 < numNtts)
    (hwin : (first = 0 ∧ held = 2 ^ R) ∨ (Plan.new pool.threads (κ + R) numNtts R).readsLanes = true)
    (hlt : 2 ^ (Plan.new pool.threads (κ + R) numNtts R).logTask pool.threads ∣ first * 2 ^ κ ∧
      2 ^ (Plan.new pool.threads (κ + R) numNtts R).logTask pool.threads ∣ held * 2 ^ κ) :
    let p := Plan.new pool.threads (κ + R) numNtts R
    let k := if p.fusesRows then p.logTask pool.threads else p.logHandoverRows pool.threads
    let res := laneMajorPass pool msg n numNtts κ R deferDeep held first st
    res.1 = p ∧ (p.start < p.deepStart → res.2.1 = (deferDeep && p.fusesRows)) ∧
    (∀ q l, q < held * 2 ^ κ → l < numNtts → res.2.2.1 q l =
      if res.2.1 then lanesBeforeDeep κ R p.deepStart msg n numNtts (q + first * 2 ^ κ) l
      else lanesCodeword κ R msg n numNtts (q + first * 2 ^ κ) l) ∧
    ∃ outs : Sunk, res.2.2.2.2 = st.2.2 ++ outs ∧
      outs.map (·.1) = (List.range (held * 2 ^ κ / 2 ^ k)).map (first * 2 ^ κ + · * 2 ^ k) ∧
      ∀ e ∈ outs, ∀ i < 2 ^ k, ∀ l, l < numNtts → e.2 i l = lanesCodeword κ R msg n numNtts (e.1 + i) l := by
  intro p k res
  obtain ⟨hp, hd, hbuf, outs, ho, hmap, hv⟩ := transform_eq pool (κ + R) numNtts (first * 2 ^ κ) (held * 2 ^ κ) R
    (.lanes msg n) true deferDeep (fun q l ↦ st.1 (q - first * 2 ^ κ) l, st.2.1, st.2.2) hn (by omega)
    (by rw [show κ + R - R = κ by omega]; exact Dvd.intro_left _ rfl)
    (by rw [show κ + R - R = κ by omega]; exact Dvd.intro_left _ rfl)
    (by
      rcases hwin with ⟨h0, h1⟩ | h
      · exact Or.inl ⟨by rw [h0, Nat.zero_mul], by rw [h1, ← Nat.pow_add, Nat.add_comm]⟩
      · exact Or.inr ⟨msg, n, rfl, h⟩) hlt
  have hX : Source.buf (.lanes msg n) (2 ^ (κ + R - R)) (first * 2 ^ κ) numNtts
      (fun q l ↦ st.1 (q - first * 2 ^ κ) l) = fun q l ↦ laneWord msg n (2 ^ κ) numNtts (q % 2 ^ κ) l := by
    rw [show κ + R - R = κ by omega]; rfl
  rw [hX] at hbuf hv
  refine ⟨hp, fun h ↦ by rw [show res.2.1 = _ from hd h]; simp; rfl, fun q l hq hl ↦ ?_, outs, ho, ?_, hv⟩
  · exact hbuf (q + first * 2 ^ κ) l ⟨by omega, by omega⟩ hl
  · rw [hmap]; rfl

/-- A plan whose first gathered pass reads a lane-major message splits its deep pass. -/
theorem Plan.fusesRows_of_readsLanes (threads logD numNtts start : Nat)
    (h : (Plan.new threads logD numNtts start).readsLanes = true) :
    (Plan.new threads logD numNtts start).fusesRows = true := by
  have h3 := Plan.one_le_fit l3Words numNtts
  have h2 := Plan.one_le_fit l2Words numNtts
  simp only [Plan.readsLanes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [Plan.fusesRows, Bool.and_eq_true, decide_eq_true_eq]
  have e1 : (Plan.new threads logD numNtts start).start = start := rfl
  have e2 : (Plan.new threads logD numNtts start).logD = logD := rfl
  have e3 : (Plan.new threads logD numNtts start).deepStart = Ntt.deepStart threads logD numNtts start := rfl
  have e4 : (Plan.new threads logD numNtts start).maxG = fit l2Words numNtts := rfl
  rw [e1, e2, e3, e4] at h
  rw [e2, e3]
  obtain ⟨⟨hsd, -⟩, h3l⟩ := h
  have hs : start < logD := by
    have := Nat.min_le_left (Ntt.deepStart threads logD numNtts start - start) (fit l2Words numNtts)
    omega
  have hpar : parLog threads logD < logD := by unfold parLog; split <;> omega
  have hds : Ntt.deepStart threads logD numNtts start < logD := by
    unfold Ntt.deepStart; dsimp only; split <;> omega
  omega

/-- A plan that rebuilds rows from the lanes has tasks of at most half the codeword. -/
theorem Plan.logTask_le_of_rebuilds (threads κ R numNtts : Nat)
    (h : (Plan.new threads (κ + R) numNtts R).rebuildsFromLanes = true) :
    (Plan.new threads (κ + R) numNtts R).logTask threads ≤ κ + R - 1 := by
  have hreads : (Plan.new threads (κ + R) numNtts R).readsLanes = true := by
    simp only [Plan.rebuildsFromLanes, Bool.and_eq_true] at h; exact h.1
  have hsd := Plan.start_lt_of_readsLanes hreads
  have e1 : (Plan.new threads (κ + R) numNtts R).start = R := rfl
  have e2 : (Plan.new threads (κ + R) numNtts R).logD = κ + R := rfl
  have e3 : (Plan.new threads (κ + R) numNtts R).deepStart = Ntt.deepStart threads (κ + R) numNtts R := rfl
  have e4 : (Plan.new threads (κ + R) numNtts R).maxG = fit l2Words numNtts := rfl
  rw [e1, e3] at hsd
  unfold Plan.logTask Plan.logSub
  rw [e2, e3, e4]
  unfold Ntt.deepStart at hsd ⊢
  unfold parLog at hsd ⊢
  dsimp only at hsd ⊢
  split_ifs at hsd ⊢ <;> omega

/-- `encode_lane_major` in one pass. -/
theorem encodeLaneMajor_whole (pool : Pool) (msg : Array K) (n numNtts κ R : Nat) (keep : Keep) (init scratch : Buf)
    (hb : (decide (keep = .nothing) && (Plan.new pool.threads (κ + R) numNtts R).rebuildsFromLanes) = false) :
    encodeLaneMajor pool msg n numNtts κ R keep init scratch =
      let res := laneMajorPass pool msg n numNtts κ R (!decide (keep = .whole)) (2 ^ R) 0 (init, scratch, [])
      (if res.2.1 then .beforeDeep res.2.2.1 (κ + R) res.1 else .whole res.2.2.1 res.1, res.2.2.2.2) := by
  simp only [encodeLaneMajor, hb, Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero,
    Nat.div_self (pow_pos' R), List.range_one, List.map_cons, List.map_nil, Nat.zero_mul,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil, Option.getD_some]

/-- `encode_lane_major` by halves. -/
theorem encodeLaneMajor_halves (pool : Pool) (msg : Array K) (n numNtts κ R : Nat) (keep : Keep)
    (init scratch : Buf) (hR : 1 ≤ R)
    (hb : (decide (keep = .nothing) && (Plan.new pool.threads (κ + R) numNtts R).rebuildsFromLanes) = true) :
    encodeLaneMajor pool msg n numNtts κ R keep init scratch =
      let res1 := laneMajorPass pool msg n numNtts κ R (!decide (keep = .whole)) (2 ^ (R - 1)) (2 ^ (R - 1))
        (init, scratch, [])
      let res2 := laneMajorPass pool msg n numNtts κ R (!decide (keep = .whole)) (2 ^ (R - 1)) 0 res1.2.2
      (if res2.2.1 then .nothing res2.1 n else .whole res2.2.2.1 res2.1, res2.2.2.2.2) := by
  have hh : 2 ^ R >>> 1 = 2 ^ (R - 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.pow_div hR (by omega)]
  have h2 : 2 ^ R / 2 ^ (R - 1) = 2 := by
    rw [Nat.pow_div (by omega) (by omega), show R - (R - 1) = 1 by omega, Nat.pow_one]
  simp only [encodeLaneMajor, hb, ↓reduceIte, hh, h2, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, Nat.zero_mul, Nat.one_mul, List.reverse_cons,
    List.reverse_nil, List.foldl_cons, List.foldl_nil, Option.getD_some]

/-- **`encode_lane_major` keeps the codeword, its state before the deep layers, or nothing (by
halves), and hands the sink every row of the codeword once**, for every pool. -/
theorem encodeLaneMajor_eq (pool : Pool) (msg : Array K) (n numNtts κ R : Nat) (keep : Keep)
    (init scratch : Buf) (hn : 0 < numNtts) (hR : 1 ≤ R) :
    let p := Plan.new pool.threads (κ + R) numNtts R
    let r := encodeLaneMajor pool msg n numNtts κ R keep init scratch
    (∀ w p', r.1 = .whole w p' → p' = p ∧ ∀ q l, q < 2 ^ (κ + R) → l < numNtts →
      w q l = lanesCodeword κ R msg n numNtts q l) ∧
    (∀ w lr p', r.1 = .beforeDeep w lr p' → p' = p ∧ lr = κ + R ∧ ∀ q l, q < 2 ^ (κ + R) → l < numNtts →
      w q l = lanesBeforeDeep κ R p.deepStart msg n numNtts q l) ∧
    (∀ p' n', r.1 = .nothing p' n' → p' = p ∧ n' = n ∧ p.rebuildsFromLanes = true) ∧
    ∃ k, SunkCodeword (κ + R) numNtts k (lanesCodeword κ R msg n numNtts) r.2 := by
  intro p r
  have hlt := Plan.logTask_le_new pool (κ + R) numNtts R (by omega)
  cases hb : (decide (keep = .nothing) && p.rebuildsFromLanes)
  · have hr := encodeLaneMajor_whole pool msg n numNtts κ R keep init scratch hb
    obtain ⟨hp, -, hbuf, outs, ho, hmap, hv⟩ := laneMajorPass_eq pool msg n numNtts κ R (!decide (keep = .whole))
      (2 ^ R) 0 (init, scratch, []) hn (Or.inl ⟨rfl, rfl⟩)
      ⟨by simp, by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow 2 (by omega)⟩
    set res := laneMajorPass pool msg n numNtts κ R (!decide (keep = .whole)) (2 ^ R) 0 (init, scratch, [])
    have hhr : 2 ^ R * 2 ^ κ = 2 ^ (κ + R) := by rw [← Nat.pow_add, Nat.add_comm]
    rw [hhr] at hbuf hmap
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, List.nil_append] at hbuf hmap ho
    rw [show r = _ from hr]
    refine ⟨fun w p' h ↦ ?_, fun w lr p' h ↦ ?_, fun p' n' h ↦ ?_,
      if p.fusesRows then p.logTask pool.threads else p.logHandoverRows pool.threads, ?_, ?_⟩
    · cases hT1 : res.2.1 <;> simp only [hT1, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Codeword.whole.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, fun q l hq hl ↦ by rw [hbuf q l hq hl, hT1]; rfl⟩
    · cases hT1 : res.2.1 <;> simp only [hT1, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Codeword.beforeDeep.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hp, rfl, fun q l hq hl ↦ by rw [hbuf q l hq hl, hT1]; rfl⟩
    · cases hT1 : res.2.1 <;> simp [hT1] at h
    · show (List.map _ res.2.2.2.2).Perm _
      rw [ho, hmap]
    · rw [show (_ : Codeword × Sunk).2 = res.2.2.2.2 from rfl, ho]; exact hv
  · have hr := encodeLaneMajor_halves pool msg n numNtts κ R keep init scratch hR hb
    have hb' := hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
    obtain ⟨hkeep, hreb⟩ := hb'
    have hlt' := Plan.logTask_le_of_rebuilds pool.threads κ R numNtts hreb
    have hreads : p.readsLanes = true := by
      simp only [Plan.rebuildsFromLanes, Bool.and_eq_true] at hreb; exact hreb.1
    have hfuse : p.fusesRows = true := Plan.fusesRows_of_readsLanes _ _ _ _ hreads
    have hsd := Plan.start_lt_of_readsLanes hreads
    have hH : 2 ^ (R - 1) * 2 ^ κ = 2 ^ (κ + R - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdv : 2 ^ p.logTask pool.threads ∣ 2 ^ (R - 1) * 2 ^ κ := by
      rw [hH]; exact Nat.pow_dvd_pow 2 hlt'
    set res1 := laneMajorPass pool msg n numNtts κ R (!decide (keep = .whole)) (2 ^ (R - 1)) (2 ^ (R - 1))
      (init, scratch, [])
    set res2 := laneMajorPass pool msg n numNtts κ R (!decide (keep = .whole)) (2 ^ (R - 1)) 0 res1.2.2
    obtain ⟨-, -, -, outs1, ho1, hmap1, hv1⟩ := laneMajorPass_eq pool msg n numNtts κ R (!decide (keep = .whole))
      (2 ^ (R - 1)) (2 ^ (R - 1)) (init, scratch, []) hn (Or.inr hreads) ⟨hdv, hdv⟩
    obtain ⟨hp2, hd2, -, outs2, ho2, hmap2, hv2⟩ := laneMajorPass_eq pool msg n numNtts κ R
      (!decide (keep = .whole)) (2 ^ (R - 1)) 0 res1.2.2 hn (Or.inr hreads) ⟨by simp, hdv⟩
    have hT : res2.2.1 = true := by
      rw [hd2 hsd, hkeep, hfuse]; rfl
    have hk : (if p.fusesRows then p.logTask pool.threads else p.logHandoverRows pool.threads) =
        p.logTask pool.threads := by rw [hfuse]; rfl
    rw [hk] at hmap1 hmap2 hv1 hv2
    have hr' : r = (if res2.2.1 then .nothing res2.1 n else .whole res2.2.2.1 res2.1, res2.2.2.2.2) := hr
    rw [hr']
    refine ⟨fun w p' h ↦ by simp [hT] at h, fun w lr p' h ↦ by simp [hT] at h, fun p' n' h ↦ ?_,
      p.logTask pool.threads, ?_, ?_⟩
    · simp only [hT, ↓reduceIte, Codeword.nothing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp2, rfl, hreb⟩
    · show (List.map _ res2.2.2.2.2).Perm _
      have hMk : 2 ^ (R - 1) * 2 ^ κ / 2 ^ p.logTask pool.threads * 2 ^ p.logTask pool.threads =
          2 ^ (R - 1) * 2 ^ κ := Nat.div_mul_cancel hdv
      have hM : 2 ^ (κ + R) / 2 ^ p.logTask pool.threads =
          2 ^ (R - 1) * 2 ^ κ / 2 ^ p.logTask pool.threads + 2 ^ (R - 1) * 2 ^ κ / 2 ^ p.logTask pool.threads := by
        rw [show 2 ^ (κ + R) = (2 ^ (R - 1) * 2 ^ κ / 2 ^ p.logTask pool.threads +
            2 ^ (R - 1) * 2 ^ κ / 2 ^ p.logTask pool.threads) * 2 ^ p.logTask pool.threads by
          rw [Nat.add_mul, hMk, hH, ← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega,
          Nat.mul_div_cancel _ (pow_pos' _)]
      rw [ho2, ho1, List.nil_append, List.map_append, hmap1, hmap2, hM, List.range_add, List.map_append,
        List.map_map]
      refine (List.perm_append_comm.trans ?_)
      simp only [Nat.zero_mul, Nat.zero_add]
      refine List.Perm.of_eq (congrArg _ (List.map_congr_left fun j _ ↦ ?_))
      simp only [Function.comp, Nat.add_mul, hMk]
    · rw [ho2, ho1, List.nil_append]
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hv1 e he
      · exact hv2 e he

/-! ## The specification's committed words -/

/-- **Lane `l` of a stack's lane-major encode is `stackCodes`' lane `numNtts - 1 - l`**: the lanes
of a row run from the last message block to the first, the padding lanes first (zero blocks). -/
theorem stackCodes_lane (μ R : Nat) (hN : μ - 6 + R ≤ 63) (stack : Array K) (n numNtts : Nat)
    (hsize : stack.size = n * 2 ^ (μ - 6)) (hrow : numNtts ≤ 64) (l : Nat) (hl : l < numNtts) :
    col (μ - 6 + R) (lanesCodeword (μ - 6) R stack n numNtts) l =
      (stackCodes μ R stack).getD (numNtts - 1 - l) #[] := by
  have hu : numNtts - 1 - l < 64 := by omega
  simp only [stackCodes, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hu, ↓reduceDIte, Option.getD_some]
  refine codeword_col (μ - 6) R hN _ l _ fun p ↦ ?_
  have hp := Nat.mod_lt p (pow_pos' (μ - 6))
  simp only [laneWord, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hp, ↓reduceDIte, Option.getD_some]
  rw [Nat.add_comm (_ * _), Nat.mul_comm (numNtts - 1 - l)]
  split
  · rw [Array.getElem?_eq_none (by
      rw [hsize]
      have : n * 2 ^ (μ - 6) ≤ (numNtts - 1 - l) * 2 ^ (μ - 6) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm (2 ^ (μ - 6))]; omega)]
    rfl
  · rfl

/-- The row-major message of a level's lanes: word `3j + i` of row `v` is limb `i` of
`g[j + 2^k·v]` (`words(poly)` of a row of `2^k` elements). -/
def levelMsg (k : Nat) (g : Array E) : Buf := fun v c ↦
  (g.getD (c / 3 + 2 ^ k * v) 0).limb ⟨c % 3, Nat.mod_lt _ (by decide)⟩

/-- **Lane `c` of a level's encode is `levelCodes`' lane `c`.** -/
theorem levelCodes_lane (κ k R : Nat) (hN : κ + R ≤ 63) (g : Array E) (c : Nat) (hc : c < 3 * 2 ^ k) :
    col (κ + R) (rowsCodeword κ R (levelMsg k g)) c = (levelCodes κ k R g).getD c #[] := by
  simp only [levelCodes, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hc, ↓reduceDIte, Option.getD_some]
  refine codeword_col κ R hN _ c _ fun p ↦ ?_
  have hp := Nat.mod_lt p (pow_pos' κ)
  simp only [levelMsg, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hp, ↓reduceDIte, Option.getD_some]

end ProverAsm.Model.Ntt

end
