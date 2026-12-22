module

public import ProverAsm.Model.Ntt.Drivers.Source

/-!
# `transform`, the spine of an encode

`AdditiveNttF64::transform(win, start, src, on_rows, defer_deep)` (`crates/prover/pcs/src/ntt/encode.rs`)
runs the layers `start, …, log_d - 1` of a domain of `2^log_d` rows on the window's rows, the
layer-`start` blocks given by the source (`Source.buf`):

1. a lane-major message no gathered pass can read is transposed into the window's first block
   (`prepSource`);
2. the gathered passes of the plan (`gatheredPasses`), the first reading the source;
3. the replicas a deep-only plan cannot build itself (`replicateSource`);
4. the deep pass, in place (deferred into scratch, when asked and possible) or from a message held
   apart, its sub-blocks to the sink when the deep pass is split;
5. otherwise the hand-over of the window's rows to the sink.

The pool (`Pool`) is its size and the chunks it cuts `n` tasks into, any partition in order.

`transform_eq`: the window ends holding the layers on the source's replicas (the codeword), or,
deferred, the layers before `deep_start`; the sink receives the codeword's rows, each once, in
aligned blocks of one size.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- The pool: its size, and the chunks `[lo, hi)` it cuts `n` tasks into, a partition in order. -/
structure Pool where
  threads : Nat
  chunks : Nat → List (Nat × Nat)
  ok : ∀ n, IsChunking n (chunks n)

/-- A row the window holds: rows `firstRow, …, firstRow + held - 1`. -/
def InWin (firstRow held q : Nat) : Prop := firstRow ≤ q ∧ q < firstRow + held

/-! ## The window is whole blocks -/

/-- **A window of whole blocks of `2^m` rows holds the block of `2^k ≤ 2^m` rows of each of its
rows.** -/
theorem InWin.of_sameBlock {m firstRow held k q q' : Nat} (hf : 2 ^ m ∣ firstRow) (hh : 2 ^ m ∣ held)
    (hk : k ≤ m) (hq : InWin firstRow held q) (hs : SameBlock k q q') : InWin firstRow held q' := by
  have hs' : SameBlock m q q' := by
    have := hs.mono (a := m - k); rwa [show k + (m - k) = m by omega] at this
  unfold SameBlock at hs'
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨c, rfl⟩ := hh
  have hpos := pow_pos' m
  unfold InWin at *
  have h1 : a ≤ q / 2 ^ m := (Nat.le_div_iff_mul_le hpos).2 (by rw [Nat.mul_comm]; exact hq.1)
  have h2 : q / 2 ^ m < a + c := (Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.add_mul, Nat.mul_comm a, Nat.mul_comm c]; exact hq.2)
  rw [← hs'] at h1 h2
  refine ⟨?_, ?_⟩
  · have := (Nat.le_div_iff_mul_le hpos).1 h1; rw [Nat.mul_comm]; exact this
  · have := (Nat.div_lt_iff_lt_mul hpos).1 h2; rw [Nat.add_mul, Nat.mul_comm a, Nat.mul_comm c] at this; exact this

/-- **On a window of whole layer-`(D-m)` blocks, layers from `L ≥ D - m` read only the window.** -/
theorem layers_congr_win (tw : Nat → Nat → K) {D m firstRow held : Nat} (hf : 2 ^ m ∣ firstRow)
    (hh : 2 ^ m ∣ held) {L count : Nat} (hL : D - L ≤ m) (hc : L + count ≤ D) (f g : Buf) (l : Nat)
    (hfg : ∀ q, InWin firstRow held q → f q l = g q l) :
    ∀ q, InWin firstRow held q → layers tw D L count f q l = layers tw D L count g q l :=
  fun q hq ↦ layers_congr tw D count L f g q l hc fun q' hq' ↦ hfg q' (hq.of_sameBlock hf hh hL hq')

theorem pow_dvd_of_le {a b n : Nat} (h : a ≤ b) (hd : 2 ^ b ∣ n) : 2 ^ a ∣ n :=
  (Nat.pow_dvd_pow 2 h).trans hd

/-! ## The stages -/

/-- `Source::transpose_into` where the plan has no gathered pass to read a lane-major message. -/
def prepSource (p : Plan) (src : Source) (firstRow : Nat) (f : Buf) : Source × Buf :=
  match src with
  | .lanes msg n =>
    if p.readsLanes then (src, f)
    else (.inPlace, transposeLaneMajor msg n p.numNtts (p.logD - p.start) firstRow f)
  | _ => (src, f)

/-- The gathered passes `passes`, the first reading `src`, the state `(buffer, scratch)`; the source
left for the next stage (`Source::take`). -/
def gatheredPasses (pool : Pool) (t : AdditiveNtt) (p : Plan) (firstRow held : Nat) :
    List (Nat × Nat) → Source → Buf × Buf → Source × (Buf × Buf)
  | [], src, s => (src, s)
  | (layer, g) :: rest, src, s =>
    let gp : Gathered := ⟨p.logD, layer, g, p.numNtts, firstRow, held⟩
    gatheredPasses pool t p firstRow held rest .replicas
      (gatheredPass t gp src (pool.chunks (src.tasks gp.step)) s)

/-- `Source::replicate`: the replicas, if no pass builds them. -/
def replicateSource (p : Plan) (src : Source) (firstRow held : Nat) (f : Buf) : Source × Buf :=
  let msgRows := 2 ^ (p.logD - p.start)
  match src with
  | .inPlace => (.replicas, replicate none p.numNtts msgRows firstRow held f)
  | .rows m => if p.hasDeep then (src, f) else (.replicas, replicate (some m) p.numNtts msgRows firstRow held f)
  | _ => (src, f)

/-- Whether the source is the buffer's replicas. -/
def Source.isReplicas : Source → Bool
  | .replicas => true
  | _ => false

/-- `transform`: the plan, whether the deep pass deferred, and the state (buffer, scratch, the
blocks handed to the sink). `sink` says whether there is a row sink. -/
def transform (pool : Pool) (logD numNtts firstRow held start : Nat) (src : Source) (sink defer : Bool)
    (st : DeepState) : Plan × Bool × DeepState :=
  let t := AdditiveNtt.standard logD
  let p := Plan.new pool.threads logD numNtts start
  let s1 := prepSource p src firstRow st.1
  let s2 := gatheredPasses pool t p firstRow held p.gathered s1.1 (s1.2, st.2.1)
  let s3 := replicateSource p s2.1 firstRow held s2.2.1
  let deepSink := sink && p.fusesRows
  let dfr := defer && deepSink && s3.1.isReplicas
  let lt := p.logTask pool.threads
  let ds : DeepState := (s3.2, s2.2.2, st.2.2)
  let ds := if p.hasDeep then
      match s3.1 with
      | .rows m => deepWithMessage t p lt m (logD - start) true deepSink (pool.chunks (2 ^ (logD - lt))) ds
      | _ => deepInPlace t p lt firstRow held deepSink dfr ds
    else ds
  let ds := if sink && !p.fusesRows then
      (ds.1, ds.2.1, ds.2.2 ++ handOver ds.1 firstRow held (p.logHandoverRows pool.threads))
    else ds
  (p, dfr, ds)

/-! ## The stages are the layers -/

section

variable (logD numNtts firstRow held start : Nat)

/-- **The transpose leaves the source's replicas as they were**, on the window. -/
theorem prepSource_buf (p : Plan) (hp : p.logD = logD ∧ p.numNtts = numNtts ∧ p.start = start)
    (src : Source) (f : Buf) (hf : 2 ^ (logD - start) ∣ firstRow)
    (hwhole : ∀ msg n, src = .lanes msg n → p.readsLanes = false → firstRow = 0 ∧ held = 2 ^ logD)
    (hs : start ≤ logD) :
    ∀ q l, InWin firstRow held q → l < numNtts →
      (prepSource p src firstRow f).1.buf (2 ^ (logD - start)) firstRow numNtts (prepSource p src firstRow f).2 q l =
        src.buf (2 ^ (logD - start)) firstRow numNtts f q l := by
  intro q l hq hl
  obtain ⟨rfl, rfl, rfl⟩ := hp
  cases src with
  | lanes msg n =>
    unfold prepSource
    split_ifs with hr
    · rfl
    · obtain ⟨h0, -⟩ := hwhole msg n rfl (by simpa using hr)
      simp only [Source.buf]
      have hlt := Nat.mod_lt q (pow_pos' (p.logD - p.start))
      rw [transposeLaneMajor_eq _ _ _ _ _ _ _ _ (by omega) (by omega) hl, Nat.add_sub_cancel_left]
  | _ => rfl

/-- **The gathered passes from `layer` are the layers `layer, …, deep_start - 1` on the source's
replicas**, on the window; with none, the source and the state are left. -/
theorem gatheredPasses_eq (pool : Pool) (p : Plan) (hp : p.logD = logD ∧ p.numNtts = numNtts)
    (hds : p.deepStart ≤ logD) (hg : 1 ≤ p.maxG) (hf : 2 ^ (logD - start) ∣ firstRow)
    (hh : 2 ^ (logD - start) ∣ held) :
    ∀ (fuel layer : Nat) (src : Source) (s : Buf × Buf), start ≤ layer → layer ≤ p.deepStart →
      p.deepStart - layer ≤ fuel →
      (∀ msg n, src = .lanes msg n → 3 ≤ logD - layer - min (p.deepStart - layer) p.maxG ∧ numNtts % 8 = 0) →
      let r := gatheredPasses pool (AdditiveNtt.standard logD) p firstRow held (p.gatheredFrom fuel layer) src s
      (layer = p.deepStart → r = (src, s)) ∧ (layer < p.deepStart → r.1 = .replicas) ∧
      ∀ q l, InWin firstRow held q → l < numNtts → layer < p.deepStart →
        r.2.1 q l = layers (AdditiveNtt.standard logD).twiddle logD layer (p.deepStart - layer)
          (src.buf (2 ^ (logD - layer)) firstRow numNtts s.1) q l
  | 0, layer, src, s, h1, h2, h3, _ => by
    have : layer = p.deepStart := by omega
    subst this
    simp [Plan.gatheredFrom, gatheredPasses]
  | fuel + 1, layer, src, s, h1, h2, h3, hlanes => by
    obtain ⟨hpl, hpn⟩ := hp
    by_cases hl : layer < p.deepStart
    · set g := min (p.deepStart - layer) p.maxG with hgdef
      have hgf : p.gatheredFrom (fuel + 1) layer = (layer, g) :: p.gatheredFrom fuel (layer + g) := by
        simp only [Plan.gatheredFrom, hl, ↓reduceIte, hgdef]
      set gp : Gathered := ⟨p.logD, layer, g, p.numNtts, firstRow, held⟩ with hgp
      have hok : gp.Ok := by
        refine ⟨by simp only [gp]; omega, ?_, ?_⟩
        · exact pow_dvd_of_le (by simp only [gp]; omega) hf
        · exact pow_dvd_of_le (by simp only [gp]; omega) hh
      set s' := gatheredPass (AdditiveNtt.standard logD) gp src (pool.chunks (src.tasks gp.step)) s
      have hpass : ∀ q l, InWin firstRow held q → l < numNtts →
          s'.1 q l = layers (AdditiveNtt.standard logD).twiddle logD layer g
            (src.buf (2 ^ (logD - layer)) firstRow numNtts s.1) q l := by
        intro q l hq hl'
        have e := gatheredPass_eq gp hok src (pool.chunks _) (pool.ok _)
          (fun msg n h ↦ by
            obtain ⟨a, b⟩ := hlanes msg n h
            refine ⟨?_, by simp only [gp]; rw [hpn]; exact b⟩
            simp only [Gathered.logStep, gp]; omega)
          s q hq.1 hq.2 l (fun _ _ _ ↦ by simp only [gp]; omega)
        show (gatheredPass _ gp src _ s).1 q l = _
        simp only [gp, Gathered.B, hpl, hpn] at e ⊢
        exact e
      have ih := gatheredPasses_eq pool p ⟨hpl, hpn⟩ hds hg hf hh fuel (layer + g) .replicas s'
        (by omega) (by omega) (by omega) (fun _ _ h ↦ by cases h)
      rw [hgf]
      simp only [gatheredPasses]
      refine ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_, fun q l hq hl' _ ↦ ?_⟩
      · by_cases he : layer + g = p.deepStart
        · rw [ih.1 he]
        · exact ih.2.1 (by omega)
      · by_cases he : layer + g = p.deepStart
        · rw [ih.1 he]
          rw [hpass q l hq hl', show p.deepStart - layer = g by omega]
        · rw [ih.2.2 q l hq hl' (by omega),
            show Source.replicas.buf (2 ^ (logD - (layer + g))) firstRow numNtts s'.1 = s'.1 from rfl,
            layers_congr_win _ hf hh (by omega) (by omega) s'.1 _ l (fun q hq ↦ hpass q l hq hl') q hq,
            ← layers_add, show g + (p.deepStart - (layer + g)) = p.deepStart - layer by omega]
    · have : layer = p.deepStart := by omega
      subst this
      simp [Plan.gatheredFrom, gatheredPasses]

/-- **The replicas `replicate` builds are the source's**, on the window. -/
theorem replicateSource_buf (p : Plan) (hp : p.logD = logD ∧ p.numNtts = numNtts ∧ p.start = start)
    (src : Source) (f : Buf) (hn : 0 < numNtts) (hf : 2 ^ (logD - start) ∣ firstRow)
    (hh : 2 ^ (logD - start) ∣ held) (hrows : ∀ m, src = .rows m → firstRow = 0) :
    let r := replicateSource p src firstRow held f
    (r.1 = .replicas ∨ r = (src, f)) ∧
    ∀ q l, InWin firstRow held q → l < numNtts →
      r.1.buf (2 ^ (logD - start)) firstRow numNtts r.2 q l = src.buf (2 ^ (logD - start)) firstRow numNtts f q l := by
  obtain ⟨rfl, rfl, rfl⟩ := hp
  have hm := pow_pos' (p.logD - p.start)
  have hmod : ∀ q, InWin firstRow held q → (q - firstRow) % 2 ^ (p.logD - p.start) = q % 2 ^ (p.logD - p.start) := by
    intro q hq
    obtain ⟨a, ha⟩ := hf
    rw [ha] at hq ⊢
    exact Nat.sub_mul_mod hq.1
  cases src with
  | inPlace =>
    refine ⟨Or.inl rfl, fun q l hq hl ↦ ?_⟩
    simp only [replicateSource, Source.buf]
    rw [replicate_eq _ _ _ _ _ hn hm hh f q l hq.1 hq.2 hl]
    simp only [msgWord]
    have hd := div_mod_of_lt (a := (q - firstRow) % 2 ^ (p.logD - p.start)) hl
    rw [hd.1, hd.2, hmod q hq]
  | rows m =>
    unfold replicateSource
    split_ifs
    · exact ⟨Or.inr rfl, fun _ _ _ _ ↦ rfl⟩
    · refine ⟨Or.inl rfl, fun q l hq hl ↦ ?_⟩
      simp only [Source.buf]
      rw [replicate_eq _ _ _ _ _ hn hm hh f q l hq.1 hq.2 hl]
      simp only [msgWord]
      have hd := div_mod_of_lt (a := (q - firstRow) % 2 ^ (p.logD - p.start)) hl
      rw [hd.1, hd.2, hmod q hq]
  | replicas => exact ⟨Or.inr rfl, fun _ _ _ _ ↦ rfl⟩
  | lanes _ _ => exact ⟨Or.inr rfl, fun _ _ _ _ ↦ rfl⟩

end

/-! ## `transform` -/

theorem Plan.start_lt_of_readsLanes {p : Plan} (h : p.readsLanes = true) : p.start < p.deepStart := by
  simp only [Plan.readsLanes, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem Plan.logTask_le (threads : Nat) (p : Plan) (h : p.deepStart ≤ p.logD) : p.logTask threads ≤ p.logD := by
  unfold Plan.logTask Plan.logSub; omega

theorem handOver_in (f : Buf) (firstRow held k : Nat) :
    ∀ e ∈ handOver f firstRow held k, ∀ i < 2 ^ k, e.1 + i < firstRow + held ∧ firstRow ≤ e.1 + i := by
  intro e he i hi
  simp only [handOver, List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  have : (j + 1) * 2 ^ k ≤ held / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hj
  have := Nat.div_mul_le_self held (2 ^ k)
  rw [Nat.succ_mul] at *
  simp only
  omega

/-- A block handed over at one of the window's aligned block starts lies in the window. -/
theorem block_inWin {outs : Sunk} {firstRow held k : Nat} {b : Bool}
    (hm : outs.map (·.1) = if b then (List.range (held / 2 ^ k)).map (firstRow + · * 2 ^ k) else []) :
    ∀ e ∈ outs, ∀ i < 2 ^ k, InWin firstRow held (e.1 + i) := by
  intro e he i hi
  have h : e.1 ∈ outs.map (·.1) := List.mem_map_of_mem he
  rw [hm] at h
  cases b
  · simp at h
  · simp only [↓reduceIte, List.mem_map, List.mem_range] at h
    obtain ⟨j, hj, hje⟩ := h
    have : (j + 1) * 2 ^ k ≤ held / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hj
    have := Nat.div_mul_le_self held (2 ^ k)
    rw [Nat.succ_mul] at *
    unfold InWin
    omega

/-- The hand-over after the deep pass: with a sink and no split deep pass, every block of the
window's rows goes to the sink. -/
theorem transform_finish (sink fr dfr : Bool) (hd : dfr = true → fr = true)
    (firstRow held numNtts lt lr : Nat) (G C : Buf) (base : Sunk) (ds1 : DeepState)
    (h1 : ∀ q l, InWin firstRow held q → l < numNtts → ds1.1 q l = if dfr then G q l else C q l)
    (h2 : ∃ outs : Sunk, ds1.2.2 = base ++ outs ∧
      outs.map (·.1) = (if sink && fr then (List.range (held / 2 ^ lt)).map (firstRow + · * 2 ^ lt) else []) ∧
      ∀ e ∈ outs, ∀ i < 2 ^ lt, ∀ l, l < numNtts → e.2 i l = C (e.1 + i) l) :
    let ds2 := if sink && !fr then (ds1.1, ds1.2.1, ds1.2.2 ++ handOver ds1.1 firstRow held lr) else ds1
    let k := if fr then lt else lr
    (∀ q l, InWin firstRow held q → l < numNtts → ds2.1 q l = if dfr then G q l else C q l) ∧
    ∃ outs : Sunk, ds2.2.2 = base ++ outs ∧
      outs.map (·.1) = (if sink then (List.range (held / 2 ^ k)).map (firstRow + · * 2 ^ k) else []) ∧
      ∀ e ∈ outs, ∀ i < 2 ^ k, ∀ l, l < numNtts → e.2 i l = C (e.1 + i) l := by
  obtain ⟨outs, ho, hm, hv⟩ := h2
  cases sink <;> cases fr
  · have h0 : outs = [] := List.map_eq_nil_iff.1 hm
    subst h0
    exact ⟨h1, [], ho, rfl, by simp⟩
  · have h0 : outs = [] := List.map_eq_nil_iff.1 hm
    subst h0
    exact ⟨h1, [], ho, rfl, by simp⟩
  · have h0 : outs = [] := List.map_eq_nil_iff.1 hm
    have hdf : dfr = false := by cases dfr <;> simp_all
    subst h0 hdf
    refine ⟨h1, handOver ds1.1 firstRow held lr, by simp [ho], (handOver_spec _ _ _ _).1, ?_⟩
    intro e he i hi l hl
    rw [(handOver_spec _ _ _ _).2 e he i l]
    have hw := handOver_in _ _ _ _ e he i hi
    simpa using h1 (e.1 + i) l ⟨hw.2, hw.1⟩ hl
  · exact ⟨h1, outs, ho, hm, hv⟩

/-- **`transform` leaves the window holding the codeword**, the layers `start, …, log_d - 1` on the
source's replicas, **or, deferred, the layers before `deep_start`; the sink receives the codeword's
rows**, in aligned blocks of `2^k` rows, the window's blocks in order, each once. This holds for
every pool: its size moves the plan and the task sizes, its chunks the order of the tasks. -/
theorem transform_eq (pool : Pool) (logD numNtts firstRow held start : Nat) (src : Source)
    (sink defer : Bool) (st : DeepState) (hn : 0 < numNtts) (hs : start ≤ logD)
    (hf : 2 ^ (logD - start) ∣ firstRow) (hh : 2 ^ (logD - start) ∣ held)
    (hwin : (firstRow = 0 ∧ held = 2 ^ logD) ∨
      ∃ msg n, src = .lanes msg n ∧ (Plan.new pool.threads logD numNtts start).readsLanes = true)
    (hlt : 2 ^ (Plan.new pool.threads logD numNtts start).logTask pool.threads ∣ firstRow ∧
      2 ^ (Plan.new pool.threads logD numNtts start).logTask pool.threads ∣ held) :
    let p := Plan.new pool.threads logD numNtts start
    let X := src.buf (2 ^ (logD - start)) firstRow numNtts st.1
    let C := layers (AdditiveNtt.standard logD).twiddle logD start (logD - start) X
    let G := layers (AdditiveNtt.standard logD).twiddle logD start (p.deepStart - start) X
    let r := transform pool logD numNtts firstRow held start src sink defer st
    let k := if p.fusesRows then p.logTask pool.threads else p.logHandoverRows pool.threads
    r.1 = p ∧ (p.start < p.deepStart → r.2.1 = (defer && sink && p.fusesRows)) ∧
    (∀ q l, InWin firstRow held q → l < numNtts → r.2.2.1 q l = if r.2.1 then G q l else C q l) ∧
    ∃ outs : Sunk, r.2.2.2.2 = st.2.2 ++ outs ∧
      outs.map (·.1) = (if sink then (List.range (held / 2 ^ k)).map (firstRow + · * 2 ^ k) else []) ∧
      ∀ e ∈ outs, ∀ i < 2 ^ k, ∀ l, l < numNtts → e.2 i l = C (e.1 + i) l := by
  intro p X C G r k
  have hpd : p.logD = logD ∧ p.numNtts = numNtts ∧ p.start = start := ⟨rfl, rfl, rfl⟩
  have hds : p.deepStart ≤ logD := Plan.deepStart_le _ _ _ _ hs
  have hsd : start ≤ p.deepStart := Plan.start_le_deepStart _ _ _ _
  have hg : 1 ≤ p.maxG := Plan.one_le_fit _ _
  have hlsub : p.logSub ≤ p.logTask pool.threads := Plan.logSub_le_logTask _ _
  have hltD : p.logTask pool.threads ≤ logD := Plan.logTask_le _ p hds
  have hgC : ∀ (Y : Buf) l, (∀ q, InWin firstRow held q → Y q l = G q l) →
      ∀ q, InWin firstRow held q →
        layers (AdditiveNtt.standard logD).twiddle logD p.deepStart (logD - p.deepStart) Y q l = C q l := by
    intro Y l hY q hq
    rw [layers_congr_win _ hf hh (by omega) (by omega) Y G l hY q hq]
    show layers _ _ _ _ (layers _ _ start (p.deepStart - start) X) q l = layers _ _ start (logD - start) X q l
    have e := layers_add (AdditiveNtt.standard logD).twiddle logD (p.deepStart - start) (logD - p.deepStart) start X
    rw [show start + (p.deepStart - start) = p.deepStart by omega,
      show p.deepStart - start + (logD - p.deepStart) = logD - start by omega] at e
    rw [e]
  -- stage 1: the transpose
  set s1 := prepSource p src firstRow st.1 with hs1
  have h1 : ∀ q l, InWin firstRow held q → l < numNtts →
      s1.1.buf (2 ^ (logD - start)) firstRow numNtts s1.2 q l = X q l :=
    prepSource_buf logD numNtts firstRow held start p hpd src st.1 hf
      (fun msg n h hr ↦ by
        rcases hwin with hw | ⟨msg', n', h', hr'⟩
        · exact hw
        · exact absurd hr' (by simp only [p] at hr; rw [hr]; decide)) hs
  have h1l : ∀ msg n, s1.1 = .lanes msg n → p.readsLanes = true := by
    intro msg n h
    simp only [s1, prepSource] at h
    cases src with
    | lanes m k => by_contra hr; simp [hr] at h
    | _ => simp at h
  -- stage 2: the gathered passes
  have h2 := gatheredPasses_eq logD numNtts firstRow held start pool p ⟨rfl, rfl⟩ hds hg hf hh
    (p.deepStart - start) start s1.1 (s1.2, st.2.1) le_rfl hsd le_rfl
    (fun msg n h ↦ by
      have hr := h1l msg n h
      simp only [Plan.readsLanes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      exact ⟨by simp only [p, Plan.new] at hr ⊢; omega, hr.1.2⟩)
  set s2 := gatheredPasses pool (AdditiveNtt.standard logD) p firstRow held
    (p.gatheredFrom (p.deepStart - start) start) s1.1 (s1.2, st.2.1) with hs2
  have h2v : ∀ q l, InWin firstRow held q → l < numNtts →
      s2.1.buf (2 ^ (logD - start)) firstRow numNtts s2.2.1 q l = G q l := by
    intro q l hq hl
    by_cases he : start = p.deepStart
    · have e2 : s2 = (s1.1, (s1.2, st.2.1)) := h2.1 he
      rw [e2, h1 q l hq hl]
      show X q l = layers _ _ start (p.deepStart - start) X q l
      rw [← he, Nat.sub_self, layers]
    · rw [h2.2.1 (by omega)]
      show s2.2.1 q l = G q l
      rw [h2.2.2 q l hq hl (by omega)]
      exact layers_congr_win _ hf hh (by omega) (by omega) _ X l (fun q hq ↦ h1 q l hq hl) q hq
  -- stage 3: the replicas
  set s3 := replicateSource p s2.1 firstRow held s2.2.1 with hs3
  have h3 := replicateSource_buf logD numNtts firstRow held start p hpd s2.1 s2.2.1 hn hf hh
    (fun m hm ↦ by
      rcases hwin with hw | ⟨msg, n, rfl, hr⟩
      · exact hw.1
      · have := h2.2.1 (Plan.start_lt_of_readsLanes hr)
        rw [hm] at this; cases this)
  have h3v : ∀ q l, InWin firstRow held q → l < numNtts →
      s3.1.buf (2 ^ (logD - start)) firstRow numNtts s3.2 q l = G q l :=
    fun q l hq hl ↦ (h3.2 q l hq hl).trans (h2v q l hq hl)
  have h3c : s3.1 = .replicas ∨ ∃ m, s3.1 = .rows m ∧ p.hasDeep = true ∧ firstRow = 0 ∧ held = 2 ^ logD := by
    rcases h3.1 with h | h
    · exact Or.inl h
    · rw [hs3, h]
      by_cases hlt' : start < p.deepStart
      · exact Or.inl (h2.2.1 hlt')
      · have e2 : s2 = (s1.1, (s1.2, st.2.1)) := h2.1 (by omega)
        rw [e2]
        rw [e2] at h
        rcases hs1' : s1.1 with _ | _ | m | ⟨msg, n⟩
        · exact Or.inl rfl
        · rw [hs1'] at h; simp [replicateSource] at h
        · rw [hs1'] at h
          simp only [replicateSource] at h
          split_ifs at h with hd
          · refine Or.inr ⟨m, rfl, hd, ?_⟩
            rcases hwin with hw | ⟨msg, n, rfl, hr⟩
            · exact hw
            · simp only [s1, prepSource] at hs1'
              split_ifs at hs1'
          · simp at h
        · exact absurd (Plan.start_lt_of_readsLanes (h1l msg n hs1')) hlt'
  -- stage 4: the deep pass
  set lt := p.logTask pool.threads
  set deepSink := sink && p.fusesRows
  set dfr := defer && deepSink && s3.1.isReplicas
  set ds0 : DeepState := (s3.2, s2.2.2, st.2.2)
  have hdfr : dfr = true → p.fusesRows = true := fun h ↦ by
    simp only [dfr, deepSink, Bool.and_eq_true] at h; exact h.1.2.2
  have hfh : p.fusesRows = true → p.hasDeep = true := fun h ↦ by
    simp only [Plan.fusesRows, Plan.hasDeep, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact h.2
  set ds1 : DeepState := if p.hasDeep then
      match s3.1 with
      | .rows m => deepWithMessage (AdditiveNtt.standard logD) p lt m (logD - start) true deepSink
          (pool.chunks (2 ^ (logD - lt))) ds0
      | _ => deepInPlace (AdditiveNtt.standard logD) p lt firstRow held deepSink dfr ds0
    else ds0 with hds1
  have hr : r = (p, dfr, if sink && !p.fusesRows then
      (ds1.1, ds1.2.1, ds1.2.2 ++ handOver ds1.1 firstRow held (p.logHandoverRows pool.threads)) else ds1) := rfl
  have hstage : (∀ q l, InWin firstRow held q → l < numNtts → ds1.1 q l = if dfr then G q l else C q l) ∧
      ∃ outs : Sunk, ds1.2.2 = st.2.2 ++ outs ∧
        outs.map (·.1) = (if deepSink then (List.range (held / 2 ^ lt)).map (firstRow + · * 2 ^ lt) else []) ∧
        ∀ e ∈ outs, ∀ i < 2 ^ lt, ∀ l, l < numNtts → e.2 i l = C (e.1 + i) l := by
    rcases h3c with hrep | ⟨m, hm, hd, h0, hheld⟩
    · have hG : ∀ q l, InWin firstRow held q → l < numNtts → s3.2 q l = G q l := fun q l hq hl ↦ by
        have := h3v q l hq hl; rw [hrep] at this; exact this
      by_cases hd : p.hasDeep = true
      · have hds1' : ds1 = deepInPlace (AdditiveNtt.standard logD) p lt firstRow held deepSink dfr ds0 := by
          rw [hds1, ite_eq_left hd, hrep]
        obtain ⟨k1, outs, ho, hmap, hv⟩ := deepInPlace_eq p lt firstRow held deepSink dfr hlsub (by omega)
          (by omega) hlt.1 hlt.2 ds0
        have hpl : p.logD = logD := rfl
        rw [hpl] at k1 hv
        rw [hds1']
        refine ⟨fun q l hq hl ↦ ?_, outs, ho, ?_, fun e he i hi l hl ↦ ?_⟩
        · rw [k1 q l hq.1 hq.2]
          cases dfr
          · exact hgC _ l (fun q hq ↦ hG q l hq hl) q hq
          · exact hG q l hq hl
        · rw [hmap]
        · rw [hv e he i hi l]
          exact hgC _ l (fun q hq ↦ hG q l hq hl) _ (block_inWin hmap e he i hi)
      · have hds1' : ds1 = ds0 := by rw [hds1, ite_eq_right hd]
        have hdf : dfr = false := by
          cases h : dfr
          · rfl
          · exact absurd (hfh (hdfr h)) hd
        have hds' : p.deepStart = logD := by
          simp only [Plan.hasDeep, decide_eq_true_eq] at hd; omega
        have hds0 : deepSink = false := by
          cases h : p.fusesRows
          · simp [deepSink, h]
          · exact absurd (hfh h) hd
        rw [hds1', hdf, hds0]
        refine ⟨fun q l hq hl ↦ ?_, [], by simp [ds0], by simp, by simp⟩
        show s3.2 q l = C q l
        rw [hG q l hq hl]
        show layers _ _ start (p.deepStart - start) X q l = layers _ _ start (logD - start) X q l
        rw [hds']
    · have hdf : dfr = false := by simp [dfr, hm, Source.isReplicas]
      have hds1' : ds1 = deepWithMessage (AdditiveNtt.standard logD) p lt m (logD - start) true deepSink
          (pool.chunks (2 ^ (logD - lt))) ds0 := by rw [hds1, ite_eq_left hd, hm]
      obtain ⟨k1, outs, ho, hmap, hv⟩ := deepWithMessage_eq p lt m (logD - start) true deepSink hlsub hltD
        hds (pool.chunks _) (pool.ok _) ds0
      have hpl : p.logD = logD := rfl
      rw [hpl] at k1 hv hmap
      have hY : ∀ l, ∀ q, InWin firstRow held q → l < numNtts → m (q % 2 ^ (logD - start)) l = G q l :=
        fun l q hq hl ↦ by have := h3v q l hq hl; rw [hm] at this; exact this
      have hwin' : ∀ q, InWin firstRow held q ↔ q < 2 ^ logD := fun q ↦ by
        unfold InWin; rw [h0, hheld]; omega
      rw [hds1', hdf]
      refine ⟨fun q l hq hl ↦ ?_, outs, ho, ?_, fun e he i hi l hl ↦ ?_⟩
      · rw [k1 q l ((hwin' q).1 hq)]
        exact hgC _ l (fun q hq ↦ hY l q hq hl) q hq
      · rw [hmap, h0, hheld, Nat.pow_div hltD (by omega)]
        simp only [Nat.zero_add]
      · rw [hv e he i hi l]
        refine hgC _ l (fun q hq ↦ hY l q hq hl) _ ?_
        have hm' := hmap
        rw [show (List.range (2 ^ (logD - lt))).map (· * 2 ^ lt) =
          (List.range (held / 2 ^ lt)).map (firstRow + · * 2 ^ lt) by
            rw [h0, hheld, Nat.pow_div hltD (by omega)]; simp only [Nat.zero_add]] at hm'
        exact block_inWin hm' e he i hi
  have hdfr' : p.start < p.deepStart → dfr = (defer && sink && p.fusesRows) := fun h ↦ by
    have e2 : s2.1 = .replicas := h2.2.1 h
    have e3 : s3.1 = .replicas := by rw [hs3, e2]; rfl
    simp only [dfr, deepSink, e3, Source.isReplicas, Bool.and_true, Bool.and_assoc]
  rw [hr]
  exact ⟨rfl, hdfr', transform_finish sink p.fusesRows dfr hdfr firstRow held numNtts lt
    (p.logHandoverRows pool.threads) G C st.2.2 ds1 hstage.1 hstage.2⟩

end ProverAsm.Model.Ntt

end
