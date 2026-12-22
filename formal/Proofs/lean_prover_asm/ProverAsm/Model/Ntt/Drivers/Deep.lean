module

public import ProverAsm.Model.Ntt.Drivers.Gathered

/-!
# The deep pass and the hand-over

`DeepPass` (`crates/prover/pcs/src/ntt/deep.rs`) runs the layers `deep_start, …, log_d - 1` one task
at a time: task `k` is the sub-block of `2^log_task` rows from row `k·2^log_task`, sub-block `k` of
`2^(log_d - log_task)` of the domain, which `run_layers` transforms in a buffer of its own and hands
to the row sink (`on_rows`). `log_task` depends on the pool's size (`Plan::log_task`), a parameter
`lt` here: the results hold for every `lt` from `log_sub` to `log_d`.

- `in_place`: the buffer holds the replicas; each task runs where it is, or, deferred, in scratch,
  the buffer keeping its state before the pass. `parallel::chunks_mut` hands each task its own
  sub-block: the site's disjointness obligation is that task `k` reads and writes rows
  `k·2^lt, …, (k+1)·2^lt - 1` only.
- `with_message`: a row-major message held apart; each task reads its rows of the replicas from
  the message (or copies whole replicas into scratch) and writes its sub-block out once, if there is
  a buffer. `parallel::for_each_chunk` over the tasks: the same obligation, on the output.

`hand_over` (`encode.rs`): the rows of the buffer to the sink in blocks of `2^log_handover_rows`,
`parallel::chunks_mut`, each block read by one task.

The sink is modelled as the list of the blocks it receives, `(first row, rows)`, in the order of the
sequential loop; the sink is called from pool tasks in any order, and each block once.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- The blocks handed to the row sink: each its first row and its rows. -/
abbrev Sunk := List (Nat × Buf)

/-- A pass's state: the buffer, the thread's scratch, the blocks handed to the sink. -/
abbrev DeepState := Buf × Buf × Sunk

/-- `DeepPass::in_place`'s task `k`, tasks of `2^lt` rows, `sink` whether it hands its rows over. -/
def deepInPlaceTask (t : AdditiveNtt) (p : Plan) (lt : Nat) (sink defer : Bool) (k : Nat)
    (st : DeepState) : DeepState :=
  let words := gather st.1 (k * 2 ^ lt) 1
  if defer then
    let out := runLayersSub t st.2.1 (some words) p.logD p.deepStart (p.logD - lt) k none
    (st.1, out, if sink then st.2.2 ++ [(k * 2 ^ lt, out)] else st.2.2)
  else
    let out := runLayersSub t words none p.logD p.deepStart (p.logD - lt) k none
    (drain st.1 (2 ^ lt) k 1 0 out, st.2.1, if sink then st.2.2 ++ [(k * 2 ^ lt, out)] else st.2.2)

/-- `DeepPass::in_place` on the window of `held` rows from `firstRow`. -/
def deepInPlace (t : AdditiveNtt) (p : Plan) (lt firstRow held : Nat) (sink defer : Bool)
    (st : DeepState) : DeepState :=
  (List.range (held / 2 ^ lt)).foldl (fun st k ↦ deepInPlaceTask t p lt sink defer (firstRow / 2 ^ lt + k) st) st

/-- `DeepPass::with_message`'s task `k`, the message `msg` of `2^logMsg` rows: it reads its rows of
the replicas from the message, or copies whole replicas into scratch, and writes them out if `out`. -/
def deepMsgTask (t : AdditiveNtt) (p : Plan) (lt : Nat) (msg : Buf) (logMsg : Nat) (out sink : Bool)
    (k : Nat) (st : DeepState) : DeepState :=
  let src := if lt ≤ logMsg then some (gather msg (k * 2 ^ lt % 2 ^ logMsg) 1) else none
  let scr : Buf := if lt ≤ logMsg then st.2.1 else fun i l ↦ msg (i % 2 ^ logMsg) l
  let res := runLayersSub t scr src p.logD p.deepStart (p.logD - lt) k none
  (if out then drain st.1 (2 ^ lt) k 1 0 res else st.1, res,
    if sink then st.2.2 ++ [(k * 2 ^ lt, res)] else st.2.2)

/-- `DeepPass::with_message` over the chunks `cs` of its `2^(log_d - lt)` tasks. -/
def deepWithMessage (t : AdditiveNtt) (p : Plan) (lt : Nat) (msg : Buf) (logMsg : Nat) (out sink : Bool)
    (cs : List (Nat × Nat)) (st : DeepState) : DeepState :=
  forEachChunk cs (fun lo hi st ↦
    (List.range' lo (hi - lo)).foldl (fun st k ↦ deepMsgTask t p lt msg logMsg out sink k st) st) st

/-- `hand_over`: the buffer's rows from `firstRow`, `held` of them, in blocks of `2^lr`. -/
def handOver (f : Buf) (firstRow held lr : Nat) : Sunk :=
  (List.range (held / 2 ^ lr)).map fun i ↦ (firstRow + i * 2 ^ lr, gather f (firstRow + i * 2 ^ lr) 1)

/-! ## A task is the layers on its sub-block -/

theorem drain_block (f out : Buf) (lt k p l : Nat) :
    drain f (2 ^ lt) k 1 0 out p l = if p / 2 ^ lt = k then out (p % 2 ^ lt) l else f p l := by
  simp [drain, Nat.mod_one]

theorem block_row (lt k i : Nat) (hi : i < 2 ^ lt) : (k * 2 ^ lt + i) / 2 ^ lt = k ∧ (k * 2 ^ lt + i) % 2 ^ lt = i :=
  div_mod_of_lt hi

/-- **A deep task's `run_layers` is the layers from `deep_start` on its sub-block**, from an input
that is the sub-block of `G`. -/
theorem deep_block (p : Plan) (lt : Nat) (hlt : p.logSub ≤ lt) (hltD : lt ≤ p.logD)
    (hds : p.deepStart ≤ p.logD) (buf : Buf) (src : Option Buf) (k : Nat) (G : Buf)
    (hin : ∀ i < 2 ^ lt, ∀ l, src.getD buf i l = G (k * 2 ^ lt + i) l) :
    ∀ i < 2 ^ lt, ∀ l, runLayersSub (AdditiveNtt.standard p.logD) buf src p.logD p.deepStart (p.logD - lt) k none i l =
      layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart) G (k * 2 ^ lt + i) l := by
  have hD : p.logD - (p.logD - lt) = lt := by omega
  intro i hi l
  have e := runLayersSub_view p.logD p.logD p.deepStart (p.logD - lt) k 0 (fun _ ↦ 0) id
    (fun _ ↦ pow_pos' 0) (by omega) (by unfold Plan.logSub at hlt; omega) hds buf src G
    (fun i hi l ↦ by
      rw [hD] at hi
      simp only [view, hD, Nat.pow_zero, Nat.mul_one, Nat.add_zero, id]
      exact hin i hi l) i (by rw [hD]; exact hi) l
  simpa only [view, hD, Nat.pow_zero, Nat.mul_one, Nat.add_zero, id] using e

/-! ## Folds of block tasks -/

/-- **A run of tasks on blocks of `2^lt` rows.** Task `k` changes only block `k`'s rows; from a
state whose block `k` holds `f0`'s, it leaves block `k` holding `W` and hands the sink (if `sink`)
block `k` of `C`. Then a run of distinct tasks from a state whose blocks hold `f0` leaves their
blocks holding `W`, every other row, and hands over their blocks of `C`, in order. -/
theorem blockTasks_fold (task : Nat → DeepState → DeepState) (lt : Nat) (sink : Bool) (f0 W C : Buf)
    (hout : ∀ k s q l, q / 2 ^ lt ≠ k → (task k s).1 q l = s.1 q l)
    (hin : ∀ k s, (∀ q l, q / 2 ^ lt = k → s.1 q l = f0 q l) →
      (∀ q l, q / 2 ^ lt = k → (task k s).1 q l = W q l) ∧
      ∃ out : Buf, (task k s).2.2 = s.2.2 ++ (if sink then [(k * 2 ^ lt, out)] else []) ∧
        ∀ i < 2 ^ lt, ∀ l, out i l = C (k * 2 ^ lt + i) l) :
    ∀ (ks : List Nat) (s : DeepState), ks.Nodup → (∀ q l, q / 2 ^ lt ∈ ks → s.1 q l = f0 q l) →
      let s' := ks.foldl (fun s k ↦ task k s) s
      (∀ q l, q / 2 ^ lt ∈ ks → s'.1 q l = W q l) ∧ (∀ q l, q / 2 ^ lt ∉ ks → s'.1 q l = s.1 q l) ∧
      ∃ outs : Sunk, s'.2.2 = s.2.2 ++ outs ∧
        outs.map (·.1) = (if sink then ks.map (· * 2 ^ lt) else []) ∧
        ∀ e ∈ outs, ∀ i < 2 ^ lt, ∀ l, e.2 i l = C (e.1 + i) l
  | [], s, _, _ => ⟨by simp, fun _ _ _ ↦ rfl, [], by simp, by cases sink <;> simp, by simp⟩
  | k :: ks, s, hnd, hs => by
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨hw, out, hsk, hgood⟩ := hin k s fun q l hq ↦ hs q l (hq ▸ List.mem_cons_self)
    have hs' : ∀ q l, q / 2 ^ lt ∈ ks → (task k s).1 q l = f0 q l := fun q l hq ↦ by
      rw [hout k s q l fun h ↦ hnd'.1 (h ▸ hq)]; exact hs q l (List.mem_cons_of_mem _ hq)
    obtain ⟨ih1, ih2, outs, ho, hmap, hgood'⟩ := blockTasks_fold task lt sink f0 W C hout hin ks (task k s) hnd'.2 hs'
    simp only [List.foldl_cons]
    refine ⟨fun q l hq ↦ ?_, fun q l hq ↦ ?_, (if sink then [(k * 2 ^ lt, out)] else []) ++ outs, ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hq with hq | hq
      · rw [ih2 q l (hq ▸ hnd'.1)]; exact hw q l hq
      · exact ih1 q l hq
    · rw [ih2 q l fun h ↦ hq (List.mem_cons_of_mem _ h), hout k s q l fun h ↦ hq (h ▸ List.mem_cons_self)]
    · rw [ho, hsk, List.append_assoc]
    · cases sink <;> simp_all
    · intro e he
      rcases List.mem_append.1 he with he | he
      · cases sink <;> simp_all
      · exact hgood' e he

/-! ## `in_place` -/

/-- **`in_place` leaves each row the window holds as the layers from `deep_start` on the buffer it
found** (that buffer, deferred), and hands each task's sub-block of them to the sink, in order. -/
theorem deepInPlace_eq (p : Plan) (lt firstRow held : Nat) (sink defer : Bool) (hlt : p.logSub ≤ lt)
    (hltD : lt ≤ p.logD) (hds : p.deepStart ≤ p.logD) (hfirst : 2 ^ lt ∣ firstRow) (hheld : 2 ^ lt ∣ held)
    (st : DeepState) :
    let C := layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart) st.1
    let s' := deepInPlace (AdditiveNtt.standard p.logD) p lt firstRow held sink defer st
    (∀ q l, firstRow ≤ q → q < firstRow + held → s'.1 q l = if defer then st.1 q l else C q l) ∧
    ∃ outs : Sunk, s'.2.2 = st.2.2 ++ outs ∧
      outs.map (·.1) = (if sink then (List.range (held / 2 ^ lt)).map fun k ↦ firstRow + k * 2 ^ lt else []) ∧
      ∀ e ∈ outs, ∀ i < 2 ^ lt, ∀ l, e.2 i l = C (e.1 + i) l := by
  intro C s'
  obtain ⟨a, rfl⟩ := hfirst
  obtain ⟨c, rfl⟩ := hheld
  have hpos := pow_pos' lt
  have ha : 2 ^ lt * a / 2 ^ lt = a := Nat.mul_div_cancel_left _ hpos
  have hc : 2 ^ lt * c / 2 ^ lt = c := Nat.mul_div_cancel_left _ hpos
  -- the layers from `deep_start` at a row read only its task's sub-block
  have hC : ∀ (g : Buf) (k : Nat), (∀ q l, q / 2 ^ lt = k → g q l = st.1 q l) →
      ∀ i < 2 ^ lt, ∀ l, layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart
        (p.logD - p.deepStart) g (k * 2 ^ lt + i) l = C (k * 2 ^ lt + i) l := by
    intro g k hg i hi l
    refine layers_congr _ _ _ _ g st.1 _ l (by omega) fun q hq ↦ hg q l ?_
    have := (SameBlock.mono (a := lt - (p.logD - p.deepStart)) hq)
    rw [show p.logD - p.deepStart + (lt - (p.logD - p.deepStart)) = lt by unfold Plan.logSub at hlt; omega]
      at this
    unfold SameBlock at this; rw [this, (block_row lt k i hi).1]
  have key := blockTasks_fold (deepInPlaceTask (AdditiveNtt.standard p.logD) p lt sink defer) lt sink st.1
    (if defer then st.1 else C) C
    (fun k s q l hq ↦ by
      unfold deepInPlaceTask
      split_ifs <;> simp [drain_block, hq])
    (fun k s hs ↦ by
      have hin : ∀ i < 2 ^ lt, ∀ l, gather s.1 (k * 2 ^ lt) 1 i l = s.1 (k * 2 ^ lt + i) l := by
        intro i _ l; simp [gather]
      have hb := fun (buf : Buf) (src : Option Buf)
          (h : ∀ i < 2 ^ lt, ∀ l, src.getD buf i l = s.1 (k * 2 ^ lt + i) l) ↦
        deep_block p lt hlt hltD hds buf src k s.1 h
      have hsC : ∀ i < 2 ^ lt, ∀ l, layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart
          (p.logD - p.deepStart) s.1 (k * 2 ^ lt + i) l = C (k * 2 ^ lt + i) l := hC s.1 k hs
      cases defer with
      | true =>
        refine ⟨fun q l hq ↦ by simp only [deepInPlaceTask, ↓reduceIte]; exact hs q l hq,
          runLayersSub (AdditiveNtt.standard p.logD) s.2.1 (some (gather s.1 (k * 2 ^ lt) 1)) p.logD
            p.deepStart (p.logD - lt) k none,
          by simp only [deepInPlaceTask, ↓reduceIte]; cases sink <;> simp, fun i hi l ↦ ?_⟩
        rw [hb s.2.1 (some (gather s.1 (k * 2 ^ lt) 1)) hin i hi l, hsC i hi l]
      | false =>
        refine ⟨fun q l hq ↦ ?_, runLayersSub (AdditiveNtt.standard p.logD) (gather s.1 (k * 2 ^ lt) 1)
          none p.logD p.deepStart (p.logD - lt) k none,
          by simp only [deepInPlaceTask, Bool.false_eq_true, ↓reduceIte]; cases sink <;> simp,
          fun i hi l ↦ ?_⟩
        · obtain ⟨hd', hi'⟩ : q = k * 2 ^ lt + q % 2 ^ lt ∧ q % 2 ^ lt < 2 ^ lt :=
            ⟨by rw [← hq]; exact (Nat.div_add_mod' q _).symm, Nat.mod_lt _ hpos⟩
          simp only [deepInPlaceTask, Bool.false_eq_true, ↓reduceIte, drain_block, hq]
          rw [hb (gather s.1 (k * 2 ^ lt) 1) none hin _ hi', hsC _ hi', ← hd']
        · rw [hb (gather s.1 (k * 2 ^ lt) 1) none hin i hi l, hsC i hi l])
    ((List.range c).map (a + ·)) st ((List.nodup_range).map fun _ _ h ↦ by omega) (fun _ _ _ ↦ rfl)
  have hfold : s' = ((List.range c).map (a + ·)).foldl
      (fun s k ↦ deepInPlaceTask (AdditiveNtt.standard p.logD) p lt sink defer k s) st := by
    simp only [s', deepInPlace, ha, hc, List.foldl_map]
  rw [hfold]
  obtain ⟨k1, _, outs, ho, hmap, hgood⟩ := key
  refine ⟨fun q l h1 h2 ↦ ?_, outs, ho, ?_, hgood⟩
  · rw [k1 q l ?_]
    · cases defer <;> rfl
    simp only [List.mem_map, List.mem_range]
    have : q / 2 ^ lt < a + c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_add] ; exact h2)
    have : a ≤ q / 2 ^ lt := (Nat.le_div_iff_mul_le hpos).2 (by rw [Nat.mul_comm]; exact h1)
    exact ⟨q / 2 ^ lt - a, by omega, by omega⟩
  · rw [hmap]
    cases sink
    · rfl
    · simp only [↓reduceIte, List.map_map]
      rw [hc]
      refine List.map_congr_left fun k _ ↦ ?_
      simp only [Function.comp]; ring

/-! ## `with_message` -/

/-- Row `i` of block `k` of `2^lt` rows, within a block of `2^m ≥ 2^lt` rows. -/
theorem mod_pow_add (k i lt m : Nat) (hm : lt ≤ m) (hi : i < 2 ^ lt) :
    (k * 2 ^ lt + i) % 2 ^ m = k * 2 ^ lt % 2 ^ m + i := by
  obtain ⟨a, b, hb, rfl⟩ := exists_block k (2 ^ (m - lt)) (pow_pos' _)
  have hm' : 2 ^ (m - lt) * 2 ^ lt = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have e1 : (a * 2 ^ (m - lt) + b) * 2 ^ lt + i = a * 2 ^ m + (b * 2 ^ lt + i) := by rw [← hm']; ring
  have e2 : (a * 2 ^ (m - lt) + b) * 2 ^ lt = a * 2 ^ m + (b * 2 ^ lt + 0) := by rw [← hm']; ring
  have l1 : b * 2 ^ lt + i < 2 ^ m := by rw [← hm']; exact mul_add_lt hb hi
  have l2 : b * 2 ^ lt + 0 < 2 ^ m := by rw [← hm']; exact mul_add_lt hb (pow_pos' _)
  rw [e1, e2, (div_mod_of_lt l1).2, (div_mod_of_lt l2).2, Nat.add_zero]

/-- **`with_message` leaves each row of the domain (if it writes them out) as the layers from
`deep_start` on the message's replicas**, and hands each task's sub-block of them to the sink, in
order, for every chunking of its tasks. -/
theorem deepWithMessage_eq (p : Plan) (lt : Nat) (msg : Buf) (logMsg : Nat) (out sink : Bool)
    (hlt : p.logSub ≤ lt) (hltD : lt ≤ p.logD) (hds : p.deepStart ≤ p.logD) (cs : List (Nat × Nat))
    (hcs : IsChunking (2 ^ (p.logD - lt)) cs) (st : DeepState) :
    let C := layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart)
      fun q l ↦ msg (q % 2 ^ logMsg) l
    let s' := deepWithMessage (AdditiveNtt.standard p.logD) p lt msg logMsg out sink cs st
    (∀ q l, q < 2 ^ p.logD → s'.1 q l = if out then C q l else st.1 q l) ∧
    ∃ outs : Sunk, s'.2.2 = st.2.2 ++ outs ∧
      outs.map (·.1) = (if sink then (List.range (2 ^ (p.logD - lt))).map (· * 2 ^ lt) else []) ∧
      ∀ e ∈ outs, ∀ i < 2 ^ lt, ∀ l, e.2 i l = C (e.1 + i) l := by
  intro C s'
  have hpos := pow_pos' lt
  have hin : ∀ (k : Nat) (s : DeepState), ∀ i < 2 ^ lt, ∀ l,
      (if lt ≤ logMsg then some (gather msg (k * 2 ^ lt % 2 ^ logMsg) 1) else none).getD
        (if lt ≤ logMsg then s.2.1 else fun i l ↦ msg (i % 2 ^ logMsg) l) i l =
      msg ((k * 2 ^ lt + i) % 2 ^ logMsg) l := by
    intro k s i hi l
    split_ifs with h
    · simp only [Option.getD_some, gather, Nat.mul_one]
      rw [mod_pow_add k i lt logMsg h hi]
    · simp only [Option.getD_none]
      congr 1
      rw [show k * 2 ^ lt + i = i + k * 2 ^ (lt - logMsg) * 2 ^ logMsg by
        rw [Nat.mul_assoc, ← Nat.pow_add, show lt - logMsg + logMsg = lt by omega]; ring,
        Nat.add_mul_mod_self_right]
  have key := blockTasks_fold (deepMsgTask (AdditiveNtt.standard p.logD) p lt msg logMsg out sink) lt sink
    st.1 (fun q l ↦ if out then C q l else st.1 q l) C
    (fun k s q l hq ↦ by
      unfold deepMsgTask
      cases out <;> simp [drain_block, hq])
    (fun k s hs ↦ by
      have hb := deep_block p lt hlt hltD hds _ _ k (fun q l ↦ msg (q % 2 ^ logMsg) l) (hin k s)
      refine ⟨fun q l hq ↦ ?_, _, by simp only [deepMsgTask]; cases sink <;> simp, hb⟩
      obtain ⟨hd', hi'⟩ : q = k * 2 ^ lt + q % 2 ^ lt ∧ q % 2 ^ lt < 2 ^ lt :=
        ⟨by rw [← hq]; exact (Nat.div_add_mod' q _).symm, Nat.mod_lt _ hpos⟩
      cases out
      · simp only [deepMsgTask, Bool.false_eq_true, ↓reduceIte]; exact hs q l hq
      · simp only [deepMsgTask, ↓reduceIte, drain_block, hq]
        rw [hb _ hi', ← hd'])
    (List.range (2 ^ (p.logD - lt))) st List.nodup_range (fun _ _ _ ↦ rfl)
  have hfold : s' = (List.range (2 ^ (p.logD - lt))).foldl
      (fun s k ↦ deepMsgTask (AdditiveNtt.standard p.logD) p lt msg logMsg out sink k s) st :=
    forEachChunk_eq _ cs hcs _ st
  rw [hfold]
  obtain ⟨k1, _, outs, ho, hmap, hgood⟩ := key
  refine ⟨fun q l hq ↦ k1 q l ?_, outs, ho, hmap, hgood⟩
  rw [List.mem_range]
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, show lt + (p.logD - lt) = p.logD by omega]; exact hq

/-! ## `hand_over` -/

/-- **`hand_over` hands each block of the window's rows over once, in order.** -/
theorem handOver_spec (f : Buf) (firstRow held lr : Nat) :
    (handOver f firstRow held lr).map (·.1) = (List.range (held / 2 ^ lr)).map (fun i ↦ firstRow + i * 2 ^ lr) ∧
      ∀ e ∈ handOver f firstRow held lr, ∀ i l, e.2 i l = f (e.1 + i) l := by
  refine ⟨by simp [handOver], fun e he i l ↦ ?_⟩
  simp only [handOver, List.mem_map] at he
  obtain ⟨_, _, rfl⟩ := he
  simp [gather]

end ProverAsm.Model.Ntt

end
