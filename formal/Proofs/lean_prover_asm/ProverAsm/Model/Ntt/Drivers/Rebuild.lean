module

public import ProverAsm.Model.Ntt.Drivers.Openings

/-!
# The rows of a codeword that was never kept

`AdditiveNttF64::rows` of a `Codeword::Nothing` (`crates/prover/pcs/src/ntt/openings.rs`): the encode
ran one gathered pass over its lane-major message, so the queried sub-blocks are rebuilt from the
message (`Rebuild`), then finish their deep layers as for a codeword kept before them.

`Rebuild::new` groups the queried sub-blocks `subs` by their coset (`rebuildCosets`), and
`Rebuild::run` (`rebuildRun`), for each batch `t` of `8` residues (`parallel::for_each_chunk`) and
each octet `o` of lanes, fills the stage (`stageFill`) and transforms it once per coset, only the
group rows of the queried sub-blocks (`run_layers` with `live`), writing group row `i` into row
`8t + s` of its sub-block in `built`, rows `pos·2^log_sub + r`. The site's disjointness obligation:
task `t` writes only rows `8t, …, 8t + 7` of each sub-block.

Every write stores a value that does not depend on what the buffers held (`foldl_cover`), so each
row of `built` is the gathered pass's, and `rowsNothing_eq`: the rows read back are the codeword's.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- The plan's one gathered pass, from layer `start`, its groups `2^log_sub` rows apart. -/
def rebuildGp (p : Plan) : Gathered :=
  ⟨p.logD, p.start, p.deepStart - p.start, p.numNtts, 0, 2 ^ (p.logD - p.start)⟩

/-- `Rebuild::new`'s cosets: the queried sub-blocks by coset, each its coset and its pairs (place in
`subs`, group row). -/
def rebuildCosets (g : Nat) (subs : List Nat) : List (Nat × List (Nat × Nat)) :=
  (blockRuns (fun x : Nat × Nat ↦ x.1 / 2 ^ g) subs.zipIdx).map fun run ↦
    (runKey (fun x : Nat × Nat ↦ x.1 / 2 ^ g) run, run.map fun x ↦ (x.2, x.1 % 2 ^ g))

/-- A coset's write of group row `x.2` of `out`, batch `t`, octet `o`, into sub-block `x.1` of
`built`: lane `8o + k` of row `8t + s` from lane `8s + k`. -/
def rebuildWrite (ls : Nat) (out : Buf) (t o : Nat) (built : Buf) (x : Nat × Nat) : Buf := fun c l ↦
  if c / 2 ^ ls = x.1 ∧ c % 2 ^ ls / 8 = t ∧ l / 8 = o then out x.2 (c % 2 ^ ls % 8 * 8 + l % 8)
  else built c l

/-- One coset of a task: its transform in scratch, then its rows written out. -/
def rebuildCoset (p : Plan) (stage : Buf) (t o : Nat) (st : Buf × Buf) (cs : Nat × List (Nat × Nat)) :
    Buf × Buf :=
  let out := runLayersSub (AdditiveNtt.standard p.logD) st.2 (some stage) p.deepStart p.start p.start cs.1
    (some (cs.2.map (·.2)))
  (cs.2.foldl (rebuildWrite p.logSub out t o) st.1, out)

/-- `Rebuild::run` over the chunks `chunks` of the batches: the state `(built, scratch)`. -/
def rebuildRun (p : Plan) (msg : Array K) (n : Nat) (subs : List Nat) (chunks : List (Nat × Nat))
    (st : Buf × Buf) : Buf × Buf :=
  let cosets := rebuildCosets (p.deepStart - p.start) subs
  forEachChunk chunks (fun lo hi st ↦ (List.range' lo (hi - lo)).foldl (fun st t ↦
    (List.range (p.numNtts / 8)).foldl (fun st o ↦
      cosets.foldl (rebuildCoset p (stageFill (rebuildGp p) msg n t o) t o) st) st) st) st

/-- `rows` of a `Codeword::Nothing`: the queried sub-blocks rebuilt from the message, then finished. -/
def rowsNothing (pool : Pool) (p : Plan) (msg : Array K) (n : Nat) (positions : List Nat)
    (init scratch : Buf) (scratchF : Nat → Buf) : List Row :=
  let subs := dedupConsec (positions.map (· / 2 ^ p.logSub))
  let built := (rebuildRun p msg n subs (pool.chunks (2 ^ p.logSub / 8)) (init, scratch)).1
  finishedRows p positions (fun i _ r l ↦ built (i * 2 ^ p.logSub + r) l) scratchF

/-! ## Writes of values independent of the state -/

/-- **Steps that each store the target on their cells**, whatever the state, and leave the other
cells: a cell some step covers ends holding the target. -/
theorem foldl_cover {σ ι : Type} (get : σ → Buf) (task : ι → σ → σ) (S : ι → Nat → Nat → Prop) (T : Buf)
    (hout : ∀ k s c l, ¬ S k c l → get (task k s) c l = get s c l) :
    ∀ (ks : List ι), (∀ k ∈ ks, ∀ s c l, S k c l → get (task k s) c l = T c l) →
      ∀ (s : σ) (c l : Nat), (∃ k ∈ ks, S k c l) → get (ks.foldl (fun s k ↦ task k s) s) c l = T c l
  | [], _, _, _, _, ⟨_, hk, _⟩ => absurd hk List.not_mem_nil
  | k :: ks, hin, s, c, l, h => by
    rw [List.foldl_cons]
    have hin' : ∀ k' ∈ ks, ∀ s c l, S k' c l → get (task k' s) c l = T c l :=
      fun k' hk' ↦ hin k' (List.mem_cons_of_mem _ hk')
    by_cases hr : ∃ k' ∈ ks, S k' c l
    · exact foldl_cover get task S T hout ks hin' _ c l hr
    · rw [foldl_out get task S hout ks _ c l fun k' hk' hs ↦ hr ⟨k', hk', hs⟩]
      obtain ⟨k', hk', hs⟩ := h
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact hin k' List.mem_cons_self s c l hs
      · exact absurd ⟨k', hk', hs⟩ hr

/-! ## The cosets -/

theorem rebuildCosets_pair (g : Nat) (subs : List Nat) :
    ∀ cs ∈ rebuildCosets g subs, ∀ x ∈ cs.2, subs[x.1]? = some (cs.1 * 2 ^ g + x.2) ∧ x.2 < 2 ^ g := by
  intro cs hcs x hx
  simp only [rebuildCosets, List.mem_map] at hcs
  obtain ⟨run, hrun, rfl⟩ := hcs
  simp only [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyz : y ∈ subs.zipIdx :=
    flatten_blockRuns (fun x : Nat × Nat ↦ x.1 / 2 ^ g) subs.zipIdx ▸ List.mem_flatten_of_mem hrun hy
  have hk := key_of_mem_blockRuns _ _ run hrun y hy
  refine ⟨?_, Nat.mod_lt _ (pow_pos' g)⟩
  show subs[y.2]? = some (runKey (fun x : Nat × Nat ↦ x.1 / 2 ^ g) run * 2 ^ g + y.1 % 2 ^ g)
  rw [List.mk_mem_zipIdx_iff_getElem?.1 hyz, ← hk, Nat.div_add_mod']

theorem rebuildCosets_cover (g : Nat) (subs : List Nat) (pos : Nat) (hpos : pos < subs.length) :
    ∃ cs ∈ rebuildCosets g subs, ∃ x ∈ cs.2, x.1 = pos := by
  have hz : (subs[pos], pos) ∈ subs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hpos])
  rw [← flatten_blockRuns (fun x : Nat × Nat ↦ x.1 / 2 ^ g) subs.zipIdx, List.mem_flatten] at hz
  obtain ⟨run, hrun, hx⟩ := hz
  exact ⟨_, List.mem_map_of_mem hrun, _, List.mem_map_of_mem hx, rfl⟩

/-! ## The rebuild is the gathered pass -/

section

variable (p : Plan) (msg : Array K) (n : Nat)

/-- The gathered pass's state on the domain: the layers `start, …, deep_start - 1` on the message's
replicas. -/
def rebuildG : Buf :=
  layers (AdditiveNtt.standard p.logD).twiddle p.logD p.start (p.deepStart - p.start)
    fun q l ↦ laneWord msg n (2 ^ (p.logD - p.start)) p.numNtts (q % 2 ^ (p.logD - p.start)) l

/-- What `built`'s row `pos·2^log_sub + r` holds: row `r` of sub-block `subs[pos]` of the gathered
pass's state. -/
def rebuildT (subs : List Nat) : Buf := fun c l ↦
  rebuildG p msg n ((subs.getD (c / 2 ^ p.logSub) 0) * 2 ^ p.logSub + c % 2 ^ p.logSub) l

end

/-- **A coset's transform holds the gathered pass's rows** on its live group rows. -/
theorem rebuildOut_eq (p : Plan) (hds : p.deepStart ≤ p.logD) (hs : p.start ≤ p.deepStart)
    (h8 : 3 ≤ p.logSub) (msg : Array K) (n : Nat) (scr : Buf) (coset t o : Nat) (ht : t < 2 ^ p.logSub / 8)
    (live : List Nat) (hlive : ∀ i ∈ live, i < 2 ^ (p.deepStart - p.start)) (i : Nat) (hi : i ∈ live) (j : Nat) :
    runLayersSub (AdditiveNtt.standard p.logD) scr (some (stageFill (rebuildGp p) msg n t o)) p.deepStart
        p.start p.start coset (some live) i j =
      rebuildG p msg n (coset * 2 ^ (p.logD - p.start) + (8 * t + j / 8 % 8) + i * 2 ^ p.logSub) (8 * o + j % 8) := by
  set gp := rebuildGp p
  have hstep : gp.step = 2 ^ p.logSub := by
    simp only [gp, rebuildGp, Gathered.step, Gathered.logStep, Plan.logSub]; congr 1; omega
  have hlg : gp.layer + gp.g ≤ gp.D := by simp only [gp, rebuildGp]; omega
  have h8' : 2 ^ 3 ∣ 2 ^ p.logSub := Nat.pow_dvd_pow 2 h8
  have hr : ∀ j, 8 * t + j / 8 % 8 < gp.step := fun j ↦ by
    have := Nat.mod_lt (j / 8) (show 0 < 8 by omega); rw [hstep]; omega
  have e := runLayersSub_live p.logD p.deepStart p.start p.start coset p.logSub (fun j ↦ 8 * t + j / 8 % 8)
    (fun j ↦ 8 * o + j % 8) (fun j ↦ by rw [← hstep]; exact hr j) (by unfold Plan.logSub; omega) le_rfl hs scr
    (some (stageFill gp msg n t o))
    (fun q l ↦ laneWord msg n (2 ^ (p.logD - p.start)) p.numNtts (q % 2 ^ (p.logD - p.start)) l) live
    (fun q l hq ↦ by
      have hq' : q < 2 ^ gp.g := by
        show q < 2 ^ (p.deepStart - p.start)
        simp only [liveBlock, List.any_eq_true, beq_iff_eq] at hq
        obtain ⟨x, hx, hxq⟩ := hq
        have hx' := hlive x hx
        rw [Nat.div_eq_of_lt hx'] at hxq
        exact (Nat.div_eq_zero_iff_lt (pow_pos' _)).1 hxq.symm
      simp only [Option.getD_some, stageFill, view]
      have hg := gp.group_row hlg coset _ q (hr l) hq'
      rw [hstep] at hg
      have hB : gp.B = 2 ^ (p.logD - p.start) := rfl
      rw [hB] at hg
      rw [hB, hstep, hg.2.2.1]
      rfl)
    i hi j
  rw [e]
  rfl

/-- The cells a coset's writes cover in a task: rows `8t, …, 8t + 7` of its sub-blocks, lanes
`8o, …, 8o + 7`. -/
def CosetCells (ls t o : Nat) (cs : Nat × List (Nat × Nat)) (c l : Nat) : Prop :=
  ∃ x ∈ cs.2, c / 2 ^ ls = x.1 ∧ c % 2 ^ ls / 8 = t ∧ l / 8 = o

/-- **A coset's step stores the rebuilt rows on its cells**, whatever the state, and leaves the
other cells. -/
theorem rebuildCoset_spec (p : Plan) (hds : p.deepStart ≤ p.logD) (hs : p.start ≤ p.deepStart)
    (h8 : 3 ≤ p.logSub) (msg : Array K) (n : Nat) (subs : List Nat) (t o : Nat)
    (cs : Nat × List (Nat × Nat)) (hcs : cs ∈ rebuildCosets (p.deepStart - p.start) subs) (st : Buf × Buf)
    (c l : Nat) :
    (CosetCells p.logSub t o cs c l → (rebuildCoset p (stageFill (rebuildGp p) msg n t o) t o st cs).1 c l =
      rebuildT p msg n subs c l) ∧
    (¬ CosetCells p.logSub t o cs c l → (rebuildCoset p (stageFill (rebuildGp p) msg n t o) t o st cs).1 c l =
      st.1 c l) := by
  have hpair := rebuildCosets_pair _ subs cs hcs
  set out := runLayersSub (AdditiveNtt.standard p.logD) st.2 (some (stageFill (rebuildGp p) msg n t o))
    p.deepStart p.start p.start cs.1 (some (cs.2.map (·.2)))
  have hout : ∀ x b c' l', ¬ (c' / 2 ^ p.logSub = x.1 ∧ c' % 2 ^ p.logSub / 8 = t ∧ l' / 8 = o) →
      id (rebuildWrite p.logSub out t o b x) c' l' = id b c' l' := fun x b c' l' hn ↦ by
    simp only [id, rebuildWrite]; rw [ite_eq_right hn]
  refine ⟨fun hc ↦ ?_, fun hn ↦ ?_⟩
  · refine foldl_cover id (fun x b ↦ rebuildWrite p.logSub out t o b x)
      (fun x c' l' ↦ c' / 2 ^ p.logSub = x.1 ∧ c' % 2 ^ p.logSub / 8 = t ∧ l' / 8 = o) _ hout cs.2 ?_ st.1 c l hc
    intro x hx b c' l' ⟨h1, h2, h3⟩
    simp only [id, rebuildWrite]
    rw [ite_eq_left ⟨h1, h2, h3⟩]
    obtain ⟨hsub, hxg⟩ := hpair x hx
    have h8' : 2 ^ 3 ∣ 2 ^ p.logSub := Nat.pow_dvd_pow 2 h8
    have hcm := Nat.mod_lt c' (pow_pos' p.logSub)
    have ht : t < 2 ^ p.logSub / 8 := by
      rw [← h2]; exact Nat.div_lt_div_of_lt_of_dvd h8' hcm
    have e := rebuildOut_eq p hds hs h8 msg n st.2 cs.1 t o ht (cs.2.map (·.2))
      (fun i hi ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
        exact (hpair y hy).2) x.2 (List.mem_map_of_mem hx) (c' % 2 ^ p.logSub % 8 * 8 + l' % 8)
    show runLayersSub _ _ _ _ _ _ _ _ _ _ = _
    rw [e]
    have hj1 : (c' % 2 ^ p.logSub % 8 * 8 + l' % 8) / 8 % 8 = c' % 2 ^ p.logSub % 8 := by omega
    have hj2 : (c' % 2 ^ p.logSub % 8 * 8 + l' % 8) % 8 = l' % 8 := by omega
    have hgs : subs.getD (c' / 2 ^ p.logSub) 0 = cs.1 * 2 ^ (p.deepStart - p.start) + x.2 := by
      rw [h1, List.getD_eq_getElem?_getD, hsub, Option.getD_some]
    have hB : 2 ^ (p.logD - p.start) = 2 ^ (p.deepStart - p.start) * 2 ^ p.logSub := by
      rw [← Nat.pow_add]; unfold Plan.logSub; congr 1; omega
    simp only [rebuildT]
    rw [hj1, hj2, hgs, hB, show 8 * t + c' % 2 ^ p.logSub % 8 = c' % 2 ^ p.logSub by omega,
      show 8 * o + l' % 8 = l' by omega]
    congr 1
    ring
  · exact foldl_out id (fun x b ↦ rebuildWrite p.logSub out t o b x)
      (fun x c' l' ↦ c' / 2 ^ p.logSub = x.1 ∧ c' % 2 ^ p.logSub / 8 = t ∧ l' / 8 = o) hout cs.2 st.1 c l
      fun x hx hc ↦ hn ⟨x, hx, hc⟩

theorem rebuildCoset_out (p : Plan) (stage : Buf) (t o : Nat) (cs : Nat × List (Nat × Nat)) (st : Buf × Buf)
    (c l : Nat) (hn : ¬ CosetCells p.logSub t o cs c l) : (rebuildCoset p stage t o st cs).1 c l = st.1 c l :=
  foldl_out id (fun x b ↦ rebuildWrite p.logSub _ t o b x)
    (fun x c' l' ↦ c' / 2 ^ p.logSub = x.1 ∧ c' % 2 ^ p.logSub / 8 = t ∧ l' / 8 = o)
    (fun x b c' l' hn ↦ by simp only [id, rebuildWrite]; rw [ite_eq_right hn]) cs.2 st.1 c l
    fun x hx hc ↦ hn ⟨x, hx, hc⟩

/-- **`Rebuild::run` leaves each queried sub-block holding the gathered pass's rows**, for every
chunking of its batches. -/
theorem rebuildRun_eq (p : Plan) (hds : p.deepStart ≤ p.logD) (hs : p.start ≤ p.deepStart)
    (h8 : 3 ≤ p.logSub) (hn8 : p.numNtts % 8 = 0) (msg : Array K) (n : Nat) (subs : List Nat)
    (chunks : List (Nat × Nat)) (hcs : IsChunking (2 ^ p.logSub / 8) chunks) (st : Buf × Buf) (c l : Nat)
    (hc : c / 2 ^ p.logSub < subs.length) (hl : l < p.numNtts) :
    (rebuildRun p msg n subs chunks st).1 c l = rebuildT p msg n subs c l := by
  set cosets := rebuildCosets (p.deepStart - p.start) subs
  set W := (List.range (2 ^ p.logSub / 8)).flatMap fun t ↦ (List.range (p.numNtts / 8)).flatMap fun o ↦
    cosets.map fun cs ↦ (t, o, cs)
  have hfold : rebuildRun p msg n subs chunks st =
      W.foldl (fun s k ↦ rebuildCoset p (stageFill (rebuildGp p) msg n k.1 k.2.1) k.1 k.2.1 s k.2.2) st := by
    unfold rebuildRun
    rw [forEachChunk_eq _ chunks hcs]
    simp only [W, List.foldl_flatMap, List.foldl_map]
    rfl
  rw [hfold]
  refine foldl_cover Prod.fst _ (fun k c l ↦ CosetCells p.logSub k.1 k.2.1 k.2.2 c l) _
    (fun k s c l hn ↦ rebuildCoset_out p _ _ _ _ s c l hn) W ?_ st c l ?_
  · intro k hk s c l hc'
    simp only [W, List.mem_flatMap, List.mem_map, List.mem_range] at hk
    obtain ⟨t, -, o, -, cs, hcs', rfl⟩ := hk
    exact (rebuildCoset_spec p hds hs h8 msg n subs t o cs hcs' s c l).1 hc'
  · obtain ⟨cs, hcs', x, hx, hxe⟩ := rebuildCosets_cover (p.deepStart - p.start) subs _ hc
    have h8' : 2 ^ 3 ∣ 2 ^ p.logSub := Nat.pow_dvd_pow 2 h8
    refine ⟨(c % 2 ^ p.logSub / 8, l / 8, cs), ?_, x, hx, hxe.symm, rfl, rfl⟩
    simp only [W, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, Nat.div_lt_div_of_lt_of_dvd h8' (Nat.mod_lt _ (pow_pos' _)), _, by omega, cs, hcs', rfl⟩

/-- **The rows read back from a codeword that was never kept are the codeword's**: the layers from
`deep_start` on the gathered pass's state, rebuilt from the lane-major message. -/
theorem rowsNothing_eq (pool : Pool) (p : Plan) (hds : p.deepStart ≤ p.logD) (hs : p.start ≤ p.deepStart)
    (h8 : 3 ≤ p.logSub) (hn8 : p.numNtts % 8 = 0) (msg : Array K) (n : Nat) (positions : List Nat)
    (hpos : ∀ q ∈ positions, q < 2 ^ p.logD) (init scratch : Buf) (scratchF : Nat → Buf) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < p.numNtts →
        row l = layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart)
          (rebuildG p msg n) q l)
      (rowsNothing pool p msg n positions init scratch scratchF) positions := by
  refine finishedRows_eq p hds positions hpos _ scratchF p.numNtts _ fun run i hrun r l hr hl ↦ ?_
  have hsubs : dedupConsec (positions.map (· / 2 ^ p.logSub)) =
      (blockRuns (· / 2 ^ p.logSub) positions).map (runKey (· / 2 ^ p.logSub)) :=
    (map_runKey_blockRuns _ positions).symm
  have hget := List.mk_mem_zipIdx_iff_getElem?.1 hrun
  have hi : i < (dedupConsec (positions.map (· / 2 ^ p.logSub))).length := by
    rw [hsubs, List.length_map]; exact (List.getElem?_eq_some_iff.1 hget).1
  have hd := div_mod_of_lt (a := i) hr
  show (rebuildRun p msg n _ _ (init, scratch)).1 (i * 2 ^ p.logSub + r) l = _
  rw [rebuildRun_eq p hds hs h8 hn8 msg n _ _ (pool.ok _) _ _ l (by rw [hd.1]; exact hi) hl]
  simp only [rebuildT]
  rw [hd.1, hd.2, hsubs, List.getD_eq_getElem?_getD, List.getElem?_map, hget]
  rfl

/-- **The rows read back from a lane-major encode kept as nothing are the codeword's**
(`encodeLaneMajor_eq` says such a codeword's plan rebuilds rows from the message). -/
theorem rowsNothing_codeword (pool : Pool) (κ R numNtts : Nat)
    (hreb : (Plan.new pool.threads (κ + R) numNtts R).rebuildsFromLanes = true) (msg : Array K) (n : Nat)
    (positions : List Nat) (hpos : ∀ q ∈ positions, q < 2 ^ (κ + R)) (init scratch : Buf)
    (scratchF : Nat → Buf) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts → row l = lanesCodeword κ R msg n numNtts q l)
      (rowsNothing pool (Plan.new pool.threads (κ + R) numNtts R) msg n positions init scratch scratchF)
      positions := by
  set p := Plan.new pool.threads (κ + R) numNtts R
  have h := hreb
  simp only [Plan.rebuildsFromLanes, Plan.readsLanes, Plan.singleGatheredPass, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hsd, hn8⟩, h3⟩, -, hg⟩ := h
  have hds : p.deepStart ≤ p.logD := Plan.deepStart_le _ _ _ _ (by
    have := Nat.min_le_left (p.deepStart - p.start) p.maxG; simp only [p, Plan.new] at h3 ⊢; omega)
  have h8 : 3 ≤ p.logSub := by
    unfold Plan.logSub; rw [Nat.min_eq_left hg] at h3; omega
  have e := rowsNothing_eq pool p hds hsd.le h8 hn8 msg n positions hpos init scratch scratchF
  refine e.imp fun row q h l hl ↦ ?_
  rw [h l hl]
  have hX : 2 ^ (p.logD - p.start) = 2 ^ κ := by
    show 2 ^ (κ + R - R) = 2 ^ κ; rw [Nat.add_sub_cancel]
  have := layers_add (AdditiveNtt.standard p.logD).twiddle p.logD (p.deepStart - p.start)
    (p.logD - p.deepStart) p.start fun q l ↦ laneWord msg n (2 ^ (p.logD - p.start)) p.numNtts
      (q % 2 ^ (p.logD - p.start)) l
  rw [show p.start + (p.deepStart - p.start) = p.deepStart by omega,
    show p.deepStart - p.start + (p.logD - p.deepStart) = p.logD - p.start by omega] at this
  simp only [rebuildG]
  rw [← this, hX]
  rfl

end ProverAsm.Model.Ntt

end
