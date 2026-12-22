module

public import ProverAsm.Runtime.Sites.Commit.Owned
public import ProverAsm.Model.Ntt.Layers
public import ProverAsm.Model.Merkle.Complete.Plan

/-!
# The NTT's dispatch sites (C4)

The nine dispatches of `crates/prover/pcs/src/ntt` in the pinned prover, at the model level
(`ProverAsm/Runtime/Sites-A-sites-c2c5.md`). A buffer is `ProverAsm.Model.Ntt`'s `Buf`, its rows
global (row `first_row + i` of a window is row `i` of its words).

- The layers keep a row's butterfly partner in the row's block and its residue: at layer `L`,
  `layerPass` pairs row `p` with the rows `bflyTop h p` and `bflyTop h p + h`, `h = 2^(log_d - L -
  1)`, which share `p`'s block of `2h` rows (`bflyTop_div`) and its residue modulo `h`
  (`bflyTop_mod`). So layers from `first` read a row's block of `2^k` rows, for `k ≥ log_d - first`
  (`partner_block`), and layers `layer .. layer + g` its residue modulo `2^(log_d - layer - g)`
  (`partner_residue`); `layers_readsKey` composes them.
- The deep pass (`DeepPass::in_place`, `chunks_mut` of `2^log_task` rows): a task owns its rows'
  block of `2^log_task` and runs layers `deep_start .. log_d` on it, which read only that block when
  `log_d - deep_start ≤ log_task` (`deepInPlace_deterministic`). The plan's `log_task` is at least
  that whatever the thread count (`logSub_le_logTask`, `plan.rs:93`, from `par_log`, `plan.rs:124`),
  so the deep pass is the deep layers for every pool size (`deepPass_deterministic`). With a separate
  message (`DeepPass::with_message`, `for_each_chunk`), a task writes its rows of the transformed
  replicas (`deepMessage_deterministic`).
- A gathered pass (`GatheredPass::run`, `for_each_chunk(step / batch)`): a task owns the residues
  `[t·batch, (t + 1)·batch)` modulo `step = 2^(log_d - layer - g)` of every block of the window, and
  runs layers `layer .. layer + g` on them, from the source (`gathered_deterministic`): the buffer
  (`ReadsKey.id`), a copy of the message (`Reads.const`), or the message in the window's first block
  (`inPlaceSrc_reads`).
- `source::replicate` (`for_each(chunks · replicas)`): task `t` copies chunk `t / replicas` of the
  message into replica `t % replicas`, skipping replica `0` in place (`replicate_deterministic`).
- `Rebuild::run` (`for_each_chunk(2^log_step / BATCH)`): a task writes the rows `[t·BATCH, (t +
  1)·BATCH)` of every queried sub-block, from the message (`rebuild_deterministic`).
- `stage::transpose_lane_major` (`chunks_mut` of `tile_rows` rows): a tile per task, from the
  message (`transposeLaneMajor_deterministic`). `openings::built_rows` (`chunks_mut(parts, 1)`, twice):
  a part per task (`builtRows_deterministic`).
- `AdditiveNttF64::hand_over` (`chunks_mut` of `2^log_handover_rows` rows, `plan.rs:98`) writes
  nothing: a task hands its rows to the sink. The Merkle builder's encodes never reach it
  (`ProverAsm.Model.Merkle.Plan.plan_blocks`); the other encode's sink does nothing.
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Ntt LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## A butterfly's partner rows -/

/-- The top row of `p`'s butterfly at a layer of halves of `h` rows: `layerPass`'s `top`. -/
def bflyTop (h p : Nat) : Nat := p / (2 * h) * (2 * h) + p % (2 * h) % h

theorem bflyTop_div {h : Nat} (hh : 0 < h) (p : Nat) :
    bflyTop h p / (2 * h) = p / (2 * h) ∧ (bflyTop h p + h) / (2 * h) = p / (2 * h) := by
  have hr := Nat.mod_lt (p % (2 * h)) hh
  have h2 : 0 < 2 * h := by omega
  unfold bflyTop
  generalize p / (2 * h) = b
  generalize p % (2 * h) % h = r at hr ⊢
  have e : b * (2 * h) + r + h = (r + h) + b * (2 * h) := by omega
  rw [e, Nat.add_comm (b * (2 * h)) r, Nat.add_mul_div_right _ _ h2, Nat.add_mul_div_right _ _ h2,
    Nat.div_eq_of_lt (by omega : r < 2 * h), Nat.div_eq_of_lt (by omega : r + h < 2 * h)]
  exact ⟨Nat.zero_add b, Nat.zero_add b⟩

theorem bflyTop_mod {h : Nat} (p : Nat) :
    bflyTop h p % h = p % h ∧ (bflyTop h p + h) % h = p % h := by
  have hp : p % h = p % (2 * h) % h := (Nat.mod_mod_of_dvd p (Nat.dvd_mul_left h 2)).symm
  have e : p / (2 * h) * (2 * h) = p / (2 * h) * 2 * h := by rw [Nat.mul_assoc]
  unfold bflyTop
  rw [hp, e]
  generalize p / (2 * h) * 2 = b
  generalize p % (2 * h) = r
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  · rw [Nat.add_mod_right, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

/-- `key` keeps a row's butterfly partners at layer `L`. -/
def Partner {κ : Type} (key : Nat → κ) (logD L : Nat) : Prop :=
  ∀ p, key (bflyTop (2 ^ (logD - L - 1)) p) = key p ∧
    key (bflyTop (2 ^ (logD - L - 1)) p + 2 ^ (logD - L - 1)) = key p

/-- Layer `L < log_d` keeps a row's block of `2^k` rows, for `k ≥ log_d - L`. -/
theorem partner_block {logD L k : Nat} (hL : L < logD) (hk : logD - L ≤ k) :
    Partner (fun p ↦ p / 2 ^ k) logD L := by
  intro p
  have e : 2 ^ k = 2 * 2 ^ (logD - L - 1) * 2 ^ (k - (logD - L)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  obtain ⟨d0, d1⟩ := bflyTop_div (Nat.two_pow_pos (logD - L - 1)) p
  refine ⟨?_, ?_⟩ <;> dsimp only <;> rw [e, ← Nat.div_div_eq_div_mul _ (2 * 2 ^ (logD - L - 1)),
    ← Nat.div_div_eq_div_mul p (2 * 2 ^ (logD - L - 1))]
  · rw [d0]
  · rw [d1]

/-- Layer `L` keeps a row's residue modulo `2^s`, for `s < log_d - L`. -/
theorem partner_residue {logD L s : Nat} (hs : s ≤ logD - L - 1) :
    Partner (fun p ↦ p % 2 ^ s) logD L := by
  intro p
  have hd : 2 ^ s ∣ 2 ^ (logD - L - 1) := Nat.pow_dvd_pow 2 hs
  obtain ⟨m0, m1⟩ := bflyTop_mod (h := 2 ^ (logD - L - 1)) p
  refine ⟨?_, ?_⟩ <;> dsimp only <;> rw [← Nat.mod_mod_of_dvd _ hd, ← Nat.mod_mod_of_dvd p hd]
  · rw [m0]
  · rw [m1]

theorem Partner.pair {κ κ' : Type} {key : Nat → κ} {key' : Nat → κ'} {logD L : Nat}
    (h : Partner key logD L) (h' : Partner key' logD L) :
    Partner (fun p ↦ (key p, key' p)) logD L :=
  fun p ↦ ⟨Prod.ext (h p).1 (h' p).1, Prod.ext (h p).2 (h' p).2⟩

/-- A layer reads, at a row, only the rows of the row's key, if the key keeps its partners. -/
theorem layerPass_readsKey {κ : Type} {key : Nat → κ} (tw : Nat → K) {logD L : Nat}
    (hk : Partner key logD L) : ReadsKey key (layerPass tw logD L) := by
  intro f f' p h
  have e0 := h _ (hk p).1
  have e1 := h _ (hk p).2
  unfold bflyTop at e0 e1
  funext l
  simp only [layerPass, e0, e1]

/-- **Layers read only a row's key**, if the key keeps the partners at each of them. -/
theorem layers_readsKey {κ : Type} (key : Nat → κ) (tw : Nat → Nat → K) (logD : Nat) :
    ∀ (count first : Nat), (∀ L, first ≤ L → L < first + count → Partner key logD L) →
      ReadsKey key (layers tw logD first count)
  | 0, _, _ => ReadsKey.id key
  | count + 1, first, h =>
    (layerPass_readsKey (tw first) (h first (Nat.le_refl _) (by omega))).comp
      (layers_readsKey key tw logD count (first + 1) fun L h1 h2 ↦ h L (by omega) (by omega))

/-! ## The deep pass -/

/-- The owner of row `p` in the deep pass: its block of `2^log_task` rows, less the window's first
task. -/
def deepOwn (logTask firstTask p : Nat) : Option Nat :=
  if firstTask ≤ p / 2 ^ logTask then some (p / 2 ^ logTask - firstTask) else none

theorem deepOwn_any {logTask firstTask n p : Nat} :
    (deepOwn logTask firstTask p).any (fun t ↦ decide (t < n)) = true ↔
      firstTask ≤ p / 2 ^ logTask ∧ p / 2 ^ logTask < firstTask + n := by
  unfold deepOwn
  by_cases h : firstTask ≤ p / 2 ^ logTask
  · simp only [h, ↓reduceIte, Option.any_some, decide_eq_true_eq, true_and]
    omega
  · simp [h]

/-- The deep layers read only a row's block of `2^log_task` rows, when `log_d - deep_start ≤
log_task`. -/
theorem deepLayers_reads (tw : Nat → Nat → K) {logD deepStart logTask : Nat}
    (hk : logD - deepStart ≤ logTask) (firstTask : Nat) :
    Reads (deepOwn logTask firstTask) (layers tw logD deepStart (logD - deepStart)) :=
  (layers_readsKey (fun p ↦ p / 2 ^ logTask) tw logD _ _ fun _ _ h2 ↦
    partner_block (by omega) (by omega)).reads fun p q h ↦ by
      unfold deepOwn
      rw [show q / 2 ^ logTask = p / 2 ^ logTask from h]

/-- **`DeepPass::in_place` is deterministic**: its `n` tasks of `2^log_task` rows, the window's from
task `first_task`, run the deep layers on their rows, which every tiling and order leaves as the
deep layers of the buffer, when `log_d - deep_start ≤ log_task`. -/
theorem deepInPlace_deterministic (tw : Nat → Nat → K) {logD deepStart logTask firstTask : Nat}
    (hk : logD - deepStart ≤ logTask) {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs)
    (hr : Reorder cs π) (f : Buf) :
    runClaims (loopEff (ownEff (deepOwn logTask firstTask)
        (layers tw logD deepStart (logD - deepStart)))) π f =
      fun p ↦ if firstTask ≤ p / 2 ^ logTask ∧ p / 2 ^ logTask < firstTask + n then
        layers tw logD deepStart (logD - deepStart) f p else f p := by
  rw [owned_deterministic (deepLayers_reads tw hk firstTask) ht hr]
  funext p
  by_cases h : firstTask ≤ p / 2 ^ logTask ∧ p / 2 ^ logTask < firstTask + n
  · rw [ite_eq_left (deepOwn_any.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (deepOwn_any.mp h')), ite_eq_right h]

open ProverAsm.Model.Merkle in
/-- **The deep task holds its sub-blocks, whatever the thread count**: `log_task ≥ log_sub`
(`Plan::log_task`), though `deep_start` and `log_task` both depend on `num_threads()` through
`par_log`. -/
theorem logSub_le_logTask (threads logD numNtts start : Nat) :
    logD - Plan.deepStart threads logD numNtts start ≤ Plan.logTask threads logD numNtts start :=
  Nat.le_max_left _ _

open ProverAsm.Model.Merkle in
/-- **The deep pass is the deep layers for every pool size**: with `threads` workers, the plan's
deep start and task size, every tiling and order of the window's tasks leave their rows as the deep
layers of the buffer. -/
theorem deepPass_deterministic (tw : Nat → Nat → K) (threads logD numNtts start firstTask : Nat)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (f : Buf) :
    runClaims (loopEff (ownEff (deepOwn (Plan.logTask threads logD numNtts start) firstTask)
        (layers tw logD (Plan.deepStart threads logD numNtts start)
          (logD - Plan.deepStart threads logD numNtts start)))) π f =
      fun p ↦ if firstTask ≤ p / 2 ^ Plan.logTask threads logD numNtts start ∧
          p / 2 ^ Plan.logTask threads logD numNtts start < firstTask + n then
        layers tw logD (Plan.deepStart threads logD numNtts start)
          (logD - Plan.deepStart threads logD numNtts start) f p
      else f p :=
  deepInPlace_deterministic tw (logSub_le_logTask threads logD numNtts start) ht hr f

/-- **`DeepPass::with_message` is deterministic**: task `t` writes its `2^log_task` rows of the deep
layers of the message's replicas (`msg`, `msg_rows` rows), built in scratch; every tiling and order of
its `n` tasks leaves them so. -/
theorem deepMessage_deterministic (tw : Nat → Nat → K) {logD deepStart logTask msgRows : Nat}
    (msg : Buf) {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π)
    (f : Buf) :
    runClaims (loopEff (ownEff (deepOwn logTask 0)
        fun _ ↦ layers tw logD deepStart (logD - deepStart) fun p ↦ msg (p % msgRows))) π f =
      fun p ↦ if p / 2 ^ logTask < n then
        layers tw logD deepStart (logD - deepStart) (fun p ↦ msg (p % msgRows)) p else f p := by
  rw [owned_deterministic (Reads.const _ _) ht hr]
  funext p
  have hc : (deepOwn logTask 0 p).any (fun t ↦ decide (t < n)) = true ↔ p / 2 ^ logTask < n := by
    rw [deepOwn_any]
    generalize p / 2 ^ logTask = x
    constructor <;> intro h <;> omega
  by_cases h : p / 2 ^ logTask < n
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hc.mp h')), ite_eq_right h]

/-! ## The gathered passes -/

/-- The owner of row `p` in a gathered pass: in the window's blocks of `2^block_log` rows (`n_blocks`
from `first_block`), its residue modulo `2^step_log` by batches of `batch`. -/
def gatheredOwn (blockLog stepLog batch firstBlock nBlocks p : Nat) : Option Nat :=
  if firstBlock ≤ p / 2 ^ blockLog ∧ p / 2 ^ blockLog < firstBlock + nBlocks then
    some (p % 2 ^ stepLog / batch)
  else none

theorem gatheredOwn_any {blockLog stepLog batch firstBlock nBlocks n p : Nat} :
    (gatheredOwn blockLog stepLog batch firstBlock nBlocks p).any (fun t ↦ decide (t < n)) = true ↔
      (firstBlock ≤ p / 2 ^ blockLog ∧ p / 2 ^ blockLog < firstBlock + nBlocks) ∧
        p % 2 ^ stepLog / batch < n := by
  unfold gatheredOwn
  by_cases h : firstBlock ≤ p / 2 ^ blockLog ∧ p / 2 ^ blockLog < firstBlock + nBlocks
  · simp [h]
  · simp [h]

/-- Layers `layer .. layer + g` read, at a row, only the rows of its block of layer `layer` and its
residue modulo `2^(log_d - layer - g)`: its own task's. -/
theorem gatheredLayers_reads (tw : Nat → Nat → K) {logD layer g : Nat} (hg : layer + g ≤ logD) :
    ReadsKey (fun p ↦ (p / 2 ^ (logD - layer), p % 2 ^ (logD - layer - g))) (layers tw logD layer g) :=
  layers_readsKey _ tw logD g layer fun _ h1 h2 ↦
    (partner_block (by omega) (by omega)).pair (partner_residue (by omega))

/-- The message in the window's first block (`Source::InPlace`) read at a row's offset in its block
is in the row's task. -/
theorem inPlaceSrc_reads {blockLog stepLog batch firstBlock nBlocks : Nat} (hs : stepLog ≤ blockLog) :
    Reads (gatheredOwn blockLog stepLog batch firstBlock nBlocks)
      fun (f : Buf) p ↦ f (firstBlock * 2 ^ blockLog + p % 2 ^ blockLog) := by
  intro v v' p hp h
  refine h _ (.inl ?_)
  have hB : 0 < 2 ^ blockLog := Nat.two_pow_pos _
  have hq : (firstBlock * 2 ^ blockLog + p % 2 ^ blockLog) / 2 ^ blockLog = firstBlock := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), Nat.zero_add]
  have hd : 2 ^ stepLog ∣ 2 ^ blockLog := Nat.pow_dvd_pow 2 hs
  have hr : (firstBlock * 2 ^ blockLog + p % 2 ^ blockLog) % 2 ^ stepLog = p % 2 ^ stepLog := by
    rw [← Nat.mod_mod_of_dvd _ hd, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod,
      Nat.mod_mod_of_dvd _ hd]
  unfold gatheredOwn at hp ⊢
  by_cases hw : firstBlock ≤ p / 2 ^ blockLog ∧ p / 2 ^ blockLog < firstBlock + nBlocks
  · have hw' : firstBlock ≤ firstBlock ∧ firstBlock < firstBlock + nBlocks := ⟨Nat.le_refl _, by omega⟩
    rw [hq, hr, ite_eq_left hw, ite_eq_left hw']
  · exact absurd (ite_eq_right hw) hp

/-- **A gathered pass is deterministic**: its tasks own the residues `[t·batch, (t + 1)·batch)`
modulo `step = 2^(log_d - layer - g)` of the window's blocks of layer `layer`, and run layers
`layer .. layer + g` on them from the source `src`; every tiling and order of its `n` tasks leaves
each row they own as those layers of the source. -/
theorem gathered_deterministic (tw : Nat → Nat → K) {logD layer g : Nat} (hg : layer + g ≤ logD)
    {batch firstBlock nBlocks : Nat} (src : Buf → Buf)
    (hsrc : Reads (gatheredOwn (logD - layer) (logD - layer - g) batch firstBlock nBlocks) src)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (f : Buf) :
    runClaims (loopEff (ownEff (gatheredOwn (logD - layer) (logD - layer - g) batch firstBlock nBlocks)
        fun f ↦ layers tw logD layer g (src f))) π f =
      fun p ↦ if (firstBlock ≤ p / 2 ^ (logD - layer) ∧ p / 2 ^ (logD - layer) < firstBlock + nBlocks) ∧
          p % 2 ^ (logD - layer - g) / batch < n then layers tw logD layer g (src f) p else f p := by
  have hG := (gatheredLayers_reads tw hg).comp_reads
    (own := gatheredOwn (logD - layer) (logD - layer - g) batch firstBlock nBlocks)
    (fun p q h ↦ by
      unfold gatheredOwn
      rw [show q / 2 ^ (logD - layer) = p / 2 ^ (logD - layer) from congrArg Prod.fst h,
        show q % 2 ^ (logD - layer - g) = p % 2 ^ (logD - layer - g) from congrArg Prod.snd h]) hsrc
  rw [owned_deterministic hG ht hr]
  funext p
  by_cases h : (firstBlock ≤ p / 2 ^ (logD - layer) ∧ p / 2 ^ (logD - layer) < firstBlock + nBlocks) ∧
      p % 2 ^ (logD - layer - g) / batch < n
  · rw [ite_eq_left (gatheredOwn_any.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (gatheredOwn_any.mp h')), ite_eq_right h]

/-- The `step / batch` tasks take every residue, `batch` dividing `step`. -/
theorem residue_covered {stepLog batch : Nat} (hb : batch ∣ 2 ^ stepLog) (p : Nat) :
    p % 2 ^ stepLog / batch < 2 ^ stepLog / batch :=
  Nat.div_lt_div_of_lt_of_dvd hb (Nat.mod_lt _ (Nat.two_pow_pos _))

/-! ## The copies -/

variable {β : Type}

/-- The owner of word `j` in `replicate`: task `c · replicas + r` copies chunk `c` of the message
into replica `r`; replica `0` in place is no task's. -/
def replicateOwn (msgLen chunk replicas : Nat) (inPlace : Bool) (j : Nat) : Option Nat :=
  if j < replicas * msgLen ∧ ¬ (inPlace = true ∧ j < msgLen) then
    some (j % msgLen / chunk * replicas + j / msgLen)
  else none

/-- **`source::replicate` is deterministic**: the `⌈msg_len / CHUNK⌉ · replicas` tasks fill every
replica with the message (`msg`; in place, replica `0` holds it already), whatever the tiling and
the order. -/
theorem replicate_deterministic {msgLen chunk replicas : Nat} (hc : 0 < chunk) (inPlace : Bool)
    (msg : Nat → β) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((msgLen + chunk - 1) / chunk * replicas) cs) (hr : Reorder cs π) (v : Nat → β)
    (hv : inPlace = true → ∀ j < msgLen, v j = msg j) :
    runClaims (loopEff (ownEff (replicateOwn msgLen chunk replicas inPlace)
        fun _ j ↦ msg (j % msgLen))) π v =
      fun j ↦ if j < replicas * msgLen then msg (j % msgLen) else v j := by
  rw [owned_deterministic (Reads.const _ _) ht hr]
  funext j
  unfold replicateOwn
  by_cases hj : j < replicas * msgLen
  · have hm : 0 < msgLen := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hj; omega
    rw [ite_eq_left hj]
    by_cases hp : inPlace = true ∧ j < msgLen
    · simp only [hp, and_self, not_true_eq_false, and_false, ↓reduceIte, Option.any_none,
        Bool.false_eq_true]
      rw [Nat.mod_eq_of_lt hp.2]
      exact hv hp.1 j hp.2
    · have hq : j / msgLen < replicas := (Nat.div_lt_iff_lt_mul hm).mpr hj
      have ha : j % msgLen / chunk + 1 ≤ (msgLen + chunk - 1) / chunk := by
        have h1 := Nat.div_add_mod (msgLen + chunk - 1) chunk
        have h2 := Nat.mod_lt (msgLen + chunk - 1) hc
        have h3 := Nat.mod_lt j hm
        have h4 := Nat.div_mul_le_self (j % msgLen) chunk
        rw [Nat.mul_comm] at h1
        have : j % msgLen / chunk < (msgLen + chunk - 1) / chunk := by
          rw [Nat.div_lt_iff_lt_mul hc]
          omega
        omega
      have hlt : j % msgLen / chunk * replicas + j / msgLen < (msgLen + chunk - 1) / chunk * replicas :=
        Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right replicas ha)
      have hs : (if j < replicas * msgLen ∧ ¬ (inPlace = true ∧ j < msgLen) then
          some (j % msgLen / chunk * replicas + j / msgLen) else none) =
          some (j % msgLen / chunk * replicas + j / msgLen) := ite_eq_left ⟨hj, hp⟩
      rw [hs]
      simp [hlt]
  · have hn : (if j < replicas * msgLen ∧ ¬ (inPlace = true ∧ j < msgLen) then
        some (j % msgLen / chunk * replicas + j / msgLen) else none) = none :=
      ite_eq_right fun h ↦ hj h.1
    rw [ite_eq_right hj, hn]
    simp

/-- **`Rebuild::run` is deterministic**: its tasks write the rows `[t·BATCH, (t + 1)·BATCH)` of
each of the `n_subs` queried sub-blocks of `2^log_step` rows, as `R` (built from the message);
every tiling and order leaves every such row of a task below `n` so. -/
theorem rebuild_deterministic {logStep batch nSubs : Nat} (R : Buf) {T n : Nat}
    {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (f : Buf) :
    runClaims (loopEff (ownEff (gatheredOwn logStep logStep batch 0 nSubs) fun _ ↦ R)) π f =
      fun p ↦ if p / 2 ^ logStep < nSubs ∧ p % 2 ^ logStep / batch < n then R p else f p := by
  rw [owned_deterministic (Reads.const _ _) ht hr]
  funext p
  have hc : (gatheredOwn logStep logStep batch 0 nSubs p).any (fun t ↦ decide (t < n)) = true ↔
      p / 2 ^ logStep < nSubs ∧ p % 2 ^ logStep / batch < n := by
    rw [gatheredOwn_any]
    generalize p / 2 ^ logStep = x
    generalize p % 2 ^ logStep / batch = y
    constructor <;> intro h <;> omega
  by_cases h : p / 2 ^ logStep < nSubs ∧ p % 2 ^ logStep / batch < n
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hc.mp h')), ite_eq_right h]

/-- Word `j` of `transpose_lane_major`'s output: in row `j / row_words`, lane `j % row_words`, zero in
the padding, else the message's lane block `row_words - 1 - lane` at the row. -/
def transposeWord (msg : Nat → β) (zero : β) (nLanes rowWords rows j : Nat) : β :=
  if j % rowWords < rowWords - nLanes then zero
  else msg ((rowWords - 1 - j % rowWords) * rows + j / rowWords)

/-- **`transpose_lane_major` is deterministic**: its tiles of `tile_rows · row_words > 0` words,
each from the message, fill every word of the `rows` rows. -/
theorem transposeLaneMajor_deterministic (msg : Nat → β) (zero : β) {nLanes rowWords rows tileRows : Nat}
    (hw : 0 < tileRows * rowWords) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((rowWords * rows + tileRows * rowWords - 1) / (tileRows * rowWords)) cs)
    (hr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (mapRange (chunkLo (tileRows * rowWords)) (chunkHi (tileRows * rowWords)
        (rowWords * rows)) fun j _ ↦ transposeWord msg zero nLanes rowWords rows j)) π v =
      fun j ↦ if j < rowWords * rows then transposeWord msg zero nLanes rowWords rows j else v j :=
  chunks_deterministic hw _ ht hr v

/-- **`built_rows` is deterministic**: a part per task (`chunks_mut(parts, 1)`), part `i` the rows
of the `i`-th block that the positions touch (`part i`). -/
theorem builtRows_deterministic {P : Type} (part : Nat → P) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → P) :
    runClaims (loopEff (mapRange id (· + 1) (fun i _ ↦ part i))) π v =
      fun i ↦ if i < n then part i else v i :=
  slots_deterministic _ ht hr v

end

end ProverAsm.Runtime
