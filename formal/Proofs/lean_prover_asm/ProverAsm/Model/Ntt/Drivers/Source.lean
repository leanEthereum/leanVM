module

public import ProverAsm.Model.Ntt.Drivers.Deep

/-!
# The replicas and the transpose

`replicate` (`crates/prover/pcs/src/ntt/source.rs`): fill every replica of the buffer with a copy of
the message, held apart or the buffer's own first replica, in chunks of `2^14` words (a chunk may
end inside a row): task `t` copies chunk `t / replicas` into replica `t % replicas`, and skips
replica `0` when the message is in place. `parallel::for_each` over the tasks: the site's
disjointness obligation is that task `t` writes only its chunk of its replica and reads the message
(the first replica, which no task writes).

`transpose_lane_major` (`stage.rs`): a lane-major message into the row-major rows of the buffer, one
tile of `tile_rows` rows a task (`parallel::chunks_mut`), filled in scratch lane by lane and copied
out whole. The model writes a tile's rows at once; the site's obligation is that task `t` writes
only its tile and reads only the message.

The buffer is the window's rows from `firstRow`, word `w` of the window being lane `w % numNtts` of
row `firstRow + w / numNtts`.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- `replicate`'s `CHUNK`: words a task copies. -/
def chunkWords : Nat := 2 ^ 14

/-- The word of the message `w'` words in: of `msg` held apart, or of the window's first replica. -/
def msgWord (msg : Option Buf) (f : Buf) (numNtts firstRow w' : Nat) : K :=
  match msg with
  | some m => m (w' / numNtts) (w' % numNtts)
  | none => f (firstRow + w' / numNtts) (w' % numNtts)

/-- The words task `(c, rep)` of `replicate` writes: chunk `c` of replica `rep`, of a message of
`msgLen` words. -/
def ReplicateCells (numNtts firstRow msgLen c rep p l : Nat) : Prop :=
  let w := (p - firstRow) * numNtts + l
  firstRow ≤ p ∧ l < numNtts ∧ rep * msgLen + c * chunkWords ≤ w ∧
    w < rep * msgLen + min msgLen ((c + 1) * chunkWords)

instance (numNtts firstRow msgLen c rep p l : Nat) :
    Decidable (ReplicateCells numNtts firstRow msgLen c rep p l) := by
  unfold ReplicateCells; infer_instance

/-- `replicate`'s task `t`: chunk `t / replicas` of the message into replica `t % replicas`. -/
def replicateTask (msg : Option Buf) (numNtts msgRows firstRow replicas t : Nat) (f : Buf) : Buf :=
  let c := t / replicas
  let rep := t % replicas
  let msgLen := msgRows * numNtts
  if msg.isNone ∧ rep = 0 then f
  else fun p l ↦
    if ReplicateCells numNtts firstRow msgLen c rep p l then
      msgWord msg f numNtts firstRow ((p - firstRow) * numNtts + l - rep * msgLen)
    else f p l

/-- `replicate(win, msg, msg_len)`: the message of `msgRows` rows into every replica of the window's
`held` rows from `firstRow`. -/
def replicate (msg : Option Buf) (numNtts msgRows firstRow held : Nat) (f : Buf) : Buf :=
  let replicas := held / msgRows
  let chunks := (msgRows * numNtts + chunkWords - 1) / chunkWords
  (List.range (chunks * replicas)).foldl
    (fun f t ↦ replicateTask msg numNtts msgRows firstRow replicas t f) f

/-- Word `l` of row `q` of the window, in replicas of `M` rows: replica `q / M`, word
`(q % M)·n + l` of it. -/
theorem cell_word (q n l M : Nat) (hl : l < n) (hM : 0 < M) :
    (q * n + l) / (M * n) = q / M ∧ (q * n + l) % (M * n) = q % M * n + l := by
  obtain ⟨a, b, hb, rfl⟩ := exists_block q M hM
  have e : (a * M + b) * n + l = a * (M * n) + (b * n + l) := by ring
  have hlt : b * n + l < M * n := mul_add_lt hb hl
  rw [e, (div_mod_of_lt hlt).1, (div_mod_of_lt hlt).2, (div_mod_of_lt hb).1, (div_mod_of_lt hb).2]
  exact ⟨rfl, rfl⟩

/-- The cells of `replicate`'s task `(c, rep)`: the words of chunk `c` of replica `rep`. -/
theorem replicateCells_iff (n firstRow L c rep p l : Nat) (hL : 0 < L) :
    ReplicateCells n firstRow L c rep p l ↔ firstRow ≤ p ∧ l < n ∧
      ((p - firstRow) * n + l) / L = rep ∧ ((p - firstRow) * n + l) % L / chunkWords = c := by
  unfold ReplicateCells
  rw [Nat.succ_mul]
  generalize (p - firstRow) * n + l = W
  have hcw : 0 < chunkWords := pow_pos' _
  have h1 := Nat.div_add_mod' W L
  have h2 := Nat.mod_lt W hL
  have h3 := Nat.div_add_mod' (W % L) chunkWords
  have h4 := Nat.mod_lt (W % L) hcw
  constructor
  · rintro ⟨hf, hl, hlo, hhi⟩
    have hmin1 := Nat.min_le_left L (c * chunkWords + chunkWords)
    have hmin2 := Nat.min_le_right L (c * chunkWords + chunkWords)
    have hr : W / L = rep := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [hr] at h1
    refine ⟨hf, hl, hr, Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)⟩
  · rintro ⟨hf, hl, hr, hc⟩
    rw [← hr, ← hc]
    refine ⟨hf, hl, by omega, ?_⟩
    omega

/-- **`replicate` leaves every replica of the window holding the message**: row `firstRow + q`
holds the message's row `q % msgRows`. -/
theorem replicate_eq (msg : Option Buf) (numNtts msgRows firstRow held : Nat) (hn : 0 < numNtts)
    (hm : 0 < msgRows) (hheld : msgRows ∣ held) (f : Buf) (p l : Nat) (h1 : firstRow ≤ p)
    (h2 : p < firstRow + held) (hl : l < numNtts) :
    replicate msg numNtts msgRows firstRow held f p l =
      msgWord msg f numNtts firstRow ((p - firstRow) % msgRows * numNtts + l) := by
  obtain ⟨reps, rfl⟩ := hheld
  have hL : 0 < msgRows * numNtts := Nat.mul_pos hm hn
  have hcw : 0 < chunkWords := pow_pos' _
  have hreps : 0 < reps := by
    rcases Nat.eq_zero_or_pos reps with h | h
    · subst h; omega
    · exact h
  set T : Buf := fun p l ↦ msgWord msg f numNtts firstRow ((p - firstRow) % msgRows * numNtts + l)
  set nT := (msgRows * numNtts + chunkWords - 1) / chunkWords * reps
  let S : Nat → Nat → Nat → Prop := fun t p l ↦ ¬ (msg.isNone = true ∧ t % reps = 0) ∧
    ReplicateCells numNtts firstRow (msgRows * numNtts) (t / reps) (t % reps) p l
  let U : Nat → Nat → Prop := fun p l ↦ msg.isNone = true ∧ firstRow ≤ p ∧ p - firstRow < msgRows
  have hcell : ∀ t p l, S t p l → firstRow ≤ p ∧ l < numNtts ∧ t % reps = (p - firstRow) / msgRows ∧
      t / reps = ((p - firstRow) * numNtts + l) % (msgRows * numNtts) / chunkWords := by
    intro t p l h
    obtain ⟨hf, hl', hr, hc⟩ := (replicateCells_iff _ _ _ _ _ _ _ hL).1 h.2
    rw [(cell_word _ _ _ _ hl' hm).1] at hr
    exact ⟨hf, hl', hr.symm, hc.symm⟩
  have hdisj : ∀ a b p l, S a p l → S b p l → a = b := by
    intro a b p l ha hb
    obtain ⟨_, _, ra, ca⟩ := hcell a p l ha
    obtain ⟨_, _, rb, cb⟩ := hcell b p l hb
    rw [← Nat.div_add_mod a reps, ← Nat.div_add_mod b reps, ra, rb, ca, cb]
  have hU : ∀ t p l, S t p l → ¬ U p l := by
    intro t p l h ⟨hnone, _, hlt⟩
    have := (hcell t p l h).2.2.1
    rw [Nat.div_eq_of_lt hlt] at this
    exact h.1 ⟨hnone, this⟩
  have hout : ∀ t (s : Buf) p l, ¬ S t p l →
      replicateTask msg numNtts msgRows firstRow reps t s p l = s p l := by
    intro t s p l hn
    unfold replicateTask
    by_cases h0 : msg.isNone = true ∧ t % reps = 0
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
      rw [ite_eq_right fun hc ↦ hn ⟨h0, hc⟩]
  have hin : ∀ t ∈ List.range nT, ∀ s : Buf, (∀ p l, U p l ∨ S t p l → s p l = f p l) →
      ∀ p l, S t p l → replicateTask msg numNtts msgRows firstRow reps t s p l = T p l := by
    intro t _ s hs p l hp
    obtain ⟨hf, hl', hr, _⟩ := hcell t p l hp
    unfold replicateTask
    rw [ite_eq_right hp.1]
    rw [ite_eq_left hp.2]
    simp only [T]
    have hw := cell_word (p - firstRow) numNtts l msgRows hl' hm
    rw [hr, show (p - firstRow) * numNtts + l - (p - firstRow) / msgRows * (msgRows * numNtts) =
      (p - firstRow) % msgRows * numNtts + l by
        have := Nat.div_add_mod' ((p - firstRow) * numNtts + l) (msgRows * numNtts)
        rw [hw.1, hw.2] at this; omega]
    cases msg with
    | some m => rfl
    | none =>
      simp only [msgWord]
      have hd := div_mod_of_lt (a := (p - firstRow) % msgRows) hl'
      rw [hd.1, hd.2]
      exact hs _ _ (Or.inl ⟨rfl, by omega, by have := Nat.mod_lt (p - firstRow) hm; omega⟩)
  have hq := Nat.mod_lt (p - firstRow) hm
  by_cases hu : U p l
  · -- the first replica of a message in place: no task writes it
    rw [replicate, Nat.mul_div_cancel_left _ hm]
    refine (foldl_out id (fun t f ↦ replicateTask msg numNtts msgRows firstRow reps t f) S
      (fun t s p l hn ↦ hout t s p l hn) _ f p l fun t _ hs ↦ hU t p l hs hu).trans ?_
    obtain ⟨hnone, _, hlt⟩ := hu
    cases msg with
    | some m => simp at hnone
    | none =>
      simp only [id, msgWord]
      have hd := div_mod_of_lt (a := (p - firstRow) % msgRows) hl
      rw [hd.1, hd.2, Nat.mod_eq_of_lt hlt]
      congr 1; omega
  · -- the cell is task `c·reps + rep`'s
    set rep := (p - firstRow) / msgRows
    set c := ((p - firstRow) * numNtts + l) % (msgRows * numNtts) / chunkWords
    have hrep : rep < reps := Nat.div_lt_of_lt_mul (by omega)
    have ht := div_mod_of_lt (a := c) hrep
    have hS : S (c * reps + rep) p l := by
      refine ⟨fun h ↦ hu ⟨h.1, h1, ?_⟩, ?_⟩
      · rw [ht.2] at h; exact (Nat.div_eq_zero_iff_lt hm).1 h.2
      · rw [ht.1, ht.2, replicateCells_iff _ _ _ _ _ _ _ hL, (cell_word _ _ _ _ hl hm).1]
        exact ⟨h1, hl, rfl, rfl⟩
    have hc : c < (msgRows * numNtts + chunkWords - 1) / chunkWords := by
      have h5 : c * chunkWords ≤ ((p - firstRow) * numNtts + l) % (msgRows * numNtts) :=
        Nat.div_mul_le_self _ _
      have h6 := Nat.mod_lt ((p - firstRow) * numNtts + l) hL
      apply (Nat.le_div_iff_mul_le hcw).2
      rw [Nat.succ_mul]; omega
    have hmem : c * reps + rep ∈ List.range nT := by
      rw [List.mem_range]
      have : (c + 1) * reps ≤ (msgRows * numNtts + chunkWords - 1) / chunkWords * reps :=
        Nat.mul_le_mul_right _ hc
      rw [Nat.succ_mul] at this; omega
    rw [replicate, Nat.mul_div_cancel_left _ hm]
    exact foldl_frame id (fun t f ↦ replicateTask msg numNtts msgRows firstRow reps t f) S U f T hdisj hU
      hout (List.range nT) hin f List.nodup_range (fun _ _ _ ↦ rfl) _ hmem p l hS

/-! ## The transpose -/

/-- `transpose_lane_major`'s `tile_rows`: the most rows, a power of two, whose words fit
`TILE_WORDS = 4096`, at most the message's. -/
def tileRows (rowWords rows : Nat) : Nat := min (2 ^ Nat.log2 (4096 / rowWords)) rows

/-- `transpose_lane_major`'s tile `t` of `tr` rows, the window's rows from `firstRow`: each row's
`rowWords` words from the lane blocks (`laneWord`). -/
def transposeTile (msg : Array K) (nLanes rows rowWords firstRow tr t : Nat) (f : Buf) : Buf :=
  fun p l ↦ if firstRow ≤ p ∧ (p - firstRow) / tr = t ∧ l < rowWords then
    laneWord msg nLanes rows rowWords (p - firstRow) l else f p l

/-- `transpose_lane_major(out, msg, n_lanes, row_words, log_rows)` into the window's rows from
`firstRow`. -/
def transposeLaneMajor (msg : Array K) (nLanes rowWords logRows firstRow : Nat) (f : Buf) : Buf :=
  let tr := tileRows rowWords (2 ^ logRows)
  (List.range (2 ^ logRows / tr)).foldl
    (fun f t ↦ transposeTile msg nLanes (2 ^ logRows) rowWords firstRow tr t f) f

theorem tileRows_dvd (rowWords logRows : Nat) :
    0 < tileRows rowWords (2 ^ logRows) ∧ tileRows rowWords (2 ^ logRows) ∣ 2 ^ logRows := by
  unfold tileRows
  rw [Nat.min_def]
  split
  · rename_i h
    exact ⟨pow_pos' _, Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).1 h)⟩
  · exact ⟨pow_pos' _, dvd_rfl⟩

/-- **The transpose leaves row `firstRow + j` of the window holding the message's row `j`**, its
lanes in the order of `laneWord`. -/
theorem transposeLaneMajor_eq (msg : Array K) (nLanes rowWords logRows firstRow : Nat) (f : Buf)
    (p l : Nat) (h1 : firstRow ≤ p) (h2 : p < firstRow + 2 ^ logRows) (hl : l < rowWords) :
    transposeLaneMajor msg nLanes rowWords logRows firstRow f p l =
      laneWord msg nLanes (2 ^ logRows) rowWords (p - firstRow) l := by
  obtain ⟨htr, hdvd⟩ := tileRows_dvd rowWords logRows
  set tr := tileRows rowWords (2 ^ logRows)
  have hmem : (p - firstRow) / tr ∈ List.range (2 ^ logRows / tr) :=
    List.mem_range.2 (Nat.div_lt_div_of_lt_of_dvd hdvd (by omega))
  exact foldl_disjoint id (fun t f ↦ transposeTile msg nLanes (2 ^ logRows) rowWords firstRow tr t f)
    (fun t p l ↦ firstRow ≤ p ∧ (p - firstRow) / tr = t ∧ l < rowWords) f
    (fun p l ↦ laneWord msg nLanes (2 ^ logRows) rowWords (p - firstRow) l)
    (fun a b p l ha hb ↦ ha.2.1.symm.trans hb.2.1)
    (fun t s p l hn ↦ by simp only [id, transposeTile]; rw [ite_eq_right hn])
    _ (fun t _ s _ p l hp ↦ by simp only [id, transposeTile]; rw [ite_eq_left hp])
    f List.nodup_range (fun _ _ _ _ _ ↦ rfl) _ hmem p l ⟨h1, rfl, hl⟩

end ProverAsm.Model.Ntt

end
