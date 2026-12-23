module

public import ProverAsm.Model.Merkle.Complete.Stage

/-!
# Every node written: `finish` returns the tree

The completeness of `MerkleBuilder`: absorbing every block once, in any order, writes every node
from the cut up, so `finish` returns `some` (`finish_isSome`), which is what Rust's `assume_init`
in `finish` relies on; with `Builder.finish_root`, its root is `buildTreeM`'s (`absorbAll_finish`).

The conditions on the blocks are the ones the Rust asserts before it claims a block
(`absorb_bytes`, `Progress::claim`) and in `finish` (`all_claimed`), so a run of the drivers
(`whir::commit_keeping`, `ligero_commit_ext`, through the encode's `on_rows`) that does not panic
meets them: a tree of `2^h` leaves, every block `2^b` leaves at a multiple of `2^b`, a cut tree's
blocks holding whole leaf groups (`b ≥ CUT`), and the blocks absorbed, in `order`, each exactly
once (`order` a permutation of the `2^(h - b)` block indices). The batch width `lanes()` is
between `1` and `512` and the tree at most `2^62` leaves (`2 * num_leaves` fits a `usize`).

Blocks absorbed concurrently are absorbed in some order here: the model runs each `absorb` whole.
That the interleaved Rust is one of these orders (each unit's `fetch_add` linearizes its arrivals,
and a climb touches only its own subtree) is the concurrency proof's, not this module's.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle.Builder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
  LeanVM.Prover

variable {π : KeccakState → KeccakState}

theorem two_pow_ne_shiftRight {N h level k : Nat} (hN : N = 2 ^ h) (hlt : level + k < h) :
    2 ^ k ≠ N >>> level := by
  rw [shiftRight_two_pow hN (by omega)]
  exact Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega))

theorem two_pow_eq_shiftRight {N h level k : Nat} (hN : N = 2 ^ h) (he : level + k = h) :
    2 ^ k = N >>> level := by
  rw [shiftRight_two_pow hN (by omega)]; congr 1; omega

/-! ## Nothing done -/

theorem unitDone_none (s u : Nat) : unitDone (2 ^ s) (fun _ ↦ false) u = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [unitDone, List.all_eq_true] at h
  exact Bool.false_ne_true (h 0 (List.mem_range.mpr (Nat.two_pow_pos _)))

variable {N h lanes : Nat}

theorem stage_none_succ (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {fuel level k : Nat}
    {st : Builder} (hu : ∀ j u, st.units j u = 0) (hlt : level + k < h)
    (hnext : Stage N lanes fuel (level + climbHeight lanes (2 ^ k)) (unitAt N lanes level (2 ^ k))
      (fun _ ↦ false) st) :
    Stage N lanes (fuel + 1) level (2 ^ k) (fun _ ↦ false) st := by
  obtain ⟨m, hHk, -, -, -, ham, harr, -, hunit⟩ := unit_shape hN hl0 hl hlt
  rw [Stage, ite_eq_right (two_pow_ne_shiftRight hN hlt)]
  refine ⟨fun g hg ↦ absurd hg Bool.false_ne_true, fun u ↦ by simp [hu, unitCount], ?_⟩
  have hd : unitDone (unitAt N lanes level (2 ^ k) / arrive lanes (2 ^ k)) (fun _ ↦ false) = fun _ ↦ false := by
    funext u
    rw [harr, hunit, Nat.pow_div ham (by decide)]
    exact unitDone_none _ u
  rw [hd]
  exact hnext

/-- No group done: the units' stages, `UNIT` nodes or the whole level each, from a store with no
count. -/
theorem stage_none_unit (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {st : Builder}
    (hu : ∀ j u, st.units j u = 0) : ∀ (fuel level m : Nat), level + m ≤ h → (m = 10 ∨ level + m = h) →
      h - level < fuel → Stage N lanes fuel level (2 ^ m) (fun _ ↦ false) st
  | 0, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, level, m, hm, hm', hf => by
    by_cases hw : level + m = h
    · rw [Stage, ite_eq_left (two_pow_eq_shiftRight hN hw)]
      exact fun h0 ↦ absurd h0 Bool.false_ne_true
    · have hlt : level + m < h := by omega
      obtain ⟨m', hHk, hkH, hm'', hmle, -, -, -, hunit⟩ := unit_shape hN hl0 hl hlt
      refine stage_none_succ hN hl0 hl hu hlt ?_
      rw [hunit]
      exact stage_none_unit hN hl0 hl hu fuel _ m' (by omega) (by omega) (by omega)

/-- **No group done**: the stages of groups of `2^k` nodes of `level`, with the fuel `complete`
needs from there. -/
theorem stage_none (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {st : Builder}
    (hu : ∀ j u, st.units j u = 0) {fuel level k : Nat} (hk : level + k ≤ h) (hf : h - level + 1 < fuel) :
    Stage N lanes fuel level (2 ^ k) (fun _ ↦ false) st := by
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  by_cases hw : level + k = h
  · rw [Stage, ite_eq_left (two_pow_eq_shiftRight hN hw)]
    exact fun h0 ↦ absurd h0 Bool.false_ne_true
  · have hlt : level + k < h := by omega
    obtain ⟨m, hHk, -, hm', hmle, -, -, -, hunit⟩ := unit_shape hN hl0 hl hlt
    refine stage_none_succ hN hl0 hl hu hlt ?_
    rw [hunit]
    exact stage_none_unit hN hl0 hl hu fuel _ m (by omega) (by omega) (by omega)

/-! ## Everything done -/

/-- **Every group done: every node from the stage's level up is written.** -/
theorem stage_all (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) :
    ∀ (fuel level k : Nat) (done : Nat → Bool) (st : Builder), level + k ≤ h →
      Stage N lanes fuel level (2 ^ k) done st → (∀ g < 2 ^ (h - level - k), done g = true) →
      ∀ j i, level ≤ j → j ≤ h → i < 2 ^ (h - j) → st.Written j i
  | 0, _, _, _, _, _, hS, _ => hS.elim
  | fuel + 1, level, k, done, st, hk, hS, hall => by
    intro j i hj hj' hi
    by_cases hw : level + k = h
    · rw [Stage, ite_eq_left (two_pow_eq_shiftRight hN hw)] at hS
      have := hS (hall 0 (Nat.two_pow_pos _)) (j - level) (by rw [Nat.log2_two_pow]; omega) i
        (by rw [Nat.pow_div (by omega) (by decide)]; rwa [show k - (j - level) = h - j by omega])
      rwa [show level + (j - level) = j by omega] at this
    · have hlt : level + k < h := by omega
      obtain ⟨m, hHk, hkH, hm', hmle, ham, harr, hunit', hunit⟩ := unit_shape hN hl0 hl hlt
      rw [Stage, ite_eq_right (two_pow_ne_shiftRight hN hlt)] at hS
      obtain ⟨hS1, -, hS3⟩ := hS
      generalize hH : climbHeight lanes (2 ^ k) = H at hS1 hS3 hHk hkH hm' hmle ham harr hunit'
      by_cases hjH : j ≤ level + H
      · -- Inside a group's climb: node `i` of level `level + d` is in group `i / 2^(k - d)`.
        have hd : j - level ≤ k := by omega
        have hp : 0 < 2 ^ (k - (j - level)) := Nat.two_pow_pos _
        have hg : i / 2 ^ (k - (j - level)) < 2 ^ (h - level - k) := by
          rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add]
          rwa [show h - level - k + (k - (j - level)) = h - j by omega]
        have := hS1 _ (hall _ hg) (j - level) (by omega) i
          (by rw [two_pow_mul_div hd]; exact Nat.div_mul_le_self _ _)
          (by
            rw [two_pow_mul_div hd, Nat.succ_mul]
            have := Nat.div_add_mod' i (2 ^ (k - (j - level)))
            have := Nat.mod_lt i hp
            omega)
        rwa [show level + (j - level) = j by omega] at this
      · -- Above: the units, every one done.
        rw [hunit, harr, Nat.pow_div ham (by decide)] at hS3
        refine stage_all hN hl0 hl fuel (level + H) m _ st (by omega) hS3 (fun u hu ↦ ?_) j i (by omega) hj' hi
        rw [unitDone, List.all_eq_true]
        intro t ht
        rw [List.mem_range] at ht
        apply hall
        have : (u + 1) * 2 ^ (m - (k - H)) ≤ 2 ^ (h - level - k) := by
          calc (u + 1) * 2 ^ (m - (k - H)) ≤ 2 ^ (h - (level + H) - m) * 2 ^ (m - (k - H)) :=
                Nat.mul_le_mul_right _ hu
            _ = 2 ^ (h - level - k) := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.succ_mul] at this
        omega

/-! ## A block -/

/-- `absorb`'s loop over a cut block's chunks: chunk `k` climbs to the cut. -/
def scratchStep (π : KeccakState → KeccakState) (first chunk : Nat) (st : Builder) (k : Nat) : Builder :=
  st.climb π 0 (first + k * chunk) chunk st.cut

theorem scratch_with (first chunk : Nat) : ∀ (ks : List Nat) (st : Builder),
    ks.foldl (scratchStep π first chunk) st =
      { st with nodes := (ks.foldl (scratchStep π first chunk) st).nodes }
  | [], _ => rfl
  | k :: ks, st => by
    rw [List.foldl_cons]
    have ih := scratch_with first chunk ks (scratchStep π first chunk st k)
    have hl := climb_with (π := π) st 0 (first + k * chunk) chunk st.cut
    generalize ks.foldl (scratchStep π first chunk) (scratchStep π first chunk st k) = r at ih ⊢
    calc r = { scratchStep π first chunk st k with nodes := r.nodes } := ih
      _ = { st with nodes := r.nodes } := by rw [scratchStep, hl]

/-- The chunks of a cut block, `2^q` leaves each, written: each climbs to level `c`. -/
theorem scratch_written (c q first : Nat) (hcq : c ≤ q) (hf : 2 ^ q ∣ first) :
    ∀ (ks : List Nat) (st : Builder), st.cut = c →
      (∀ k ∈ ks, ∀ i, first + k * 2 ^ q ≤ i → i < first + k * 2 ^ q + 2 ^ q → st.Written 0 i) →
      Grows st (ks.foldl (scratchStep π first (2 ^ q)) st) ∧
        ∀ k ∈ ks, ∀ i, (first + k * 2 ^ q) / 2 ^ c ≤ i → i < (first + k * 2 ^ q + 2 ^ q) / 2 ^ c →
          (ks.foldl (scratchStep π first (2 ^ q)) st).Written c i
  | [], _, _, _ => ⟨Grows.refl _, by simp⟩
  | k :: ks, st, hc, hw => by
    have hdq : 2 ^ c ∣ 2 ^ q := Nat.pow_dvd_pow 2 hcq
    have hcl := climb_written (π := π) c 0 (first + k * 2 ^ q) (2 ^ q) st
      (Nat.dvd_add (Nat.dvd_trans hdq hf) (Nat.dvd_trans hdq (Nat.dvd_mul_left _ _))) hdq
      (hw k (by simp))
    have hstep : scratchStep π first (2 ^ q) st k = st.climb π 0 (first + k * 2 ^ q) (2 ^ q) c := by
      rw [scratchStep, hc]
    have ih := scratch_written c q first hcq hf ks (scratchStep π first (2 ^ q) st k)
      (by rw [hstep, climb_cut, hc])
      (fun k' hk' i h1 h2 ↦ by rw [hstep]; exact hcl.1 _ _ (hw k' (by simp [hk']) i h1 h2))
    rw [List.foldl_cons]
    refine ⟨Grows.trans (hstep ▸ hcl.1) ih.1, fun k' hk' i h1 h2 ↦ ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · have := hcl.2 c (Nat.le_refl _) i h1 h2
      rw [Nat.zero_add] at this
      exact ih.1 _ _ (hstep ▸ this)
    · exact ih.2 k' hk' i h1 h2

theorem absorb_eq (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    st.absorb π first rows =
      if st.cut = 0 then complete π 64 (st.hashLeaves π first rows) 0 first rows.length
      else
        complete π 64
          ((List.range (rows.length / min rows.length scratchLeaves)).foldl
            (scratchStep π first (min rows.length scratchLeaves)) (st.hashLeaves π first rows))
          st.cut (first >>> st.cut) (rows.length >>> st.cut) := by
  unfold absorb
  simp only [hashLeaves_cut]
  split
  · rfl
  · have hcut : ((List.range (rows.length / min rows.length scratchLeaves)).foldl
        (fun st k ↦ st.climb π 0 (first + k * min rows.length scratchLeaves) (min rows.length scratchLeaves)
          st.cut) (st.hashLeaves π first rows)).cut = st.cut := by
      rw [show (fun st k ↦ st.climb π 0 (first + k * min rows.length scratchLeaves)
        (min rows.length scratchLeaves) st.cut) = scratchStep π first (min rows.length scratchLeaves) from rfl,
        scratch_with]
      simp
    rw [hcut]
    rfl

/-- `absorb` changes only the nodes and the counts. -/
theorem absorb_fields (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    (st.absorb π first rows).numLeaves = st.numLeaves ∧ (st.absorb π first rows).lanes = st.lanes ∧
      (st.absorb π first rows).cut = st.cut ∧ (st.absorb π first rows).leaves = st.leaves := by
  rw [absorb_eq]
  split
  · simp
  · rw [scratch_with]; simp

/-- A cut block's chunks: `min (2^b) SCRATCH_LEAVES` leaves, `2^min b 8`. -/
theorem min_scratch (b : Nat) : min (2 ^ b) scratchLeaves = 2 ^ min b 8 := by
  show min (2 ^ b) (2 ^ 8) = _
  rcases Nat.le_total b 8 with h8 | h8
  · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h8), Nat.min_eq_left h8]
  · rw [Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h8), Nat.min_eq_right h8]

/-- **A cut block's `complete`**: block `k` of `2^b` leaves, not absorbed yet, hashed and its chunks of
`2^min b 8` leaves climbed to the cut `c` (`st2`, which keeps every written node), completes its `2^(b - c)` nodes of level `c` safely, keeping
every written node, into the `Stage` with `k` done. A cut tree's block holds whole chunks of at least a leaf
group (`c ≤ b`, `c ≤ 8`, so `2^c` divides `SCRATCH_LEAVES`). -/
theorem absorb_cut (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {st : Builder} {c b k : Nat}
    {done : Nat → Bool} {rows : List (List UInt8)} (hst : st.numLeaves = N) (hlanes : st.lanes = lanes)
    (hc : st.cut = c) (hcb : c ≤ b) (hc8 : c ≤ 8) (hb : b ≤ h) (hrows : rows.length = 2 ^ b)
    (hS : Stage N lanes 64 c (2 ^ (b - c)) done st) (hk : done k = false) (hkr : k < 2 ^ (h - b)) :
    let st2 := (List.range (2 ^ b / 2 ^ min b 8)).foldl (scratchStep π (k * 2 ^ b) (2 ^ min b 8))
      (st.hashLeaves π (k * 2 ^ b) rows)
    Grows st st2 ∧ Grows st2 (complete π 64 st2 c (k * 2 ^ (b - c)) (2 ^ (b - c))) ∧
      Stage N lanes 64 c (2 ^ (b - c)) (fun x ↦ done x || x == k) (complete π 64 st2 c (k * 2 ^ (b - c)) (2 ^ (b - c))) ∧
      CompleteOk π 64 st2 c (k * 2 ^ (b - c)) (2 ^ (b - c)) := by
  dsimp only
  obtain ⟨hh1, hh2⟩ := hashLeaves_written (π := π) st (k * 2 ^ b) rows
  rw [hrows] at hh2
  have hS1 : Stage N lanes 64 c (2 ^ (b - c)) done (st.hashLeaves π (k * 2 ^ b) rows) :=
    Stage.mono hS hh1 fun j _ _ ↦ by rw [hashLeaves_units]
  -- The chunks: `2^q` leaves each, `q = min b 8`.
  have hcq : c ≤ min b 8 := by omega
  have hqb : min b 8 ≤ b := Nat.min_le_left _ _
  have hsc := scratch_written (π := π) c (min b 8) (k * 2 ^ b) hcq
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 hqb) (Nat.dvd_mul_left _ _))
    (List.range (2 ^ b / 2 ^ min b 8)) (st.hashLeaves π (k * 2 ^ b) rows) (by rw [hashLeaves_cut, hc])
    (fun k' hk' i h1 h2 ↦ by
      rw [List.mem_range, Nat.pow_div hqb (by decide)] at hk'
      refine hh2 i (Nat.le_trans (Nat.le_add_right _ _) h1) (Nat.lt_of_lt_of_le h2 ?_)
      have : (k' + 1) * 2 ^ min b 8 ≤ 2 ^ b :=
        calc (k' + 1) * 2 ^ min b 8 ≤ 2 ^ (b - min b 8) * 2 ^ min b 8 := Nat.mul_le_mul_right _ hk'
          _ = 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.succ_mul] at this
      omega)
  have hw2 := scratch_with (π := π) (k * 2 ^ b) (2 ^ min b 8) (List.range (2 ^ b / 2 ^ min b 8))
    (st.hashLeaves π (k * 2 ^ b) rows)
  generalize (List.range (2 ^ b / 2 ^ min b 8)).foldl (scratchStep π (k * 2 ^ b) (2 ^ min b 8))
    (st.hashLeaves π (k * 2 ^ b) rows) = st2 at hsc hw2 ⊢
  have hst2 : st2.numLeaves = N := by rw [hw2]; simp [hst]
  have hlanes2 : st2.lanes = lanes := by rw [hw2]; simp [hlanes]
  have hS2 : Stage N lanes 64 c (2 ^ (b - c)) done st2 :=
    Stage.mono hS1 hsc.1 fun j _ _ ↦ by rw [hw2]
  refine ⟨hh1.trans hsc.1, complete_stage hN hl0 hl 64 c (b - c) done st2 k hst2 hlanes2 (by omega) hS2 hk
    (by rwa [show h - c - (b - c) = h - b by omega]) fun i h1 h2 ↦ ?_⟩
  -- Node `i` of level `c` tops chunk `k'` of the block.
  generalize hq : min b 8 = q at hsc hcq hqb
  have hp : 0 < 2 ^ (q - c) := Nat.two_pow_pos _
  have he : 2 ^ (b - c) = 2 ^ (b - q) * 2 ^ (q - c) := by rw [← Nat.pow_add]; congr 1; omega
  generalize hk' : (i - k * 2 ^ (b - c)) / 2 ^ (q - c) = k'
  have hk1 := Nat.div_add_mod' (i - k * 2 ^ (b - c)) (2 ^ (q - c))
  have hk2 := Nat.mod_lt (i - k * 2 ^ (b - c)) hp
  rw [hk'] at hk1
  have hkq : k' < 2 ^ (b - q) := by
    rw [← hk', Nat.div_lt_iff_lt_mul hp, ← he, Nat.succ_mul] at *
    omega
  have e1 : ∀ x, k * 2 ^ b + x * 2 ^ q = (k * 2 ^ (b - c) + x * 2 ^ (q - c)) * 2 ^ c := by
    intro x
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      Nat.sub_add_cancel hcb, Nat.sub_add_cancel hcq]
  have hpc : 0 < 2 ^ c := Nat.two_pow_pos _
  refine hsc.2 k' (List.mem_range.mpr (by rwa [Nat.pow_div hqb (by decide)])) i ?_ ?_
  · rw [e1, Nat.mul_div_cancel _ hpc]
    rw [Nat.succ_mul] at h2
    omega
  · rw [Nat.add_assoc, show k' * 2 ^ q + 2 ^ q = (k' + 1) * 2 ^ q by rw [Nat.succ_mul], e1,
      Nat.mul_div_cancel _ hpc, Nat.succ_mul]
    omega

/-- **One more block's `absorb` keeps every written node and the `Stage`** of the blocks at the cut `c`:
block `k` of `2^b` leaves, not absorbed yet, absorbs into the `Stage` with `k` done. A cut tree's block holds
whole chunks of at least a leaf group (`c ≤ b`, `c ≤ 8`, so `2^c` divides `SCRATCH_LEAVES`). -/
theorem absorb_safe (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {st : Builder} {c b k : Nat}
    {done : Nat → Bool} {rows : List (List UInt8)} (hst : st.numLeaves = N) (hlanes : st.lanes = lanes)
    (hc : st.cut = c) (hcb : c ≤ b) (hc8 : c ≤ 8) (hb : b ≤ h) (hrows : rows.length = 2 ^ b)
    (hS : Stage N lanes 64 c (2 ^ (b - c)) done st) (hk : done k = false) (hkr : k < 2 ^ (h - b)) :
    Grows st (st.absorb π (k * 2 ^ b) rows) ∧
      Stage N lanes 64 c (2 ^ (b - c)) (fun x ↦ done x || x == k) (st.absorb π (k * 2 ^ b) rows) := by
  rw [absorb_eq, hrows, hc]
  split
  · rename_i hc0
    subst hc0
    obtain ⟨hh1, hh2⟩ := hashLeaves_written (π := π) st (k * 2 ^ b) rows
    rw [hrows] at hh2
    rw [Nat.sub_zero] at hS ⊢
    obtain ⟨hg, hS', -⟩ := complete_stage hN hl0 hl 64 0 b done _ k (by simp [hst]) (by simp [hlanes]) (by omega)
      (Stage.mono hS hh1 fun j _ _ ↦ by rw [hashLeaves_units]) hk (by omega)
      (fun i h1 h2 ↦ hh2 i h1 (by rwa [Nat.succ_mul] at h2))
    exact ⟨hh1.trans hg, hS'⟩
  · rw [min_scratch, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, two_pow_mul_div hcb,
      Nat.pow_div hcb (by decide)]
    obtain ⟨h1, h2, hS', -⟩ := absorb_cut hN hl0 hl hst hlanes hc hcb hc8 hb hrows hS hk hkr
    exact ⟨h1.trans h2, hS'⟩

/-- **One more block's `absorb` keeps the `Stage`** (`absorb_safe`). -/
theorem absorb_stage (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {st : Builder} {c b k : Nat}
    {done : Nat → Bool} {rows : List (List UInt8)} (hst : st.numLeaves = N) (hlanes : st.lanes = lanes)
    (hc : st.cut = c) (hcb : c ≤ b) (hc8 : c ≤ 8) (hb : b ≤ h) (hrows : rows.length = 2 ^ b)
    (hS : Stage N lanes 64 c (2 ^ (b - c)) done st) (hk : done k = false) (hkr : k < 2 ^ (h - b)) :
    Stage N lanes 64 c (2 ^ (b - c)) (fun x ↦ done x || x == k) (st.absorb π (k * 2 ^ b) rows) :=
  (absorb_safe hN hl0 hl hst hlanes hc hcb hc8 hb hrows hS hk hkr).2

/-! ## Every block -/

variable (π) in
/-- The blocks `l` absorbed in order: block `k` is the rows `rows k`, at leaf `k * 2^b`. -/
def absorbAll (b : Nat) (rows : Nat → List (List UInt8)) (l : List Nat) (st : Builder) : Builder :=
  l.foldl (fun st k ↦ st.absorb π (k * 2 ^ b) (rows k)) st

theorem absorbAll_cons (b : Nat) (rows : Nat → List (List UInt8)) (k : Nat) (l : List Nat) (st : Builder) :
    absorbAll π b rows (k :: l) st = absorbAll π b rows l (st.absorb π (k * 2 ^ b) (rows k)) := rfl

/-- Absorbing two lists of blocks in turn is absorbing them one after the other (`commit_keeping`'s
windows). -/
theorem absorbAll_append (b : Nat) (rows : Nat → List (List UInt8)) (l l' : List Nat) (st : Builder) :
    absorbAll π b rows (l ++ l') st = absorbAll π b rows l' (absorbAll π b rows l st) :=
  List.foldl_append

theorem absorbAll_fields (b : Nat) (rows : Nat → List (List UInt8)) :
    ∀ (l : List Nat) (st : Builder), (absorbAll π b rows l st).numLeaves = st.numLeaves ∧
      (absorbAll π b rows l st).cut = st.cut ∧ (absorbAll π b rows l st).leaves = st.leaves ∧
      (absorbAll π b rows l st).lanes = st.lanes
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | k :: l, st => by
    obtain ⟨f1, f2, f3, f4⟩ := absorb_fields (π := π) st (k * 2 ^ b) (rows k)
    obtain ⟨g1, g3, g4, g2⟩ := absorbAll_fields b rows l (st.absorb π (k * 2 ^ b) (rows k))
    rw [absorbAll_cons]
    exact ⟨g1.trans f1, g3.trans f3, g4.trans f4, g2.trans f2⟩

/-- **Distinct new blocks absorbed in any order keep the `Stage`**, with those blocks done. -/
theorem absorbAll_stage (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {c b : Nat}
    {rows : Nat → List (List UInt8)} (hcb : c ≤ b) (hc8 : c ≤ 8) (hb : b ≤ h)
    (hrows : ∀ k, (rows k).length = 2 ^ b) :
    ∀ (l : List Nat) (done : Nat → Bool) (st : Builder), st.numLeaves = N → st.lanes = lanes →
      st.cut = c → Stage N lanes 64 c (2 ^ (b - c)) done st → l.Nodup →
      (∀ k ∈ l, k < 2 ^ (h - b) ∧ done k = false) →
      Stage N lanes 64 c (2 ^ (b - c)) (fun x ↦ done x || decide (x ∈ l)) (absorbAll π b rows l st)
  | [], done, st, _, _, _, hS, _, _ => by
    have : (fun x ↦ done x || decide (x ∈ ([] : List Nat))) = done := by funext x; simp
    rw [this]; exact hS
  | k :: l, done, st, hst, hlanes, hc, hS, hnd, hnew => by
    have hk := hnew k List.mem_cons_self
    have h1 := absorb_stage (π := π) hN hl0 hl hst hlanes hc hcb hc8 hb (hrows k) hS hk.2 hk.1
    obtain ⟨f1, f2, f3, -⟩ := absorb_fields (π := π) st (k * 2 ^ b) (rows k)
    have hnd' := List.nodup_cons.mp hnd
    have ih := absorbAll_stage hN hl0 hl hcb hc8 hb hrows l (fun x ↦ done x || x == k) _
      (f1.trans hst) (f2.trans hlanes) (f3.trans hc) h1 hnd'.2 (fun k' hk' ↦ by
        refine ⟨(hnew k' (List.mem_cons_of_mem _ hk')).1, ?_⟩
        have hne : k' ≠ k := fun he ↦ hnd'.1 (he ▸ hk')
        simp [(hnew k' (List.mem_cons_of_mem _ hk')).2, hne])
    have he : (fun x ↦ (done x || x == k) || decide (x ∈ l)) = fun x ↦ done x || decide (x ∈ k :: l) := by
      funext x
      by_cases hx : x = k
      · subst hx; simp
      · have : (x == k) = false := by simpa using hx
        simp [this, hx]
    rw [absorbAll_cons, ← he]
    exact ih

/-- The cut `new` sets: `CUT` from `CUT_FROM` leaves. -/
theorem new_cut (numLeaves rowWords dataWords leafWords lanes : Nat) :
    (Builder.new numLeaves rowWords dataWords leafWords lanes).cut = if numLeaves ≥ cutFrom then cutLevels else 0 :=
  rfl

/-- **Every block absorbed once, in any order: every node from the cut up is written.** -/
theorem absorbAll_written {b : Nat} (rowWords dataWords leafWords : Nat) (rows : Nat → List (List UInt8))
    (order : List Nat) (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : h ≤ 62) (hb : b ≤ h)
    (hcut : cutFrom ≤ 2 ^ h → cutLevels ≤ b) (hperm : order.Perm (List.range (2 ^ (h - b))))
    (hrows : ∀ k, (rows k).length = 2 ^ b) :
    ∀ j i, (Builder.new (2 ^ h) rowWords dataWords leafWords lanes).cut ≤ j → j ≤ h → i < 2 ^ (h - j) →
      (absorbAll π b rows order (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)).Written j i := by
  intro j i hj hj' hi
  generalize hst0 : Builder.new (2 ^ h) rowWords dataWords leafWords lanes = st0 at hj ⊢
  have hc : st0.cut ≤ b ∧ st0.cut ≤ 8 := by
    rw [← hst0, new_cut]; split
    · exact ⟨hcut (by assumption), by decide⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hS0 := stage_none (N := 2 ^ h) rfl hl0 hl (st := st0) (fun _ _ ↦ by rw [← hst0]; rfl) (fuel := 64)
    (level := st0.cut) (k := b - st0.cut) (by omega) (by omega)
  have hS := absorbAll_stage (π := π) rfl hl0 hl hc.1 hc.2 hb hrows order _ st0 (by rw [← hst0]; rfl)
    (by rw [← hst0]; rfl) rfl hS0 (hperm.nodup_iff.mpr List.nodup_range) (fun k hk ↦ ⟨List.mem_range.mp (hperm.subset hk), rfl⟩)
  refine stage_all rfl hl0 hl 64 st0.cut (b - st0.cut) _ _ (by omega) hS (fun g hg ↦ ?_) j i hj hj' hi
  have : g ∈ order := hperm.symm.subset (List.mem_range.mpr (by
    rwa [show h - st0.cut - (b - st0.cut) = h - b by omega] at hg))
  simp [this]

/-- **`finish` returns the tree** when every block was absorbed once, in any order: the
`assume_init` of `MerkleBuilder::finish` reads only written nodes. -/
theorem finish_isSome {b : Nat} (rowWords dataWords leafWords : Nat) (rows : Nat → List (List UInt8))
    (order : List Nat) (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : h ≤ 62) (hb : b ≤ h)
    (hcut : cutFrom ≤ 2 ^ h → cutLevels ≤ b) (hperm : order.Perm (List.range (2 ^ (h - b))))
    (hrows : ∀ k, (rows k).length = 2 ^ b) :
    (absorbAll π b rows order (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)).finish.isSome := by
  have hw := absorbAll_written (π := π) rowWords dataWords leafWords rows order hl0 hl hh hb hcut hperm hrows
  obtain ⟨hn, hc, -⟩ := absorbAll_fields (π := π) b rows order (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)
  generalize absorbAll π b rows order (Builder.new (2 ^ h) rowWords dataWords leafWords lanes) = st at hw hn hc
  generalize (Builder.new (2 ^ h) rowWords dataWords leafWords lanes).cut = c at hw hc
  have hn' : st.numLeaves = 2 ^ h := hn
  have hcond : ((List.range (Nat.log2 st.numLeaves + 1 - st.cut)).all fun d ↦
      (List.range (st.width (st.cut + d))).all fun i ↦ (st.nodes (st.cut + d) i).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range, width, hn', hc, Nat.log2_two_pow]
    intro d hd i hi
    rw [shiftRight_two_pow rfl (by omega)] at hi
    exact hw (c + d) i (by omega) (by omega) hi
  unfold finish
  rw [ite_eq_left hcond]
  rfl

/-- **The absorbed tree's root and nodes are `buildTreeM`'s**: every block absorbed once, in any
order, each row hashing to the specification's leaf of `word`, `finish` returns the tree, its root
the specification's and its nodes from the cut up the specification's. -/
theorem absorbAll_finish {b : Nat} (rowWords dataWords leafWords : Nat) (rows : Nat → List (List UInt8))
    (order : List Nat) (word : Word) (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : h ≤ 62) (hb : b ≤ h)
    (hcut : cutFrom ≤ 2 ^ h → cutLevels ≤ b) (hperm : order.Perm (List.range (2 ^ (h - b))))
    (hrows : ∀ k, (rows k).length = 2 ^ b)
    (hleaf : ∀ k ∈ order, ∀ i < 2 ^ b, (LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords)).hash π
      ((rows k).getD i []) = specNode π word 0 (k * 2 ^ b + i)) :
    ∃ t, (absorbAll π b rows order (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)).finish = some t ∧
      t.root = (Id.run (buildTreeM (m := Id) π h word)).root ∧
      ∀ j i, (Builder.new (2 ^ h) rowWords dataWords leafWords lanes).cut ≤ j → j ≤ h → i < 2 ^ (h - j) →
        t.node j i = ((Id.run (buildTreeM (m := Id) π h word)).levels.getD j #[]).getD i default := by
  -- Every written node is the specification's, whatever the order.
  have hgood : ∀ (l : List Nat) (st : Builder), (∀ k ∈ l, k ∈ order) →
      st.leaves = LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords) → Good π word st →
      Good π word (absorbAll π b rows l st) := by
    intro l
    induction l with
    | nil => intro st _ _ hg; exact hg
    | cons k l ih =>
      intro st hl' hlv hg
      rw [absorbAll_cons]
      refine ih _ (fun k' hk' ↦ hl' k' (List.mem_cons_of_mem _ hk'))
        ((absorb_fields (π := π) st _ _).2.2.2.trans hlv) (good_absorb hg _ _ fun i hi ↦ ?_)
      rw [hlv]
      exact hleaf k (hl' k List.mem_cons_self) i (hrows k ▸ hi)
  have hg := hgood order (Builder.new (2 ^ h) rowWords dataWords leafWords lanes) (fun _ h ↦ h) rfl
    (good_new (2 ^ h) rowWords dataWords leafWords lanes)
  have hs := finish_isSome (π := π) rowWords dataWords leafWords rows order hl0 hl hh hb hcut hperm hrows
  obtain ⟨hn, hc, -⟩ := absorbAll_fields (π := π) b rows order (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
  have hcb : (Builder.new (2 ^ h) rowWords dataWords leafWords lanes).cut ≤ h := by
    rw [new_cut]; split
    · exact Nat.le_trans (hcut (by assumption)) hb
    · exact Nat.zero_le _
  refine ⟨t, ht, finish_root hg ht h hn (hc ▸ hcb), fun j i hj hj' hi ↦ ?_⟩
  exact finish_levels hg ht h hn j i (hc ▸ hj) hj' hi

end ProverAsm.Model.Merkle.Builder

end
