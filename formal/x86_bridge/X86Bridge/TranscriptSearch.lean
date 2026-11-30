module

/-!
# The prover's nonce searches return the smallest passing nonce

`FiatShamirState::grind_from(bits, from)` (`crates/fiat_shamir_prover/src/lib.rs`) searches nonces in batches of 64
(`batch b`: `keccak256::first_nonce` over `max(64 b, from)..64 b + 64`, the first passing nonce of the range,
`firstIn`): below ten bits batch after batch from `from / 64` (`findMapStep _ 1`), from ten bits in windows of `W`
batches, each window asking the pool's `find_first` for its first batch with a hit (`windowHit`). `find_first`
(`crates/stable_prover/parallel/src/lib.rs`) folds each block of its range to the block's first hit and combines the
blocks in order with `Option::or` (`blocksFirst`). `grind_sample` (`transcript.rs`) repeats `grind_from` from the nonce
after each passing nonce whose challenge is not usable (`sampleLoop`).

Here, over any predicate `p` on nonces (`Least p frm n`: `n` the smallest passing nonce at least `frm`):

* `blocksFirst_eq`: `find_first` over any ordered tiling is the range's first hit;
* `grindFrom_eq`: both searches return `n` (`batch_before`, `batch_at`, `windowHit_before`, `windowHit_at`);
* `sampleLoop_eq`: `grind_sample`'s loop returns the smallest nonce that passes and whose challenge is usable.

Nonces are numbers here: the Rust's `u64` products (`64 b`, `b * n / blocks`) do not wrap for nonces below `2 ^ 64`,
which the x86 contracts state.
-/

@[expose] public section

namespace X86Bridge.Transcript

/-! ## The first hit of a range -/

/-- The first `i` of `lo..hi` with `p i` (`(lo..hi).find(p)`). -/
def firstIn (p : Nat → Bool) (lo hi : Nat) : Option Nat := (List.range' lo (hi - lo)).find? p

theorem firstIn_empty (p : Nat → Bool) {lo hi : Nat} (h : hi ≤ lo) : firstIn p lo hi = none := by
  unfold firstIn
  rw [Nat.sub_eq_zero_of_le h]
  rfl

theorem firstIn_cons (p : Nat → Bool) {lo hi : Nat} (h : lo < hi) :
    firstIn p lo hi = if p lo then some lo else firstIn p (lo + 1) hi := by
  unfold firstIn
  rw [show hi - lo = (hi - (lo + 1)) + 1 by omega, List.range'_succ, List.find?_cons]
  cases p lo <;> rfl

/-- **The first hit**: `n`, passing, with no hit in `lo..n`. -/
theorem firstIn_eq_some (p : Nat → Bool) {n : Nat} (hp : p n = true) :
    ∀ k lo hi, hi - lo = k → lo ≤ n → n < hi → (∀ j, lo ≤ j → j < n → p j = false) →
      firstIn p lo hi = some n
  | 0, _, _, hk, h1, h2, _ => absurd hk (by omega)
  | k + 1, lo, hi, hk, h1, h2, hf => by
    rw [firstIn_cons p (by omega)]
    by_cases hl : lo = n
    · subst hl
      rw [hp, ite_eq_left rfl]
    · rw [hf lo (Nat.le_refl _) (by omega), ite_eq_right (by decide)]
      exact firstIn_eq_some p hp k (lo + 1) hi (by omega) (by omega) h2 fun j hj1 hj2 => hf j (by omega) hj2

/-- No hit in the range. -/
theorem firstIn_eq_none (p : Nat → Bool) :
    ∀ k lo hi, hi - lo = k → (∀ j, lo ≤ j → j < hi → p j = false) → firstIn p lo hi = none
  | 0, _, _, hk, _ => firstIn_empty p (by omega)
  | k + 1, lo, hi, hk, hf => by
    rw [firstIn_cons p (by omega), hf lo (Nat.le_refl _) (by omega), ite_eq_right (by decide)]
    exact firstIn_eq_none p k (lo + 1) hi (by omega) fun j hj1 hj2 => hf j (by omega) hj2

/-- What a first hit is. -/
theorem firstIn_some_spec (p : Nat → Bool) {n : Nat} :
    ∀ k lo hi, hi - lo = k → firstIn p lo hi = some n →
      lo ≤ n ∧ n < hi ∧ p n = true ∧ ∀ j, lo ≤ j → j < n → p j = false
  | 0, _, _, hk, h => by rw [firstIn_empty p (by omega)] at h; cases h
  | k + 1, lo, hi, hk, h => by
    rw [firstIn_cons p (by omega)] at h
    cases hp : p lo
    · rw [hp, ite_eq_right (by decide)] at h
      obtain ⟨h1, h2, h3, h4⟩ := firstIn_some_spec p k (lo + 1) hi (by omega) h
      refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = lo
      · subst hj; exact hp
      · exact h4 j (by omega) hj2
    · rw [hp, ite_eq_left rfl] at h
      cases h
      exact ⟨Nat.le_refl _, by omega, hp, fun j hj1 hj2 => absurd hj2 (by omega)⟩

/-- What no hit is. -/
theorem firstIn_none_spec (p : Nat → Bool) :
    ∀ k lo hi, hi - lo = k → firstIn p lo hi = none → ∀ j, lo ≤ j → j < hi → p j = false
  | 0, _, _, hk, _, _, h1, h2 => absurd h2 (by omega)
  | k + 1, lo, hi, hk, h, j, h1, h2 => by
    rw [firstIn_cons p (by omega)] at h
    cases hp : p lo
    · rw [hp, ite_eq_right (by decide)] at h
      by_cases hj : j = lo
      · subst hj; exact hp
      · exact firstIn_none_spec p k (lo + 1) hi (by omega) h j (by omega) h2
    · rw [hp, ite_eq_left rfl] at h
      cases h

/-- A range cut in two. -/
theorem firstIn_split (p : Nat → Bool) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    firstIn p a c = (firstIn p a b).or (firstIn p b c) := by
  unfold firstIn
  have := List.range'_append_1 (s := a) (m := b - a) (n := c - b)
  rw [show a + (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at this
  rw [← this, List.find?_append]

/-! ## `find_first` -/

/-- `find_first` over the blocks `c b..c (b + 1)` of a tiling, `b < k`: each block's first hit, combined in block
order with `Option::or` from `None` (`fold_reduce`). -/
def blocksFirst (f : Nat → Bool) (c : Nat → Nat) (k : Nat) : Option Nat :=
  (List.range k).foldl (fun acc b => acc.or (firstIn f (c b) (c (b + 1)))) none

/-- **`find_first` is the range's first hit**, over any ordered tiling `c` of `c 0..c k`. -/
theorem blocksFirst_eq (f : Nat → Bool) (c : Nat → Nat) (hc : ∀ b, c b ≤ c (b + 1)) :
    ∀ k, blocksFirst f c k = firstIn f (c 0) (c k)
  | 0 => (firstIn_empty f (Nat.le_refl _)).symm
  | k + 1 => by
    have hmono : ∀ j, c 0 ≤ c j := fun j => by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ih => exact Nat.le_trans ih (hc j)
    unfold blocksFirst
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (blocksFirst f c k).or _ = _
    rw [blocksFirst_eq f c hc k, ← firstIn_split f (hmono k) (hc k)]

/-- `block(b, n, blocks)`'s start, `b * n / blocks`. -/
def blockAt (n nb b : Nat) : Nat := b * n / nb

theorem blockAt_mono (n nb b : Nat) : blockAt n nb b ≤ blockAt n nb (b + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ b))

/-- **The pool's `find_first(n, f)`**, over `nb > 0` blocks `block(b, n, nb)`: the first `i < n` with `f i`. -/
theorem findFirst_eq (f : Nat → Bool) {n nb : Nat} (hnb : 0 < nb) :
    blocksFirst f (blockAt n nb) nb = firstIn f 0 n := by
  rw [blocksFirst_eq f _ (blockAt_mono n nb)]
  unfold blockAt
  rw [Nat.zero_mul, Nat.zero_div, Nat.mul_comm, Nat.mul_div_cancel _ hnb]

/-! ## `grind_from`'s search -/

/-- `n` is the smallest passing nonce at least `frm`. -/
def Least (p : Nat → Bool) (frm n : Nat) : Prop :=
  frm ≤ n ∧ p n = true ∧ ∀ j, frm ≤ j → j < n → p j = false

/-- `batch(b)`: the first passing nonce of `max(64 b, from)..64 b + 64`. -/
def batch (p : Nat → Bool) (frm b : Nat) : Option Nat := firstIn p (max (64 * b) frm) (64 * b + 64)

/-- `(a..).step_by(step).find_map(g)`, at most `fuel` steps. -/
def findMapStep (g : Nat → Option Nat) (step : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, a => match g a with
    | some v => some v
    | none => findMapStep g step fuel (a + step)

/-- The first `k` with a value is `K`. -/
theorem findMapStep_eq (g : Nat → Option Nat) (step : Nat) {v : Nat} :
    ∀ K fuel a, K < fuel → (∀ k < K, g (a + step * k) = none) → g (a + step * K) = some v →
      findMapStep g step fuel a = some v
  | _, 0, _, h, _, _ => absurd h (by omega)
  | 0, fuel + 1, a, _, _, hK => by
    rw [Nat.mul_zero, Nat.add_zero] at hK
    simp only [findMapStep, hK]
  | K + 1, fuel + 1, a, h, hb, hK => by
    have h0 := hb 0 (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    simp only [findMapStep, h0]
    refine findMapStep_eq g step K fuel (a + step) (by omega) (fun k hk => ?_) ?_
    · rw [Nat.add_assoc, Nat.add_comm step, ← Nat.mul_succ]
      exact hb (k + 1) (by omega)
    · rw [Nat.add_assoc, Nat.add_comm step, ← Nat.mul_succ]
      exact hK

/-- The batches before the smallest passing nonce's have no hit. -/
theorem batch_before {p : Nat → Bool} {frm n : Nat} (h : Least p frm n) {b : Nat} (hb : b < n / 64) :
    batch p frm b = none :=
  firstIn_eq_none p _ _ _ rfl fun j h1 h2 => h.2.2 j (Nat.le_trans (Nat.le_max_right _ _) h1) (by omega)

/-- The smallest passing nonce's batch finds it. -/
theorem batch_at {p : Nat → Bool} {frm n : Nat} (h : Least p frm n) : batch p frm (n / 64) = some n :=
  firstIn_eq_some p h.2.1 _ _ _ rfl (Nat.max_le.2 ⟨by omega, h.1⟩) (by omega)
    fun j h1 h2 => h.2.2 j (Nat.le_trans (Nat.le_max_right _ _) h1) h2

/-- Window `w` of `W` batches: `find_first(W, |i| batch(w + i).is_some()).and_then(|i| batch(w + i))`. -/
def windowHit (p : Nat → Bool) (frm W w : Nat) : Option Nat :=
  (firstIn (fun i => (batch p frm (w + i)).isSome) 0 W).bind fun i => batch p frm (w + i)

/-- A window before the smallest passing nonce's batch has no hit. -/
theorem windowHit_before {p : Nat → Bool} {frm n : Nat} (h : Least p frm n) {W w : Nat} (hw : w + W ≤ n / 64) :
    windowHit p frm W w = none := by
  unfold windowHit
  rw [firstIn_eq_none _ _ _ _ rfl fun j _ h2 => by rw [batch_before h (by omega)]; rfl]
  rfl

/-- The window holding the smallest passing nonce's batch finds it. -/
theorem windowHit_at {p : Nat → Bool} {frm n : Nat} (h : Least p frm n) {W w : Nat} (h1 : w ≤ n / 64)
    (h2 : n / 64 < w + W) : windowHit p frm W w = some n := by
  unfold windowHit
  have hb : batch p frm (w + (n / 64 - w)) = some n := by
    rw [show w + (n / 64 - w) = n / 64 by omega]
    exact batch_at h
  rw [firstIn_eq_some _ (by rw [hb]; rfl) _ _ _ rfl (Nat.zero_le _) (by omega)
    fun j _ hj => by rw [batch_before h (by omega)]; rfl]
  exact hb

/-- The window of a `bits`-bit grind: a quarter of the expected search, `(1 << (min(bits, 26) - 2)).div_ceil(64)`. -/
def window (bits : Nat) : Nat := (2 ^ (min bits 26 - 2) + 63) / 64

/-- `grind_from`'s search from `frm`, `fuel` batches or windows at most: batch after batch below ten bits, window
after window from ten. -/
def grindFrom (p : Nat → Bool) (bits frm fuel : Nat) : Option Nat :=
  if bits < 10 then findMapStep (batch p frm) 1 fuel (frm / 64)
  else findMapStep (windowHit p frm (window bits)) (window bits) fuel (frm / 64)

theorem window_pos {bits : Nat} (h : ¬bits < 10) : 0 < window bits := by
  unfold window
  have : 2 ^ 8 ≤ 2 ^ (min bits 26 - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **`grind_from` returns the smallest passing nonce at least `from`**, given fuel past its batch. -/
theorem grindFrom_eq {p : Nat → Bool} {frm n : Nat} (h : Least p frm n) (bits : Nat) {fuel : Nat}
    (hf : n / 64 - frm / 64 < fuel) : grindFrom p bits frm fuel = some n := by
  have hle : frm / 64 ≤ n / 64 := Nat.div_le_div_right h.1
  unfold grindFrom
  by_cases hb : bits < 10
  · rw [ite_eq_left hb]
    refine findMapStep_eq _ 1 (n / 64 - frm / 64) fuel _ hf (fun k hk => batch_before h (by omega)) ?_
    rw [Nat.one_mul, show frm / 64 + (n / 64 - frm / 64) = n / 64 by omega]
    exact batch_at h
  · rw [ite_eq_right hb]
    have hW := window_pos hb
    have hK := Nat.div_mul_le_self (n / 64 - frm / 64) (window bits)
    have hK2 := Nat.lt_div_mul_add (a := n / 64 - frm / 64) hW
    refine findMapStep_eq _ _ ((n / 64 - frm / 64) / window bits) fuel _
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hf) (fun k hk => windowHit_before h ?_) (windowHit_at h ?_ ?_)
    · have : window bits * (k + 1) ≤ window bits * ((n / 64 - frm / 64) / window bits) :=
        Nat.mul_le_mul_left _ hk
      rw [Nat.mul_succ] at this
      rw [Nat.mul_comm] at hK
      omega
    · rw [Nat.mul_comm] at hK
      omega
    · rw [Nat.mul_comm] at hK2
      omega

/-! ## `grind_sample`'s loop -/

/-- `grind_sample`: the smallest passing nonce at least `frm` below `B`, returned if its challenge is usable (`u`),
otherwise the search again from the nonce after; at most `fuel` searches. -/
def sampleLoop (p u : Nat → Bool) (B : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, frm => match firstIn p frm B with
    | none => none
    | some n => if u n then some n else sampleLoop p u B fuel (n + 1)

/-- **`grind_sample`'s nonce is the smallest that passes and whose challenge is usable.** -/
theorem sampleLoop_eq (p u : Nat → Bool) (B : Nat) :
    ∀ fuel frm, B - frm ≤ fuel → sampleLoop p u B fuel frm = firstIn (fun n => p n && u n) frm B
  | 0, frm, h => (firstIn_empty _ (by omega)).symm
  | fuel + 1, frm, h => by
    cases hq : firstIn p frm B with
    | none =>
      have hn := firstIn_none_spec p _ _ _ rfl hq
      rw [show sampleLoop p u B (fuel + 1) frm = none by simp only [sampleLoop, hq]]
      exact (firstIn_eq_none _ _ _ _ rfl fun j h1 h2 => by rw [hn j h1 h2]; rfl).symm
    | some n =>
      obtain ⟨h1, h2, h3, h4⟩ := firstIn_some_spec p _ _ _ rfl hq
      have hq' : ∀ j, frm ≤ j → j < n → (p j && u j) = false := fun j hj1 hj2 => by rw [h4 j hj1 hj2]; rfl
      have hs : sampleLoop p u B (fuel + 1) frm = if u n then some n else sampleLoop p u B fuel (n + 1) := by
        simp only [sampleLoop, hq]
      rw [hs]
      cases hu : u n
      · rw [ite_eq_right (by decide), sampleLoop_eq p u B fuel (n + 1) (by omega),
          firstIn_split (fun n => p n && u n) (by omega : frm ≤ n + 1) (by omega : n + 1 ≤ B),
          firstIn_eq_none (fun n => p n && u n) _ frm (n + 1) rfl fun j hj1 hj2 => ?_]
        · rfl
        · by_cases hj : j = n
          · subst hj; rw [hu, Bool.and_false]
          · exact hq' j hj1 (by omega)
      · rw [ite_eq_left rfl]
        exact (firstIn_eq_some _ (by rw [h3, hu]; rfl) _ _ _ rfl h1 h2 hq').symm

end X86Bridge.Transcript

end
