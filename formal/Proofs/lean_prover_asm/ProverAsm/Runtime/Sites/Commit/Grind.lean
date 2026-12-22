module

public import ProverAsm.Runtime.Sites.Common
public import ProverAsm.Model.Transcript.Grind

/-!
# The grind's `find_first` (C3)

`FiatShamirState::grind` (`crates/prover/fiat_shamir_prover/src/lib.rs:131`) searches the batches
of `64` nonces for the first that holds a passing nonce. From `bits = 10` on, it goes through the
batches in windows of `grindWindowSize bits` (`(1 << (bits.min(26) - 2)).div_ceil(BATCH)
.min(BATCHES)`), and in each window, in order, asks the pool for the first batch that holds one
(`parallel::find_first(window, |i| batch(w + i).is_some())`), then takes that batch's nonce
(`.and_then(|i| batch(w + i))`); it stops at the first window with an answer (`grindPool`).

`find_first` leaves in its word the first passing task, whatever the tiling and the order
(`findFirst_deterministic`), so it answers `(range n).find?` (`findFirst_answer`), and a window
answers the sequential scan of its batches. The windows divide `BATCHES` (`grindWindowSize_dvd`),
so the pool's search is the model's `grindNonce` (`grindPool_eq`), and with `grindNonce_eq` the
specification's `findNonceM` (`grindPool_findNonceM`). Below `10` bits the grind scans the batches on
the calling thread: `grindNonce` itself.
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Transcript LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
  LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-- `find_first`'s answer from the word its dispatch leaves: `(index != usize::MAX).then_some(index)`. -/
def findFirstAnswer (b : Nat) : Option Nat := if b = usizeMax then none else some b

/-- **`find_first` answers the first task that passes**, for every tiling of its `n ≤ usize::MAX`
tasks and every order that keeps each worker's claims in order. -/
theorem findFirst_answer (pred : Nat → Bool) {T n : Nat} {cs ρ : List Claim} (ht : Tiles T 0 n cs)
    (hr : Reorder cs ρ) (hn : n ≤ usizeMax) :
    findFirstAnswer (runClaims (findClaim pred) ρ usizeMax) = (List.range n).find? pred := by
  rw [findFirst_deterministic pred ht hr hn, findFirstAnswer]
  cases hf : (List.range n).find? pred with
  | none => simp
  | some x =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    rw [Option.getD_some, ite_eq_right (by omega)]

/-! ## The sequential scan in pieces -/

theorem findMapBatches_add (f : Nat → Option Nat) :
    ∀ (a b w : Nat), findMapBatches f w (a + b) =
      (findMapBatches f w a).orElse fun _ ↦ findMapBatches f (w + a) b
  | 0, b, w => by simp [findMapBatches]
  | a + 1, b, w => by
    rw [show a + 1 + b = (a + b) + 1 by omega, findMapBatches, findMapBatches,
      findMapBatches_add f a b (w + 1), show w + 1 + a = w + (a + 1) by omega]
    cases f w <;> rfl

theorem findMapBatches_range' (f : Nat → Option Nat) :
    ∀ (n w : Nat), findMapBatches f w n = ((List.range' w n).find? fun b ↦ (f b).isSome).bind f
  | 0, _ => rfl
  | n + 1, w => by
    rw [findMapBatches, findMapBatches_range' f n (w + 1), List.range'_succ, List.find?_cons]
    cases hw : f w <;> simp [hw]

/-- A scan of `n` batches from `w` is the first batch, by `find?`, that holds a nonce. -/
theorem findMapBatches_find (f : Nat → Option Nat) (n w : Nat) :
    findMapBatches f w n =
      ((List.range n).find? fun i ↦ (f (w + i)).isSome).bind fun i ↦ f (w + i) := by
  rw [findMapBatches_range', List.range'_eq_map_range, List.find?_map]
  show (((List.range n).find? fun i ↦ (f (w + i)).isSome).map (w + ·)).bind f = _
  cases (List.range n).find? fun i ↦ (f (w + i)).isSome <;> rfl

/-! ## The pool's search -/

/-- A window of the pool's search: `find_first`'s answer from the word `word w` its dispatch leaves,
then that batch's nonce (`.and_then(|i| batch(w + i))`). -/
def grindWindow (batchNonce : Nat → Option Nat) (word : Nat → Nat) (w : Nat) : Option Nat :=
  (findFirstAnswer (word w)).bind fun i ↦ batchNonce (w + i)

/-- `(w..).step_by(window).take(count).find_map(g)`. -/
def findMapWindows (g : Nat → Option Nat) (window : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | w, count + 1 => (g w).orElse fun _ ↦ findMapWindows g window (w + window) count

/-- **Windows of `find_first` are the sequential scan**: if each window's dispatch tiles its
`window ≤ usize::MAX` tasks and runs them in an order that keeps each worker's claims in order,
the search over `count` windows from `w` is the scan of their `count · window` batches. -/
theorem findMapWindows_eq (f : Nat → Option Nat) (word : Nat → Nat) {window : Nat}
    (hw : window ≤ usizeMax)
    (hd : ∀ w, ∃ (T : Nat) (cs ρ : List Claim), Tiles T 0 window cs ∧ Reorder cs ρ ∧
      word w = runClaims (findClaim fun i ↦ (f (w + i)).isSome) ρ usizeMax) :
    ∀ (count w : Nat),
      findMapWindows (grindWindow f word) window w count = findMapBatches f w (count * window)
  | 0, w => by simp [findMapWindows, findMapBatches]
  | count + 1, w => by
    obtain ⟨T, cs, ρ, ht, hr, he⟩ := hd w
    rw [findMapWindows, findMapWindows_eq f word hw hd count (w + window), Nat.succ_mul,
      Nat.add_comm (count * window) window, findMapBatches_add, findMapBatches_find f window w,
      grindWindow, he, findFirst_answer _ ht hr hw]

/-! ## The grind -/

/-- The grind's window of batches: `(1 << (bits.min(26) - 2)).div_ceil(BATCH).min(BATCHES)`. -/
def grindWindowSize (bits : Nat) : Nat := min ((2 ^ (min bits 26 - 2) + batch - 1) / batch) batches

theorem batches_eq : batches = 2 ^ 19 := by decide

/-- From `10` bits on, a window is `2^(min bits 26 - 8)` batches. -/
theorem grindWindowSize_eq {bits : Nat} (hb : 10 ≤ bits) : grindWindowSize bits = 2 ^ (min bits 26 - 8) := by
  have e : 2 ^ (min bits 26 - 2) = 2 ^ (min bits 26 - 8) * 64 := by
    rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add]
    congr 1
    omega
  have hle : 2 ^ (min bits 26 - 8) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [grindWindowSize, e, batches_eq]
  generalize 2 ^ (min bits 26 - 8) = x at hle ⊢
  show min ((x * 64 + 64 - 1) / 64) 524288 = x
  omega

/-- The windows divide the batches: the last window ends at `BATCHES`. -/
theorem grindWindowSize_dvd {bits : Nat} (hb : 10 ≤ bits) : grindWindowSize bits ∣ batches := by
  rw [grindWindowSize_eq hb, batches_eq]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem grindWindowSize_le (bits : Nat) : grindWindowSize bits ≤ usizeMax :=
  Nat.le_trans (Nat.min_le_right _ _) (by rw [batches_eq]; decide)

variable (π : KeccakState → KeccakState)

/-- `batch(b)`: `first_nonce` over the nonces `b·64 .. b·64 + 64` of the grind's template. -/
def grindBatch (fs : FsState) (bits b : Nat) : Option Nat :=
  firstNonce π (grindBase π fs).state (4 * ((grindBase π fs).nPending - 1)) (b * batch) batch 3
    (grindMask bits)

/-- The pool's search, from `10` bits: the `BATCHES / window` windows from `0` (`(0..BATCHES)
.step_by(window)`, which the windows divide), window `w`'s dispatch leaving the word `word w`. -/
def grindPool (fs : FsState) (bits : Nat) (word : Nat → Nat) : Option Nat :=
  findMapWindows (grindWindow (grindBatch π fs bits) word) (grindWindowSize bits) 0
    (batches / grindWindowSize bits)

/-- **The pool's grind is the model's**: from `10` bits, whatever each window's tiling, workers and
order, the pool's search finds `grindNonce`'s nonce. -/
theorem grindPool_eq (fs : FsState) {bits : Nat} (h10 : 10 ≤ bits) (word : Nat → Nat)
    (hd : ∀ w, ∃ (T : Nat) (cs ρ : List Claim), Tiles T 0 (grindWindowSize bits) cs ∧
      Reorder cs ρ ∧
      word w = runClaims (findClaim fun i ↦ (grindBatch π fs bits (w + i)).isSome) ρ usizeMax) :
    grindPool π fs bits word = grindNonce π fs bits := by
  rw [grindPool, findMapWindows_eq _ _ (grindWindowSize_le bits) hd,
    Nat.div_mul_cancel (grindWindowSize_dvd h10)]
  rfl

/-- **The pool's grind is the specification's search** (`findNonceM`), for `10 ≤ bits < 64`, on the
sponge the state holds, whatever each window's tiling, workers and order. -/
theorem grindPool_findNonceM {fs : FsState} {sp : Sponge} (h : Holds fs sp) {bits : Nat}
    (h10 : 10 ≤ bits) (hb : bits < 64) (word : Nat → Nat)
    (hd : ∀ w, ∃ (T : Nat) (cs ρ : List Claim), Tiles T 0 (grindWindowSize bits) cs ∧
      Reorder cs ρ ∧
      word w = runClaims (findClaim fun i ↦ (grindBatch π fs bits (w + i)).isSome) ρ usizeMax) :
    (grindPool π fs bits word).map nonceOf = Id.run (findNonceM (m := Id) π bits sp) := by
  rw [grindPool_eq π fs h10 word hd]
  exact grindNonce_eq π h hb

end

end ProverAsm.Runtime
