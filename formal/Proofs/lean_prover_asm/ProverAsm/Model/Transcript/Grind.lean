module

public import ProverAsm.Model.Transcript.State
public import Spec.Prover.Run

/-!
# The prover's grind, as the Rust searches

`FiatShamirState::grind` (`crates/prover/fiat_shamir_prover/src/lib.rs`): the state with a zero
nonce absorbed is the template, and nonce `n`'s permutation input is the template with `n` XORed
into the nonce's lane; `keccak256::first_nonce` (`firstNonce`) scans a range of nonces for the first
whose permuted state's fourth lane is zero under the mask `(1 << bits) - 1`, and the grind takes the
first batch of `64` nonces, in order, that holds one (`findMapBatches`). The pool's search over
windows of batches returns that same batch's nonce: that is a determinism lemma of its call site,
not this model's.

`grindNonce_eq` proves the search the specification's `findNonceM`, and `holds_grind` the whole
`grind` its binding step on the nonce found: `0 < bits < 64`, as the Rust asserts and the verifier's
programs build (a grind of zero bits is no grind, `grindProofOfWork`).
-/

@[expose] public section

namespace ProverAsm.Model.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

-- The permutation, Keccak-f[1600] in the Rust.
variable (π : KeccakState → KeccakState)

/-! ## The search -/

/-- The first of the `count` numbers from `lo` that pass `p`. -/
def firstWith (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | n, count + 1 => if p n then some n else firstWith p (n + 1) count

/-- `first_nonce`'s test of nonce `n`: XORed into lane `pos` of `template`, the permuted state's lane
`out` is zero under `mask`. -/
def passes (template : KeccakState) (pos out : Nat) (mask : UInt64) (n : Nat) : Bool :=
  Keccak.lane (π (template.setIfInBounds pos (Keccak.lane template pos ^^^ n.toUInt64))) out
    &&& mask == 0

/-- `keccak256::first_nonce(template, pos, lo..lo + count, out, mask)`: the first nonce of the range
that passes. Nonces stay below `GRIND_TRIES`, so the Rust's `u64` counter does not wrap. -/
def firstNonce (template : KeccakState) (pos : Nat) (lo count out : Nat) (mask : UInt64) : Option Nat :=
  firstWith (passes π template pos out mask) lo count

/-- `(b..b + count).find_map(f)`. -/
def findMapBatches (f : Nat → Option Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | b, count + 1 => (f b).orElse fun _ ↦ findMapBatches f (b + 1) count

/-- `BATCH`: the nonces of one call to `first_nonce`. -/
abbrev batch : Nat := 64

/-- `BATCHES`: `GRIND_TRIES / BATCH`. -/
abbrev batches : Nat := grindTries / batch

/-- The grind's mask, `(1 << bits) - 1`. -/
def grindMask (bits : Nat) : UInt64 := (1 <<< bits.toUInt64) - 1

/-- The grind's template: the state with a zero nonce absorbed (`base`). -/
def grindBase (fs : FsState) : FsState := fs.absorb π 0 dsPowNonce.toUInt64

/-- The nonce `grind` finds: the first batch, in order, that holds a passing nonce, its first. -/
def grindNonce (fs : FsState) (bits : Nat) : Option Nat :=
  let base := grindBase π fs
  findMapBatches
    (fun b ↦ firstNonce π base.state (4 * (base.nPending - 1)) (b * batch) batch 3 (grindMask bits))
    0 batches

/-- `grind(bits)`: `none` for `GrindFailed`, else the nonce sent (none for a grind of zero bits) and
the state, the nonce bound and the permutation's challenge kept. -/
def FsState.grind (fs : FsState) (bits : Nat) : Option (Option Nat × FsState) :=
  if bits = 0 then some (none, fs)
  else (grindNonce π fs bits).map fun n ↦ (some n, fs.absorbNonce π n.toUInt64)

/-! ## The search is the specification's -/

theorem firstWith_add (p : Nat → Bool) (a : Nat) :
    ∀ (n b : Nat), firstWith p n (a + b) = (firstWith p n a).orElse fun _ ↦ firstWith p (n + a) b := by
  induction a with
  | zero => intro n b; simp [firstWith]
  | succ a ih =>
    intro n b
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [firstWith]
    split
    · rfl
    · rw [ih, show n + 1 + a = n + (a + 1) by omega]

/-- Batches of `size` scanned in turn are one scan of their union. -/
theorem findMapBatches_firstWith (p : Nat → Bool) (size : Nat) :
    ∀ (count b : Nat), findMapBatches (fun b ↦ firstWith p (b * size) size) b count =
      firstWith p (b * size) (count * size) := by
  intro count
  induction count with
  | zero => intro b; simp [findMapBatches, firstWith]
  | succ count ih =>
    intro b
    rw [findMapBatches, ih, show (count + 1) * size = size + count * size by
      rw [Nat.succ_mul, Nat.add_comm], firstWith_add, show b * size + size = (b + 1) * size by
      rw [Nat.succ_mul]]

/-- The specification's search, in `Id`, is the first nonce that passes `powOk`. -/
theorem searchM_eq (bits : Nat) (sp : Sponge) :
    ∀ (count n : Nat), Id.run (searchM (m := Id) π bits sp n count) =
      (firstWith (fun n ↦ powOk bits (Id.run (absorbNonce (m := Id) π sp (nonceOf n))).1)
        n count).map nonceOf := by
  intro count
  induction count with
  | zero => intro n; rfl
  | succ count ih =>
    intro n
    simp only [searchM, firstWith]
    split <;> rename_i h
    · simp [h]
    · rw [← ih]; simp [h]

/-- Under the mask `(1 << bits) - 1`, a word is zero when its low `bits` bits are. -/
theorem and_grindMask_eq_zero (x : UInt64) {bits : Nat} (hb : bits < 64) :
    (x &&& grindMask bits == 0) = powOk bits x := by
  have hpow : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  have hm : (grindMask bits).toNat = 2 ^ bits - 1 := by
    have h1 : ((1 : UInt64) <<< bits.toUInt64).toNat = 2 ^ bits := by
      rw [UInt64.toNat_shiftLeft]
      simp only [UInt64.reduceToNat, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow]
      rw [Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64), Nat.mod_eq_of_lt hb, Nat.one_shiftLeft,
        Nat.mod_eq_of_lt hpow]
    rw [grindMask, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, h1]; exact Nat.one_le_two_pow), h1]
    rfl
  have hand : (x &&& grindMask bits).toNat = x.toNat % 2 ^ bits := by
    rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  rw [powOk]
  by_cases h : x.toNat % 2 ^ bits = 0
  · have : x &&& grindMask bits = 0 := UInt64.toNat_inj.mp (by rw [hand, h]; rfl)
    simp [this, h]
  · have : x &&& grindMask bits ≠ 0 := fun h0 ↦ h (by rw [← hand, h0]; rfl)
    simp [this, h]

/-- The limbs of the zero scalar are zero words. -/
@[simp] theorem K_lane_zero : (0 : K).lane = 0 := rfl

theorem lane_limb_zero (i : Fin 3) : ((0 : E).limb i).lane = 0 := by
  unfold E.limb
  split
  · rfl
  · split <;> rfl

theorem lane_writeLanes (a : KeccakState) (i : Nat) (c0 c1 c2 tag : UInt64) {j : Nat} (hj : j < 25) :
    Keccak.lane (writeLanes a i c0 c1 c2 tag) j =
      if j = i then c0 else if j = i + 1 then c1 else if j = i + 2 then c2
      else if j = i + 3 then tag else Keccak.lane a j := by
  rw [writeLanes, lane_ofFn _ hj]

/-- **The template with nonce `n` XORed in is the state with `n` absorbed**: the zero scalar's first
lane is zero. -/
theorem grindBase_setIfInBounds (fs : FsState) (n : UInt64) :
    (grindBase π fs).state.setIfInBounds (4 * ((grindBase π fs).nPending - 1))
        (Keccak.lane (grindBase π fs).state (4 * ((grindBase π fs).nPending - 1)) ^^^ n) =
      (fs.absorb π (E.ofLimbs (K.ofLane n) 0 0) dsPowNonce.toUInt64).state := by
  simp only [grindBase, FsState.absorb, Nat.add_sub_cancel]
  generalize (if fs.nPending = rateScalars then (FsState.duplex π fs).2 else fs) = g
  simp only [lane_limb_zero]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_setIfInBounds]
  by_cases h : 4 * g.nPending = j
  · subst h
    rw [lane_writeLanes _ _ _ _ _ _ hj]
    simp [writeLanes, E.limb]
  · have h' : ¬ j = 4 * g.nPending := fun e ↦ h e.symm
    simp [h, h', writeLanes, E.limb, K_lane_zero]

/-- **The grind's nonce is the specification's search**, on the sponge the state holds, for
`0 < bits < 64`. -/
theorem grindNonce_eq {fs : FsState} {sp : Sponge} (h : Holds fs sp) {bits : Nat} (hb : bits < 64) :
    (grindNonce π fs bits).map nonceOf = Id.run (findNonceM (m := Id) π bits sp) := by
  have hp : ∀ n, n < 2 ^ 64 → passes π (grindBase π fs).state (4 * ((grindBase π fs).nPending - 1)) 3
      (grindMask bits) n =
        powOk bits (Id.run (absorbNonce (m := Id) π sp (nonceOf n))).1 := by
    intro n _
    have hst : (fs.absorb π (E.ofLimbs (K.ofLane n.toUInt64) 0 0) dsPowNonce.toUInt64).state =
        duplexInput (Id.run (absorb (m := Id) π sp (nonceOf n) dsPowNonce)) :=
      (holds_absorb π h (nonceOf n) dsPowNonce).state
    rw [passes, grindBase_setIfInBounds, and_grindMask_eq_zero _ hb, hst]
    rfl
  have hscan : ∀ (count n : Nat), n + count ≤ 2 ^ 64 →
      firstWith (passes π (grindBase π fs).state (4 * ((grindBase π fs).nPending - 1)) 3 (grindMask bits))
          n count =
        firstWith (fun n ↦ powOk bits (Id.run (absorbNonce (m := Id) π sp (nonceOf n))).1)
          n count := by
    intro count
    induction count with
    | zero => intro n _; rfl
    | succ count ih =>
      intro n hn
      simp only [firstWith]
      rw [hp n (by omega), ih (n + 1) (by omega)]
  have hb' := findMapBatches_firstWith
    (passes π (grindBase π fs).state (4 * ((grindBase π fs).nPending - 1)) 3 (grindMask bits)) batch
    batches 0
  have hg : grindNonce π fs bits =
      firstWith (passes π (grindBase π fs).state (4 * ((grindBase π fs).nPending - 1)) 3
        (grindMask bits)) 0 grindTries := by
    unfold grindNonce firstNonce
    exact hb'.trans (by rw [Nat.zero_mul, show batches * batch = grindTries by decide])
  rw [findNonceM, searchM_eq, hg, hscan grindTries 0 (by decide)]

/-- A grind of a positive number of bits: the search's nonce, bound. -/
theorem grind_of_pos (fs : FsState) {bits : Nat} (hb0 : 0 < bits) :
    fs.grind π bits = (grindNonce π fs bits).map fun n ↦ (some n, fs.absorbNonce π n.toUInt64) := by
  simp [FsState.grind, Nat.pos_iff_ne_zero.mp hb0]

/-- **`grind` is the specification's**: it fails where the search finds no nonce; else the nonce
it sends is the search's, and the state holds the sponge `absorbNonce` leaves. -/
theorem holds_grind {fs : FsState} {sp : Sponge} (h : Holds fs sp) {bits : Nat} (hb0 : 0 < bits)
    (hb : bits < 64) :
    match fs.grind π bits, Id.run (findNonceM (m := Id) π bits sp) with
    | none, none => True
    | some (some n, fs'), some x =>
      x = nonceOf n ∧ Holds fs' (Id.run (absorbNonce (m := Id) π sp x)).2
    | _, _ => False := by
  have he := grindNonce_eq π h hb
  have hne : bits ≠ 0 := by omega
  simp only [FsState.grind, hne, ↓reduceIte]
  cases hn : grindNonce π fs bits with
  | none => rw [hn] at he; rw [← he]; trivial
  | some n =>
    rw [hn] at he
    rw [← he]
    exact ⟨rfl, holds_absorbNonce π h n.toUInt64⟩

end ProverAsm.Model.Transcript

end
