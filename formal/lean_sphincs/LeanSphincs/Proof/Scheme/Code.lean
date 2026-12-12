module

public import LeanSphincs.Proof.Generic.Definitions
public import LeanSphincs.Proof.Scheme.Basic

@[expose] public section

/-! The number of hash outputs that the target-sum code accepts. The counter search succeeds on an
output whose `v` digits (4 bits each, the first `4 v` bits of the 32-byte output) sum to `T`: the
coefficient of `z^340` in `(1 + z + ... + z^15)^36`, about `2^133.25` of the `2^144` words (one
counter in 1,719), at least `2^(4 v - 15)`. The digits of an output determine its hash value, since
`8 n ≤ 4 v`. -/

open Finset

set_option maxRecDepth 100000

namespace leanSphincs.Completeness

variable [Params]

open TargetSum

/-- A base above every coefficient of the polynomial, so that its coefficients are digits. -/
def base : Nat := 2 ^ 193

theorem digit_of_sum (B : Nat) (hB : 0 < B) (c : Nat → Nat) (hc : ∀ s, c s < B) :
    ∀ (n k : Nat), k < n → (∑ s ∈ range n, c s * B ^ s) / B ^ k % B = c k := by
  intro n
  induction n generalizing c with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro k hk
      have hsplit : ∑ s ∈ range (n + 1), c s * B ^ s
          = c 0 + B * ∑ s ∈ range n, c (s + 1) * B ^ s := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, mul_one, pow_succ]
        rw [Nat.add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        ring
      cases k with
      | zero =>
          rw [hsplit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hc 0)]
      | succ k =>
          rw [hsplit, pow_succ']
          rw [← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hc 0), Nat.zero_add]
          exact ih (fun s => c (s + 1)) (fun s => hc (s + 1)) k (Nat.lt_of_succ_lt_succ hk)

theorem weight_pow (B : Nat) :
    (∑ d : Digit, B ^ d.val) ^ numChains = ∑ x : Encoding, B ^ (TargetSum.sum x) := by
  have hcard : (Finset.univ : Finset ChainIndex).card = numChains := by
    simp [Finset.card_univ]
  have h1 : (∑ d : Digit, B ^ d.val) ^ numChains
      = ∏ _i : ChainIndex, ∑ d : Digit, B ^ d.val := by
    rw [Finset.prod_const, hcard]
  rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- The number of codewords of digit sum `s`. -/
def codeCount (s : Nat) : Nat := (Finset.univ.filter (fun x : Encoding => TargetSum.sum x = s)).card

theorem sum_le (x : Encoding) : TargetSum.sum x ≤ numChains * (chainLength - 1) := by
  have h : TargetSum.sum x ≤ ∑ _i : ChainIndex, (chainLength - 1) :=
    Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (x i).isLt)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

theorem sum_lt_721 (x : Encoding) : TargetSum.sum x < 721 := by
  have h := sum_le x
  rw [numChains_eq, chainLength_eq] at h
  omega

theorem sum_encoding_pow (B : Nat) :
    ∑ x : Encoding, B ^ (TargetSum.sum x) = ∑ s ∈ range 721, codeCount s * B ^ s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := TargetSum.sum) (t := range 721)
    (fun x _ => Finset.mem_range.mpr (sum_lt_721 x)) (fun x => B ^ (TargetSum.sum x))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, codeCount, smul_eq_mul]

theorem chainLength_pow_numChains : chainLength ^ numChains = 2 ^ (numChains * winternitzBits) := by
  rw [chainLength, ← pow_mul, Nat.mul_comm]

theorem numChains_mul_winternitzBits_le : numChains * winternitzBits ≤ 192 := by
  rw [numChains_eq, winternitzBits_eq]
  decide

theorem codeCount_lt_base (s : Nat) : codeCount s < base := by
  have h : codeCount s ≤ Fintype.card Encoding := Finset.card_filter_le _ _
  have hcard : Fintype.card Encoding = 2 ^ (numChains * winternitzBits) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, chainLength_pow_numChains]
  rw [hcard] at h
  exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide)
    (Nat.lt_of_le_of_lt numChains_mul_winternitzBits_le (by decide)))

theorem codeCount_target :
    codeCount targetSum
      = (∑ j ∈ range chainLength, base ^ j) ^ numChains / base ^ targetSum % base := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => base ^ j) chainLength, weight_pow, sum_encoding_pow]
  exact (digit_of_sum base (by decide) codeCount codeCount_lt_base 721 targetSum (by rw [targetSum_eq]; decide)).symm

set_option exponentiation.threshold 1024 in
/-- The code has at least `2^(4 v - 15)` of the `2^(4 v)` words. -/
theorem two_pow_le_codeCount : 2 ^ (numChains * winternitzBits - 15) ≤ codeCount targetSum := by
  rw [codeCount_target, Nat.geomSum_eq (by decide)]
  rw [winternitzBits_eq, chainLength_eq, numChains_eq,
    targetSum_eq]
  decide

theorem sum_digits_lt (B : Nat) (hB : 0 < B) (v : Nat → Nat) (hv : ∀ j, v j < B) :
    ∀ n, ∑ j ∈ range n, v j * B ^ j < B ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hle : v n * B ^ n ≤ (B - 1) * B ^ n :=
        Nat.mul_le_mul_right _ (by have := hv n; omega)
      have : B ^ n * B = (B - 1) * B ^ n + B ^ n := by
        cases B with
        | zero => omega
        | succ b => simp; ring
      omega

theorem sum_digits_eq_mod (B a : Nat) : ∀ n, ∑ k ∈ range n, (a / B ^ k % B) * B ^ k = a % B ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
      ring

theorem eq_of_digits_eq (B : Nat) {a b n : Nat} (ha : a < B ^ n) (hb : b < B ^ n)
    (h : ∀ k < n, a / B ^ k % B = b / B ^ k % B) : a = b := by
  have ea := sum_digits_eq_mod B a n
  have eb := sum_digits_eq_mod B b n
  rw [Nat.mod_eq_of_lt ha] at ea
  rw [Nat.mod_eq_of_lt hb] at eb
  exact ea.symm.trans ((Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]).trans eb)

def digit (x : Encoding) (j : Nat) : Nat :=
  if h : j < numChains then (x ⟨j, h⟩).val else 0

theorem digit_lt (x : Encoding) (j : Nat) : digit x j < chainLength := by
  unfold digit
  split
  · exact (x _).isLt
  · exact Nat.two_pow_pos _

/-! ### The number of a hash output -/

theorem outputValue_eq (u : HashOutput) :
    outputValue u = ∑ k ∈ range 32, (u.toNat / 256 ^ (31 - k) % 256) * 256 ^ k := by
  have h := Finset.sum_range_reflect (fun k => (u.toNat / 256 ^ (31 - k) % 256) * 256 ^ k) 32
  rw [← h, outputValue]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 32 := Finset.mem_range.mp hj
  have e1 : 31 - (32 - 1 - j) = j := by omega
  have e2 : 32 - 1 - j = 31 - j := by omega
  rw [e1, e2]

theorem outputValue_lt (u : HashOutput) : outputValue u < 256 ^ 32 := by
  rw [outputValue_eq]
  exact sum_digits_lt 256 (by decide) (fun k => u.toNat / 256 ^ (31 - k) % 256)
    (fun k => Nat.mod_lt _ (by decide)) 32

theorem outputValue_byte (u : HashOutput) {k : Nat} (hk : k < 32) :
    outputValue u / 256 ^ k % 256 = u.toNat / 256 ^ (31 - k) % 256 := by
  rw [outputValue_eq]
  exact digit_of_sum 256 (by decide) (fun k => u.toNat / 256 ^ (31 - k) % 256)
    (fun k => Nat.mod_lt _ (by decide)) 32 k hk

theorem two_pow_sub_digestBits : (2 : Nat) ^ (256 - digestBits) = 256 ^ (32 - hashBytes) := by
  have hn := hashBytes_eq
  rw [show digestBits = 8 * hashBytes from rfl, show 256 - 8 * hashBytes = 8 * (32 - hashBytes) by omega,
    pow_mul]
  norm_num

theorem truncateHash_eq_of_value {u u' : HashOutput}
    (h : outputValue u / 2 ^ (256 - digestBits) = outputValue u' / 2 ^ (256 - digestBits)) :
    truncateHash u = truncateHash u' := by
  apply BitVec.eq_of_toNat_eq
  have hn := hashBytes_eq
  have hpow : (2 : Nat) ^ digestBits = 256 ^ hashBytes := by
    rw [show digestBits = 8 * hashBytes from rfl, pow_mul]
    norm_num
  have htr : ∀ w : HashOutput, (truncateHash w).toNat = w.toNat % 256 ^ hashBytes := by
    intro w
    show (w.extractLsb' 0 digestBits).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hpow]
  have key : ∀ (w : HashOutput) (j : Nat), j < hashBytes → w.toNat / 256 ^ j % 256 =
      outputValue w / 2 ^ (256 - digestBits) / 256 ^ (hashBytes - 1 - j) % 256 := by
    intro w j hj
    have hb := outputValue_byte w (k := 31 - j) (by omega)
    rw [show 31 - (31 - j) = j by omega] at hb
    rw [← hb, Nat.div_div_eq_div_mul, two_pow_sub_digestBits, ← pow_add,
      show 32 - hashBytes + (hashBytes - 1 - j) = 31 - j by omega]
  rw [htr u, htr u', ← sum_digits_eq_mod 256 u.toNat hashBytes, ← sum_digits_eq_mod 256 u'.toNat hashBytes]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [key u j (Finset.mem_range.mp hj), key u' j (Finset.mem_range.mp hj), h]

/-! ### The randomizer: the first `n` bytes of an output as a big-endian integer -/

/-- A hash value with its `n` bytes in the reverse order. -/
def reverseBytes (value : Digest) : Digest :=
  BitVec.ofNat digestBits
    (∑ k ∈ range hashBytes, (value.toNat / 256 ^ (hashBytes - 1 - k) % 256) * 256 ^ k)

theorem two_pow_digestBits_eq : (2 : Nat) ^ digestBits = 256 ^ hashBytes := by
  rw [show digestBits = 8 * hashBytes from rfl, pow_mul]
  norm_num

theorem reverseBytes_toNat (value : Digest) :
    (reverseBytes value).toNat =
      ∑ k ∈ range hashBytes, (value.toNat / 256 ^ (hashBytes - 1 - k) % 256) * 256 ^ k := by
  rw [reverseBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [two_pow_digestBits_eq]
  exact sum_digits_lt 256 (by decide) (fun k => value.toNat / 256 ^ (hashBytes - 1 - k) % 256)
    (fun k => Nat.mod_lt _ (by decide)) hashBytes

theorem reverseBytes_byte (value : Digest) {k : Nat} (hk : k < hashBytes) :
    (reverseBytes value).toNat / 256 ^ k % 256 = value.toNat / 256 ^ (hashBytes - 1 - k) % 256 := by
  rw [reverseBytes_toNat]
  exact digit_of_sum 256 (by decide) (fun k => value.toNat / 256 ^ (hashBytes - 1 - k) % 256)
    (fun k => Nat.mod_lt _ (by decide)) hashBytes k hk

theorem reverseBytes_reverseBytes (value : Digest) : reverseBytes (reverseBytes value) = value := by
  apply BitVec.eq_of_toNat_eq
  rw [reverseBytes_toNat]
  have h : ∑ k ∈ range hashBytes,
      ((reverseBytes value).toNat / 256 ^ (hashBytes - 1 - k) % 256) * 256 ^ k =
      ∑ k ∈ range hashBytes, (value.toNat / 256 ^ k % 256) * 256 ^ k :=
    Finset.sum_congr rfl fun k hk => by
      have hk' := Finset.mem_range.mp hk
      rw [reverseBytes_byte value (by omega), show hashBytes - 1 - (hashBytes - 1 - k) = k by omega]
  rw [h, sum_digits_eq_mod, ← two_pow_digestBits_eq, Nat.mod_eq_of_lt value.isLt]

/-- The first `n` bytes of an output as a big-endian integer: its hash value, bytes reversed. -/
theorem truncateHashBE_eq (u : HashOutput) : truncateHashBE u = reverseBytes (truncateHash u) := by
  apply BitVec.eq_of_toNat_eq
  have hn := hashBytes_eq
  have hlt : outputValue u / 2 ^ (256 - digestBits) < 256 ^ hashBytes := by
    rw [two_pow_sub_digestBits, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show hashBytes + (32 - hashBytes) = 32 by omega]
    exact outputValue_lt u
  have hT : (truncateHash u).toNat = u.toNat % 256 ^ hashBytes := by
    show (u.extractLsb' 0 digestBits).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, two_pow_digestBits_eq]
  rw [truncateHashBE, BitVec.toNat_ofNat, show hashOutputBits = 256 from rfl,
    Nat.mod_eq_of_lt (by rw [two_pow_digestBits_eq]; exact hlt), reverseBytes_toNat]
  refine eq_of_digits_eq 256 hlt (sum_digits_lt 256 (by decide) _
    (fun k => Nat.mod_lt _ (by decide)) hashBytes) fun k hk => ?_
  rw [digit_of_sum 256 (by decide)
    (fun k => (truncateHash u).toNat / 256 ^ (hashBytes - 1 - k) % 256)
    (fun k => Nat.mod_lt _ (by decide)) hashBytes k hk]
  rw [two_pow_sub_digestBits, Nat.div_div_eq_div_mul, ← pow_add, outputValue_byte u (by omega),
    show 31 - (32 - hashBytes + k) = hashBytes - 1 - k by omega, hT]
  have hsplit : (256 : Nat) ^ hashBytes = 256 ^ (hashBytes - 1 - k) * 256 ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self, pow_succ, Nat.mod_mul_left_mod]

/-- The digits of an output are the base-`w` digits of the top `4 v` bits of its number. -/
theorem outputEncoding_val (u : HashOutput) (i : ChainIndex) :
    (outputEncoding u i).val =
      outputValue u / 2 ^ (256 - numChains * winternitzBits) / chainLength ^ (numChains - 1 - i.val) %
        chainLength := by
  have hi := i.isLt
  have hle := numChains_mul_winternitzBits_le
  have h1 : winternitzBits * (i.val + 1) + winternitzBits * (numChains - 1 - i.val) =
      numChains * winternitzBits := by
    rw [← Nat.mul_add, Nat.mul_comm]
    congr 1
    omega
  have hexp : 256 - winternitzBits * (i.val + 1) =
      256 - numChains * winternitzBits + winternitzBits * (numChains - 1 - i.val) := by omega
  show outputValue u / 2 ^ (256 - winternitzBits * (i.val + 1)) % chainLength = _
  rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, pow_mul]
  rfl

theorem outputValue_top_eq {u u' : HashOutput} (h : outputEncoding u = outputEncoding u') :
    outputValue u / 2 ^ (256 - numChains * winternitzBits) =
      outputValue u' / 2 ^ (256 - numChains * winternitzBits) := by
  have hle := numChains_mul_winternitzBits_le
  have hlt : ∀ w : HashOutput,
      outputValue w / 2 ^ (256 - numChains * winternitzBits) < chainLength ^ numChains := by
    intro w
    rw [chainLength_pow_numChains, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show numChains * winternitzBits + (256 - numChains * winternitzBits) = 256 by omega,
      show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num]
    exact outputValue_lt w
  refine eq_of_digits_eq chainLength (hlt u) (hlt u') fun k hk => ?_
  have e := congrArg (fun x : Encoding => (x ⟨numChains - 1 - k, by omega⟩).val) h
  simp only [outputEncoding_val] at e
  rwa [show numChains - 1 - (numChains - 1 - k) = k by omega] at e

/-- Two outputs with the same digits have the same hash value, since `8 n ≤ 4 v`. -/
theorem truncateHash_eq_of_outputEncoding {u u' : HashOutput} (h : outputEncoding u = outputEncoding u') :
    truncateHash u = truncateHash u' := by
  apply truncateHash_eq_of_value
  have hD := numChains_mul_winternitzBits
  have hle := numChains_mul_winternitzBits_le
  have key : ∀ w : HashOutput, outputValue w / 2 ^ (256 - digestBits) =
      outputValue w / 2 ^ (256 - numChains * winternitzBits) /
        2 ^ (numChains * winternitzBits - digestBits) := by
    intro w
    rw [Nat.div_div_eq_div_mul, ← pow_add,
      show 256 - numChains * winternitzBits + (numChains * winternitzBits - digestBits) = 256 - digestBits
        by omega]
  rw [key u, key u', outputValue_top_eq h]

/-! ### The outputs of a word -/

/-- The output whose number is `N`, for `N < 2^256`. -/
def ofValue (N : Nat) : HashOutput :=
  BitVec.ofNat hashOutputBits (∑ j ∈ range 32, (N / 256 ^ (31 - j) % 256) * 256 ^ j)

theorem outputValue_ofValue {N : Nat} (hN : N < 256 ^ 32) : outputValue (ofValue N) = N := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range 32, (N / 256 ^ (31 - j) % 256) * 256 ^ j := ⟨_, rfl⟩
  have hlt : S < 2 ^ 256 := by
    rw [hS, show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num]
    exact sum_digits_lt 256 (by decide) (fun j => N / 256 ^ (31 - j) % 256)
      (fun j => Nat.mod_lt _ (by decide)) 32
  have htoNat : (ofValue N).toNat = S := by
    rw [ofValue, ← hS, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  have hbyte : ∀ j < 32, S / 256 ^ j % 256 = N / 256 ^ (31 - j) % 256 := fun j hj => by
    rw [hS]
    exact digit_of_sum 256 (by decide) (fun j => N / 256 ^ (31 - j) % 256)
      (fun j => Nat.mod_lt _ (by decide)) 32 j hj
  have h1 : outputValue (ofValue N) = ∑ j ∈ range 32, (N / 256 ^ (31 - j) % 256) * 256 ^ (31 - j) := by
    rw [outputValue, htoNat]
    exact Finset.sum_congr rfl fun j hj => by rw [hbyte j (Finset.mem_range.mp hj)]
  have h2 : ∑ j ∈ range 32, (N / 256 ^ (31 - j) % 256) * 256 ^ (31 - j) =
      ∑ k ∈ range 32, (N / 256 ^ k % 256) * 256 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => (N / 256 ^ k % 256) * 256 ^ k) 32]
  rw [h1, h2, sum_digits_eq_mod, Nat.mod_eq_of_lt hN]

/-- The digits as one number in base `w`, the first digit the most significant. -/
def wordValue (x : Encoding) : Nat := ∑ k ∈ range numChains, digit x (numChains - 1 - k) * chainLength ^ k

theorem wordValue_lt (x : Encoding) : wordValue x < chainLength ^ numChains :=
  sum_digits_lt chainLength (Nat.two_pow_pos _) (fun k => digit x (numChains - 1 - k))
    (fun _ => digit_lt x _) numChains

/-- The output with the digits `x`, then the bits of `r`. -/
def outputOf (x : Encoding) (r : Nat) : HashOutput :=
  ofValue (wordValue x * 2 ^ (256 - numChains * winternitzBits) + r)

theorem outputValue_outputOf (x : Encoding) {r : Nat} (hr : r < 2 ^ (256 - numChains * winternitzBits)) :
    outputValue (outputOf x r) = wordValue x * 2 ^ (256 - numChains * winternitzBits) + r := by
  apply outputValue_ofValue
  have hle := numChains_mul_winternitzBits_le
  have hw := wordValue_lt x
  rw [chainLength_pow_numChains] at hw
  calc wordValue x * 2 ^ (256 - numChains * winternitzBits) + r
      < (wordValue x + 1) * 2 ^ (256 - numChains * winternitzBits) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hr _
    _ ≤ 2 ^ (numChains * winternitzBits) * 2 ^ (256 - numChains * winternitzBits) :=
        Nat.mul_le_mul_right _ hw
    _ = 256 ^ 32 := by
        rw [← pow_add, show numChains * winternitzBits + (256 - numChains * winternitzBits) = 256 by omega]
        norm_num

theorem outputEncoding_outputOf (x : Encoding) {r : Nat}
    (hr : r < 2 ^ (256 - numChains * winternitzBits)) : outputEncoding (outputOf x r) = x := by
  funext i
  apply Fin.ext
  have hi := i.isLt
  have hd := digit_of_sum chainLength (Nat.two_pow_pos _) (fun k => digit x (numChains - 1 - k))
    (fun _ => digit_lt x _) numChains (numChains - 1 - i.val) (by omega)
  beta_reduce at hd
  rw [show numChains - 1 - (numChains - 1 - i.val) = i.val by omega] at hd
  rw [outputEncoding_val, outputValue_outputOf x hr, Nat.mul_comm (wordValue x),
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.add_zero, wordValue, hd, digit,
    dite_eq_left hi]

theorem decodeOutput_outputOf (x : Encoding) (hx : Valid x) {r : Nat}
    (hr : r < 2 ^ (256 - numChains * winternitzBits)) : decodeOutput (outputOf x r) = some x := by
  rw [decodeOutput, outputEncoding_outputOf x hr, ite_eq_left hx]

/-- The hash value of the outputs that decode to `x`. -/
def pack (x : Encoding) : Digest := truncateHash (outputOf x 0)

theorem truncateHash_of_decode {u : HashOutput} {x : Encoding} (h : decodeOutput u = some x) :
    truncateHash u = pack x := by
  have hx : outputEncoding u = x := by
    unfold decodeOutput at h
    split at h
    · exact Option.some.inj h
    · simp at h
  exact truncateHash_eq_of_outputEncoding (hx.trans (outputEncoding_outputOf x (Nat.two_pow_pos _)).symm)

/-! ### The digit order, pinned on values

The first bytes `0xB1`, `0x40` give the digits 11, 1, 4, 0; byte 17, `0x5A`, the last two, 5 and 10. -/

example :
    (@outputEncoding (.hyper18 28 3 5 10 16 10 1) 0x5A00000000000000000000000000000040B1#256 ⟨0, by decide⟩).val = 11 ∧
    (@outputEncoding (.hyper18 28 3 5 10 16 10 1) 0x5A00000000000000000000000000000040B1#256 ⟨1, by decide⟩).val = 1 ∧
    (@outputEncoding (.hyper18 28 3 5 10 16 10 1) 0x5A00000000000000000000000000000040B1#256 ⟨2, by decide⟩).val = 4 ∧
    (@outputEncoding (.hyper18 28 3 5 10 16 10 1) 0x5A00000000000000000000000000000040B1#256 ⟨3, by decide⟩).val = 0 ∧
    (@outputEncoding (.hyper18 28 3 5 10 16 10 1) 0x5A00000000000000000000000000000040B1#256 ⟨33, by decide⟩).val = 0 ∧
    (@outputEncoding (.hyper18 28 3 5 10 16 10 1) 0x5A00000000000000000000000000000040B1#256 ⟨34, by decide⟩).val = 5 ∧
    (@outputEncoding (.hyper18 28 3 5 10 16 10 1) 0x5A00000000000000000000000000000040B1#256 ⟨35, by decide⟩).val = 10 := by
  decide +kernel

theorem two_pow_le_card_accepting :
    2 ^ (256 - 15) ≤ (Finset.univ.filter fun u : HashOutput => (decodeOutput u).isSome).card := by
  have hle := numChains_mul_winternitzBits_le
  have hge := numChains_mul_winternitzBits
  have hD := digestBits_eq
  have hS : ((Finset.univ.filter fun x : Encoding => TargetSum.sum x = targetSum) ×ˢ
      (Finset.univ : Finset (Fin (2 ^ (256 - numChains * winternitzBits))))).card =
      codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rfl
  have hinj : ((Finset.univ.filter fun x : Encoding => TargetSum.sum x = targetSum) ×ˢ
      (Finset.univ : Finset (Fin (2 ^ (256 - numChains * winternitzBits))))).card ≤
      (Finset.univ.filter fun u : HashOutput => (decodeOutput u).isSome).card := by
    apply Finset.card_le_card_of_injOn (fun p => outputOf p.1 p.2.val)
    · intro p hp
      have hvalid : Valid p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      simp [decodeOutput_outputOf p.1 hvalid p.2.isLt]
    · intro p _ q _ heq
      have heq' : outputOf p.1 p.2.val = outputOf q.1 q.2.val := heq
      have e1 := congrArg outputEncoding heq'
      rw [outputEncoding_outputOf _ p.2.isLt, outputEncoding_outputOf _ q.2.isLt] at e1
      have e2 := congrArg outputValue heq'
      rw [outputValue_outputOf _ p.2.isLt, outputValue_outputOf _ q.2.isLt, e1] at e2
      exact Prod.ext e1 (Fin.ext (Nat.add_left_cancel e2))
  calc 2 ^ (256 - 15)
      = 2 ^ (numChains * winternitzBits - 15) * 2 ^ (256 - numChains * winternitzBits) := by
        rw [← pow_add, show numChains * winternitzBits - 15 + (256 - numChains * winternitzBits) = 256 - 15
          by omega]
    _ ≤ codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) :=
        Nat.mul_le_mul_right _ two_pow_le_codeCount
    _ = _ := hS.symm
    _ ≤ _ := hinj

/-- A valid encoding whose digits are all at most those of another valid encoding is that encoding. -/
theorem encoding_antichain {x y : Encoding} (hx : Valid x) (hy : Valid y)
    (hle : ∀ i, (x i).val ≤ (y i).val) : x = y := by
  have hsum : TargetSum.sum x = TargetSum.sum y := hx.trans hy.symm
  funext i
  refine Fin.ext (le_antisymm (hle i) ?_)
  by_contra hnot
  have hstrict : (x i).val < (y i).val := by omega
  have : TargetSum.sum x < TargetSum.sum y :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hstrict⟩
  omega

/-- The chain steps of a verifier, `v (w - 1) - T`: 200. -/
def verifierChainSteps : Nat := numChains * (chainLength - 1) - targetSum

/-- A valid encoding leaves exactly `v (w - 1) - T` chain steps to its verifier. -/
theorem verification_chain_steps (word : Encoding) (hword : Valid word) :
    (∑ i : ChainIndex, (chainLength - 1 - (word i).val)) = verifierChainSteps := by
  have hle : ∀ i ∈ (Finset.univ : Finset ChainIndex), (word i).val ≤ chainLength - 1 :=
    fun i _ => Nat.le_of_lt_succ (by have := (word i).isLt; have := chainLength_ge; omega)
  rw [Finset.sum_tsub_distrib Finset.univ hle,
    show (∑ i : ChainIndex, (word i).val) = targetSum from hword]
  simp [verifierChainSteps]

end leanSphincs.Completeness
