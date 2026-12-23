module

public import ProverAsm.Model.KeccakGkr.Witness.Footprint
public import ProverAsm.Model.KeccakGkr.Witness.Bits

/-!
# A block's rounds are Keccak-f's

The sliced buffers of `block` hold, bit `b` of word `8j + w`, position `j` of instance `64w + b`
(`Sliced`). Here:

* `sliceIn_sliced`: the input state, sliced;
* `linear_at`: `positions::linear` at a position, θ's sum of the source and two column parities;
* `linearB_sliced`, `chiIota_sliced`: the linear map and χ then ι of a round, on sliced states;
* `linearB_congr`, `chi_congr`, `iota_congr`: a round reads only the buffers' `12800` words;
* `states_sliced`, `image_sliced`: round `r`'s state is `r` rounds of Keccak-f of each instance,
  its stored image the state χ is applied to (the input for `r = 0`);
* `commitRows_eq`: a commit's rows are lanes of a segment's starting state.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-- Instance `x` of a block's inputs, the all-zero state past them. -/
def inputOf (inputs : Array KeccakState) (x : Nat) : KeccakState := inputs[x]?.getD zeroState

theorem lane_zeroState (l : Nat) : Keccak.lane zeroState l = 0 := by
  unfold Keccak.lane zeroState
  rw [Vector.toArray_replicate, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem inputLane_eq (inputs : Array KeccakState) (k lane : Nat) :
    inputLane inputs k lane = Keccak.lane (inputOf inputs k) lane := by
  unfold inputLane inputOf
  cases inputs[k]? <;> simp [lane_zeroState]

/-- `st` holds the states `f` sliced: bit `b` of word `8j + w` is position `j` of instance
`64w + b`. -/
def Sliced (st : Buf) (f : Nat → KeccakState) : Prop :=
  ∀ j < 1600, ∀ w < 8, ∀ b < 64, (st (8 * j + w)).toBitVec.getLsbD b = bitOf (f (64 * w + b)) j

/-! ## The input state -/

theorem sliceIn_sliced (inputs : Array KeccakState) : Sliced (sliceIn inputs) (inputOf inputs) := by
  intro j hj w hw b hb
  have hW : Writes (fun p ↦ ∃ lane < 25, ∃ w < 8, ∃ z < 64, p = 8 * (64 * lane + z) + w)
      (fun p ↦ transpose64 (fun i ↦ inputLane inputs (64 * (p % 8) + i) (p / 8 / 64)) (p / 8 % 64))
      (fun b ↦ (List.range 25).foldl (fun st lane ↦ (List.range 8).foldl (fun st w ↦
        (List.range 64).foldl (fun st z ↦ upd st (8 * (64 * lane + z) + w)
          (transpose64 (fun i ↦ inputLane inputs (64 * w + i) lane) z)) st) st) b) := by
    refine (Writes.range _ _ 25 fun lane hl ↦ (Writes.range _ _ 8 fun w hw ↦
      writes_range_upd 64 _ _ fun z hz ↦ ?_)).congr fun p ↦ Iff.rfl
    rw [show (8 * (64 * lane + z) + w) % 8 = w by omega,
      show (8 * (64 * lane + z) + w) / 8 / 64 = lane by omega,
      show (8 * (64 * lane + z) + w) / 8 % 64 = z by omega]
  have h := hW.hit (fun _ ↦ 0) (p := 8 * j + w) ⟨j / 64, by omega, w, hw, j % 64, by omega, by omega⟩
  have e : sliceIn inputs = (List.range 25).foldl (fun st lane ↦ (List.range 8).foldl (fun st w ↦
      (List.range 64).foldl (fun st z ↦ upd st (8 * (64 * lane + z) + w)
        (transpose64 (fun i ↦ inputLane inputs (64 * w + i) lane) z)) st) st) (fun _ ↦ 0) := rfl
  rw [e, h, show (8 * j + w) % 8 = w by omega, show (8 * j + w) / 8 = j by omega,
    bit_transpose64 _ _ hb, inputLane_eq]
  rfl

/-! ## The linear map -/

/-- θ's column `x` at slice `z`, folded as `positions::linear` does. -/
def colXor {T : Type} (xor : T → T → T) (a : Nat → T) (x z : Nat) : T :=
  xor (xor (xor (xor (a (64 * x + z)) (a (64 * (x + 5) + z))) (a (64 * (x + 10) + z)))
    (a (64 * (x + 15) + z))) (a (64 * (x + 20) + z))

/-- `positions::linear`'s column parities `c`. -/
def linC {T : Type} (xor : T → T → T) (zero : T) (a : Nat → T) : Nat → T :=
  (List.range 5).foldl (fun c x ↦ (List.range 64).foldl (fun c z ↦
    upd c (64 * x + z) ((List.range' 1 4).foldl (fun acc y ↦ xor acc (a (64 * (x + 5 * y) + z)))
      (a (64 * x + z)))) c) (fun _ ↦ zero)

/-- `positions::linear`'s θ terms `d`. -/
def linD {T : Type} (xor : T → T → T) (zero : T) (c : Nat → T) : Nat → T :=
  (List.range 5).foldl (fun d x ↦ (List.range 64).foldl (fun d z ↦
    upd d (64 * x + z) (xor (c (64 * ((x + 4) % 5) + z)) (c (64 * ((x + 1) % 5) + (z + 63) % 64))))
      d) (fun _ ↦ zero)

/-- `positions::linear`'s stores. -/
def linOut {T : Type} (xor : T → T → T) (a d out : Nat → T) : Nat → T :=
  (List.range 25).foldl (fun out lane ↦ (List.range 64).foldl (fun out z ↦
    upd out (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64)
      (xor (a (64 * lane + z)) (d (64 * (lane % 5) + z)))) out) out

theorem linear_eq_parts {T : Type} (xor : T → T → T) (zero : T) (a out : Nat → T) :
    linear xor zero a out = linOut xor a (linD xor zero (linC xor zero a)) out := rfl

theorem linC_at {T : Type} (xor : T → T → T) (zero : T) (a : Nat → T) {x z : Nat} (hx : x < 5)
    (hz : z < 64) : linC xor zero a (64 * x + z) = colXor xor a x z := by
  have hW : Writes (fun p ↦ ∃ x < 5, ∃ z < 64, p = 64 * x + z)
      (fun p ↦ colXor xor a (p / 64) (p % 64)) (fun c ↦ (List.range 5).foldl (fun c x ↦
        (List.range 64).foldl (fun c z ↦ upd c (64 * x + z)
          ((List.range' 1 4).foldl (fun acc y ↦ xor acc (a (64 * (x + 5 * y) + z)))
            (a (64 * x + z)))) c) c) :=
    (Writes.range _ _ 5 fun x hx ↦ writes_range_upd 64 _ _ fun z hz ↦ by
      rw [show (64 * x + z) / 64 = x by omega, show (64 * x + z) % 64 = z by omega]
      rfl).congr fun p ↦ Iff.rfl
  rw [linC, hW.hit _ ⟨x, hx, z, hz, rfl⟩, show (64 * x + z) / 64 = x by omega,
    show (64 * x + z) % 64 = z by omega]

theorem linD_at {T : Type} (xor : T → T → T) (zero : T) (c : Nat → T) {x z : Nat} (hx : x < 5)
    (hz : z < 64) : linD xor zero c (64 * x + z) =
      xor (c (64 * ((x + 4) % 5) + z)) (c (64 * ((x + 1) % 5) + (z + 63) % 64)) := by
  have hW : Writes (fun p ↦ ∃ x < 5, ∃ z < 64, p = 64 * x + z)
      (fun p ↦ xor (c (64 * ((p / 64 + 4) % 5) + p % 64))
        (c (64 * ((p / 64 + 1) % 5) + (p % 64 + 63) % 64)))
      (fun d ↦ (List.range 5).foldl (fun d x ↦ (List.range 64).foldl (fun d z ↦
        upd d (64 * x + z) (xor (c (64 * ((x + 4) % 5) + z))
          (c (64 * ((x + 1) % 5) + (z + 63) % 64)))) d) d) :=
    (Writes.range _ _ 5 fun x hx ↦ writes_range_upd 64 _ _ fun z hz ↦ by
      rw [show (64 * x + z) / 64 = x by omega, show (64 * x + z) % 64 = z by omega]).congr
      fun p ↦ Iff.rfl
  rw [linD, hW.hit _ ⟨x, hx, z, hz, rfl⟩, show (64 * x + z) / 64 = x by omega,
    show (64 * x + z) % 64 = z by omega]

theorem linOut_at {T : Type} (xor : T → T → T) (a d out : Nat → T) {p : Nat} (hp : p < 1600) :
    linOut xor a d out p =
      xor (a (rhoPiSrc p)) (d (64 * (rhoPiSrc p / 64 % 5) + rhoPiSrc p % 64)) := by
  have hW : Writes (fun p ↦ ∃ lane < 25, ∃ z < 64,
        p = 64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64)
      (fun p ↦ xor (a (rhoPiSrc p)) (d (64 * (rhoPiSrc p / 64 % 5) + rhoPiSrc p % 64)))
      (linOut xor a d) :=
    (Writes.range _ _ 25 fun lane hl ↦ writes_range_upd 64 _ _ fun z hz ↦ by
      rw [rhoPiSrc_dst hl hz, show (64 * lane + z) / 64 = lane by omega,
        show (64 * lane + z) % 64 = z by omega]).congr fun p ↦ Iff.rfl
  have hs := @rhoPiSrc_lt p
  exact hW.hit _ ⟨rhoPiSrc p / 64, by omega, rhoPiSrc p % 64, by omega, (dst_rhoPiSrc hp).symm⟩

/-- **`positions::linear` at a position**: the source of ρ and π, plus θ's two column
parities. -/
theorem linear_at {T : Type} (xor : T → T → T) (zero : T) (a out : Nat → T) {p : Nat}
    (hp : p < 1600) :
    linear xor zero a out p =
      xor (a (rhoPiSrc p))
        (xor (colXor xor a ((rhoPiSrc p / 64 % 5 + 4) % 5) (rhoPiSrc p % 64))
          (colXor xor a ((rhoPiSrc p / 64 % 5 + 1) % 5) ((rhoPiSrc p % 64 + 63) % 64))) := by
  rw [linear_eq_parts, linOut_at _ _ _ _ hp, linD_at _ _ _ (by omega) (Nat.mod_lt _ (by omega)),
    linC_at _ _ _ (by omega) (Nat.mod_lt _ (by omega)),
    linC_at _ _ _ (by omega) (Nat.mod_lt _ (by omega))]

theorem colXor_xorW (a : Nat → Word) (x z w : Nat) :
    colXor xorW a x z w = a (64 * x + z) w ^^^ a (64 * (x + 5) + z) w ^^^ a (64 * (x + 10) + z) w ^^^
      a (64 * (x + 15) + z) w ^^^ a (64 * (x + 20) + z) w := rfl

/-- **The linear map on sliced states.** -/
theorem linearB_sliced {st : Buf} {f : Nat → KeccakState} (h : Sliced st f) (u : Buf) :
    Sliced (linearB st u) (fun x ↦ Keccak.linear (f x)) := by
  intro j hj w hw b hb
  have hs := @rhoPiSrc_lt j
  have hbit : ∀ q < 1600, (words st q w).toBitVec.getLsbD b = bitOf (f (64 * w + b)) q :=
    fun q hq ↦ h q hq w hw b hb
  simp only [linearB, show (8 * j + w) / 8 = j by omega, show (8 * j + w) % 8 = w by omega]
  rw [linear_at _ _ _ _ hj]
  simp only [xorW, colXor_xorW, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  rw [hbit _ hs, hbit _ (by omega), hbit _ (by omega), hbit _ (by omega), hbit _ (by omega),
    hbit _ (by omega), hbit _ (by omega), hbit _ (by omega), hbit _ (by omega), hbit _ (by omega),
    hbit _ (by omega), bitOf_linear _ hj, thetaB, colB, colB]
  simp only [Bool.xor_assoc]

/-! ## χ and ι -/

theorem chi_at (u st : Buf) {j w : Nat} (hj : j < 1600) (hw : w < 8) :
    chi u st (8 * j + w) =
      u (8 * j + w) ^^^ (~~~ u (8 * keccakAlong j 1 + w) &&& u (8 * keccakAlong j 2 + w)) := by
  have hW : Writes (fun p ↦ ∃ lane < 25, ∃ k < 512, p = 8 * (64 * lane) + k)
      (fun p ↦ u p ^^^ (~~~ u (8 * keccakAlong (64 * (p / 512)) 1 + p % 512) &&&
        u (8 * keccakAlong (64 * (p / 512)) 2 + p % 512))) (chi u) :=
    (Writes.range _ _ 25 fun lane hl ↦ writes_range_upd 512 _ _ fun k hk ↦ by
      rw [show (8 * (64 * lane) + k) / 512 = lane by omega,
        show (8 * (64 * lane) + k) % 512 = k by omega]).congr fun p ↦ Iff.rfl
  rw [hW.hit _ ⟨j / 64, by omega, 8 * (j % 64) + w, by omega, by omega⟩,
    show (8 * j + w) / 512 = j / 64 by omega, show (8 * j + w) % 512 = 8 * (j % 64) + w by omega]
  have e : ∀ k, 8 * keccakAlong (64 * (j / 64)) k + (8 * (j % 64) + w) = 8 * keccakAlong j k + w := by
    intro k
    have := keccakAlong_add (j / 64) k (show j % 64 < 64 by omega)
    rw [show 64 * (j / 64) + j % 64 = j by omega] at this
    omega
  rw [e, e]

/-- A fold that inverts the words of the positions in `l`. -/
theorem foldl_flip (g : UInt64 → UInt64) :
    ∀ l : List Nat, l.Nodup → ∀ (st : Buf) (k : Nat),
      (l.foldl (fun st z ↦ fun k ↦ if k / 8 = z then g (st k) else st k) st) k =
        if k / 8 ∈ l then g (st k) else st k
  | [], _, st, k => by simp
  | z :: l, hl, st, k => by
    rw [List.foldl_cons, foldl_flip g l (List.nodup_cons.1 hl).2]
    have hz := (List.nodup_cons.1 hl).1
    by_cases h1 : k / 8 ∈ l
    · have : k / 8 ≠ z := fun e ↦ hz (e ▸ h1)
      simp [h1, this]
    · by_cases h2 : k / 8 = z
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem rcBit_eq (round : Nat) {z : Nat} (hz : z < 64) :
    rcBit round z = (keccakRC.getD (round - 1) 0).toBitVec.getLsbD z := by
  unfold rcBit
  generalize keccakRC.getD (round - 1) 0 = x
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
  simp [Nat.toUInt64, Nat.mod_eq_of_lt (show z < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt hz, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem iota_at (round : Nat) (st : Buf) {j w : Nat} (hw : w < 8) :
    iota round st (8 * j + w) =
      if j < 64 ∧ (keccakRC.getD (round - 1) 0).toBitVec.getLsbD j then ~~~ st (8 * j + w)
      else st (8 * j + w) := by
  simp only [iota]
  rw [foldl_flip _ _ (List.nodup_range.filter _)]
  simp only [show (8 * j + w) / 8 = j by omega, List.mem_filter, List.mem_range]
  by_cases hj : j < 64
  · rw [rcBit_eq _ hj]
  · simp [hj]

/-! ## A round reads only the buffers' `12800` words -/

theorem eq_slice {k : Nat} (hk : k < 12800) : ∃ j w, j < 1600 ∧ w < 8 ∧ k = 8 * j + w :=
  ⟨k / 8, k % 8, by omega, by omega, by omega⟩

/-- The linear map's words are those of the state's first `12800` words, whatever `u` holds. -/
theorem linearB_congr {st st' : Buf} (h : ∀ k < 12800, st k = st' k) (u u' : Buf) {k : Nat}
    (hk : k < 12800) : linearB st u k = linearB st' u' k := by
  obtain ⟨j, w, hj, hw, rfl⟩ := eq_slice hk
  have hs := @rhoPiSrc_lt j
  simp only [linearB, show (8 * j + w) / 8 = j by omega, show (8 * j + w) % 8 = w by omega]
  rw [linear_at _ _ _ _ hj, linear_at _ _ _ _ hj]
  simp (disch := omega) only [xorW, colXor_xorW, words, h]

/-- χ's words are those of `u`'s first `12800` words, whatever the state holds. -/
theorem chi_congr {u u' : Buf} (h : ∀ k < 12800, u k = u' k) (st st' : Buf) {k : Nat}
    (hk : k < 12800) : chi u st k = chi u' st' k := by
  obtain ⟨j, w, hj, hw, rfl⟩ := eq_slice hk
  have h1 := keccakAlong_lt 1 hj
  have h2 := keccakAlong_lt 2 hj
  rw [chi_at _ _ hj hw, chi_at _ _ hj hw]
  simp (disch := omega) only [h]

/-- ι's words are those of the state's first `12800` words. -/
theorem iota_congr {st st' : Buf} (h : ∀ k < 12800, st k = st' k) (round : Nat) {k : Nat}
    (hk : k < 12800) : iota round st k = iota round st' k := by
  obtain ⟨j, w, hj, hw, rfl⟩ := eq_slice hk
  rw [iota_at _ _ hw, iota_at _ _ hw, h _ hk]

/-- **χ then ι of a round on sliced states.** -/
theorem chiIota_sliced {u st : Buf} {a : Nat → KeccakState}
    (h : Sliced u (fun x ↦ Keccak.linear (a x))) (round : Nat) :
    Sliced (iota round (chi u st)) (fun x ↦ Keccak.round (a x) (keccakRC.getD (round - 1) 0)) := by
  intro j hj w hw b hb
  rw [iota_at _ _ hw, bitOf_round _ _ hj, ← h j hj w hw b hb, ← h _ (keccakAlong_lt 1 hj) w hw b hb,
    ← h _ (keccakAlong_lt 2 hj) w hw b hb]
  have hx : ∀ x : UInt64, (~~~ x).toBitVec.getLsbD b = !x.toBitVec.getLsbD b := fun x ↦ by
    simp [hb]
  split
  · rename_i hc
    rw [hx, chi_at _ _ hj hw]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      hx, hc.1, hc.2, decide_true, Bool.true_and]
    simp
  · rename_i hc
    rw [chi_at _ _ hj hw]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      hx]
    by_cases hj64 : j < 64
    · have : (keccakRC.getD (round - 1) 0).toBitVec.getLsbD j = false := by
        simpa [hj64] using hc
      rw [this]
      simp
    · simp [hj64]

/-! ## The rounds -/

/-- **Round `r`'s state is `r` rounds of Keccak-f**, its `u` the state χ was applied to. -/
theorem states_sliced (inputs : Array KeccakState) : ∀ r ≤ 24,
    Sliced (states inputs r).1 (fun x ↦ roundsOf 0 r (inputOf inputs x)) ∧
      (1 ≤ r → Sliced (states inputs r).2
        (fun x ↦ Keccak.linear (roundsOf 0 (r - 1) (inputOf inputs x))))
  | 0, _ => ⟨sliceIn_sliced inputs, fun h ↦ absurd h (by decide)⟩
  | r + 1, hr => by
    have ih := (states_sliced inputs r (by omega)).1
    have hu := linearB_sliced ih (states inputs r).2
    refine ⟨?_, fun _ ↦ hu⟩
    have := chiIota_sliced hu (r + 1) (st := (states inputs r).1)
    intro j hj w hw b hb
    show _ = bitOf (roundsOf 0 (r + 1) (inputOf inputs (64 * w + b))) j
    rw [roundsOf_succ (by omega), Nat.zero_add]
    exact this j hj w hw b hb

/-- The state round `r` stores: the input for `r = 0`, else the state χ is applied to. -/
def imageState (a : KeccakState) (r : Nat) : KeccakState :=
  if r = 0 then a else Keccak.linear (roundsOf 0 (r - 1) a)

theorem image_sliced (inputs : Array KeccakState) {r : Nat} (hr : r ≤ 24) :
    Sliced (image inputs r) (fun x ↦ imageState (inputOf inputs x) r) := by
  unfold image imageState
  by_cases h : r = 0
  · subst h
    simp only [↓reduceIte]
    exact (states_sliced inputs 0 (by decide)).1
  · simpa [h] using (states_sliced inputs r hr).2 (by omega)

/-- **A commit's rows are lanes of a segment's starting state**: row `k` of the commit of lane
`lane` of segment `m`, instances `64w ..`, is lane `lane` of instance `64w + k` after
`depth · m` rounds. -/
theorem commitRows_eq (depth : Nat) (inputs : Array KeccakState) {m lane w k : Nat}
    (hm : depth * m ≤ 24) (hl : lane < 25) (hw : w < 8) (hk : k < 64) :
    commitRows depth inputs m lane w k =
      Keccak.lane (roundsOf 0 (depth * m) (inputOf inputs (64 * w + k))) lane := by
  apply UInt64.eq_of_bits
  intro b hb
  rw [commitRows, bit_transpose64 _ _ hb, (states_sliced inputs _ hm).1 _ (by omega) w hw k hk,
    bitOf_lane _ _ hb]

end

end ProverAsm.Model.KeccakGkr.Witness
