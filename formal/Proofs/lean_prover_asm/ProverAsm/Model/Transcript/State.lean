module

public import Spec.Verifier.Transcript

/-!
# The prover's Fiat-Shamir state, as the Rust holds it

`FiatShamirState` (`crates/prover/fiat_shamir_prover/src/lib.rs`) on its three fields: `state`, the
next permutation's input (the capacity the last one left, the waiting scalars in the rate, then
zeros), `n_pending`, the number of waiting scalars, and `ground`, the challenge a grind drew. The
methods are written as the Rust writes them: `duplex` permutes, reads the challenge and zeroes the
rate; `absorb` permutes four waiting scalars first and writes the scalar's limbs and its tag over
four lanes; `sample` returns the ground challenge or permutes.

`Holds st sponge` says which sponge of the verifier's transcript (`Spec/Verifier/Transcript.lean`)
the state stands for, and each method keeps it on the sponge the verifier's step gives:
`holds_new` (the seed of `runProof`), `holds_observe` (`absorb` with `dsObserve`), `holds_sample`
(`squeeze`) and `holds_absorbNonce` (`absorbNonce`, the grind's binding step). The statements of the
transcript's machine-code proofs name these sponges (`seeded`, `observed`, `sampled`, `nonceBound`).

`absorb`'s assertion that no grind's challenge waits is left out: it is a precondition of the
callers, which the verifier's runs reject in the same place.
-/

@[expose] public section

namespace ProverAsm.Model.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- `RATE_LANES`: the rate's lanes, four per scalar. -/
abbrev rateLanes : Nat := 4 * rateScalars

/-- `FiatShamirState`: the next permutation's input, the number of waiting scalars and the challenge
a grind drew. -/
structure FsState where
  state : KeccakState
  nPending : Nat
  ground : Option E

/-- The lanes with the rate, lanes `0..RATE_LANES` (`16`), zeroed: `state[..RATE_LANES].fill(0)`. -/
def zeroRate (a : KeccakState) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 16 then 0 else Keccak.lane a i

/-- The lanes with `[c0, c1, c2, tag]` copied over lanes `i..i + 4`: `state[i..i + 4].copy_from_slice`. -/
def writeLanes (a : KeccakState) (i : Nat) (c0 c1 c2 tag : UInt64) : KeccakState :=
  Vector.ofFn fun j ↦
    if j.val = i then c0 else if j.val = i + 1 then c1 else if j.val = i + 2 then c2
    else if j.val = i + 3 then tag else Keccak.lane a j

namespace FsState

/-! The methods over the permutation `π`, `keccak256::keccak_f` (Keccak-f[1600]) in the Rust. -/

variable (π : KeccakState → KeccakState)

/-- `duplex`: permute, read the challenge `[s0 ^ s3, s1 ^ s3, s2]` off the output, zero the rate and
the count. -/
def duplex (fs : FsState) : E × FsState :=
  let s := π fs.state
  let out := E.ofLimbs (K.ofLane (Keccak.lane s 0 ^^^ Keccak.lane s 3))
    (K.ofLane (Keccak.lane s 1 ^^^ Keccak.lane s 3)) (K.ofLane (Keccak.lane s 2))
  (out, { fs with state := zeroRate s, nPending := 0 })

/-- `new`: the IV and the public input copied over lanes `0..8` of the zero state (`seedInput`),
permuted. -/
def new (iv publicInput : Digest256) : FsState :=
  (duplex π ⟨seedInput iv publicInput, 0, none⟩).2

/-- `absorb`: a full queue is permuted first, then the limbs and the tag are written over lanes
`4 n_pending..4 n_pending + 4`. -/
def absorb (fs : FsState) (x : E) (tag : UInt64) : FsState :=
  let fs := if fs.nPending = rateScalars then (duplex π fs).2 else fs
  let i := 4 * fs.nPending
  { fs with
    state := writeLanes fs.state i (x.limb 0).lane (x.limb 1).lane (x.limb 2).lane tag
    nPending := fs.nPending + 1 }

/-- `observe`: absorb with the tag of a sent scalar, `DS_OBSERVE`. -/
def observe (fs : FsState) (x : E) : FsState := absorb π fs x dsObserve.toUInt64

/-- `sample`: the ground challenge if one waits (`ground.take()`), else a permutation of its own. -/
def sample (fs : FsState) : E × FsState :=
  match fs.ground with
  | some c => (c, { fs with ground := none })
  | none => duplex π fs

/-- `sample_vec`: `n` challenges, in order. -/
def sampleVec (fs : FsState) : Nat → List E × FsState
  | 0 => ([], fs)
  | n + 1 =>
    let (c, fs) := sample π fs
    let (cs, fs) := sampleVec fs n
    (c :: cs, fs)

/-- The binding step of `grind` once its nonce is found: absorb the nonce with `DS_POW_NONCE`,
permute, and keep the permutation's challenge for the next `sample`. -/
def absorbNonce (fs : FsState) (nonce : UInt64) : FsState :=
  let (c, fs) := duplex π (absorb π fs (E.ofLimbs (K.ofLane nonce) 0 0) dsPowNonce.toUInt64)
  { fs with ground := some c }

end FsState

/-! ## The sponge a state stands for -/

/-- **What the prover's state holds of a sponge.** `state` is the next permutation's input
(`duplexInput`), `nPending` counts the waiting scalars, at most `rateScalars`, and `ground` is the
challenge a grind drew. The rate of the sponge's state is not held: a challenge is read from it
before the next scalar overwrites it. -/
structure Holds (fs : FsState) (sponge : Sponge) : Prop where
  state : fs.state = duplexInput sponge
  nPending : fs.nPending = sponge.pending.length
  bound : sponge.pending.length ≤ rateScalars
  ground : fs.ground = sponge.ground

theorem lane_ofFn (f : Fin 25 → UInt64) {i : Nat} (hi : i < 25) :
    Keccak.lane (Vector.ofFn f) i = f ⟨i, hi⟩ := by
  simp [Keccak.lane, hi]

theorem duplexInput_nil (state : KeccakState) (ground : Option E) :
    duplexInput ⟨state, [], ground⟩ = zeroRate state := by
  simp [duplexInput, zeroRate, pendingLanes]

theorem length_pendingLanes (pending : List (E × Nat)) :
    (pendingLanes pending).length = 4 * pending.length := by
  induction pending with
  | nil => rfl
  | cons p ps ih =>
    change (_ ++ pendingLanes ps).length = _
    rw [List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

theorem pendingLanes_snoc (pending : List (E × Nat)) (x : E) (tag : Nat) :
    pendingLanes (pending ++ [(x, tag)]) =
      pendingLanes pending ++ [(x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane, tag.toUInt64] := by
  simp [pendingLanes]

/-- **A scalar joins the queue**: its limbs and its tag are written past the waiting ones. -/
theorem duplexInput_snoc (state : KeccakState) (pending : List (E × Nat)) (ground : Option E)
    (x : E) (tag : Nat) (hlen : pending.length < 4) :
    duplexInput ⟨state, pending ++ [(x, tag)], ground⟩ =
      writeLanes (duplexInput ⟨state, pending, ground⟩) (4 * pending.length) (x.limb 0).lane
        (x.limb 1).lane (x.limb 2).lane tag.toUInt64 := by
  apply Vector.ext
  intro i hi
  have hl := length_pendingLanes pending
  simp only [duplexInput, writeLanes, Vector.getElem_ofFn, pendingLanes_snoc, lane_ofFn _ hi,
    List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h0 : i < 4 * pending.length
  · simp [hl, h0, show i ≠ 4 * pending.length by omega, show i ≠ 4 * pending.length + 1 by omega,
      show i ≠ 4 * pending.length + 2 by omega, show i ≠ 4 * pending.length + 3 by omega]
  · by_cases h1 : i = 4 * pending.length
    · simp [hl, h1, show 4 * pending.length < 16 by omega]
    · by_cases h2 : i = 4 * pending.length + 1
      · simp [hl, h2, show 4 * pending.length + 1 < 16 by omega,
          show ¬ 4 * pending.length + 1 < 4 * pending.length by omega]
      · by_cases h3 : i = 4 * pending.length + 2
        · simp [hl, h3, show 4 * pending.length + 2 < 16 by omega,
            show ¬ 4 * pending.length + 2 < 4 * pending.length by omega]
        · by_cases h4 : i = 4 * pending.length + 3
          · simp [hl, h4, show 4 * pending.length + 3 < 16 by omega,
              show ¬ 4 * pending.length + 3 < 4 * pending.length by omega]
          · have h5 : ∃ k, i - 4 * pending.length = k + 4 := ⟨i - 4 * pending.length - 4, by omega⟩
            obtain ⟨k, hk⟩ := h5
            simp [hl, h0, h1, h2, h3, h4, hk]

/-! ## The methods keep `Holds` -/

variable (π : KeccakState → KeccakState) {fs : FsState} {sponge : Sponge}

/-- `duplex`'s challenge: the output's `challengeOf`. -/
theorem duplex_fst (fs : FsState) : (FsState.duplex π fs).1 = challengeOf (π fs.state) := by
  simp only [FsState.duplex, challengeOf]

/-- `duplex`'s state: the output, its rate zeroed, nothing waiting. -/
theorem duplex_snd (fs : FsState) :
    (FsState.duplex π fs).2 = ⟨zeroRate (π fs.state), 0, fs.ground⟩ := by
  simp only [FsState.duplex]

/-- `duplex` keeps `Holds`, on the verifier's `duplex`, and reads its challenge. -/
theorem holds_duplex (h : Holds fs sponge) :
    (FsState.duplex π fs).1 = challengeOf (π (duplexInput sponge)) ∧
      Holds (FsState.duplex π fs).2 ⟨π (duplexInput sponge), [], sponge.ground⟩ := by
  rw [duplex_fst, duplex_snd, h.state]
  exact ⟨rfl, ⟨(duplexInput_nil _ _).symm, rfl, Nat.zero_le _, h.ground⟩⟩

/-- **`new` holds the seed's sponge**: the permutation of the IV and the public input, nothing
waiting, the sponge the verifier's run starts from. -/
theorem holds_new (iv publicInput : Digest256) :
    Holds (FsState.new π iv publicInput) ⟨π (seedInput iv publicInput), [], none⟩ := by
  rw [FsState.new, duplex_snd]
  exact ⟨(duplexInput_nil _ _).symm, rfl, Nat.zero_le _, rfl⟩

theorem holds_count_eq (h : Holds fs sponge) :
    fs.nPending = rateScalars ↔ sponge.pending.length = rateScalars := by
  rw [h.nPending]

/-- The verifier's `absorb` on a full queue: the four waiting scalars are permuted first. -/
theorem absorb_full (x : E) (tag : Nat) (hfull : sponge.pending.length = rateScalars) :
    Id.run (absorb (m := Id) π sponge x tag) =
      ⟨π (duplexInput sponge), [(x, tag)], sponge.ground⟩ := by
  simp only [absorb, duplex, hfull, ↓reduceIte]
  rfl

/-- The verifier's `absorb` on a queue with room. -/
theorem absorb_room (x : E) (tag : Nat) (hroom : sponge.pending.length ≠ rateScalars) :
    Id.run (absorb (m := Id) π sponge x tag) =
      ⟨sponge.state, sponge.pending ++ [(x, tag)], sponge.ground⟩ := by
  simp only [absorb, hroom, ↓reduceIte]
  rfl

/-- **`absorb` keeps `Holds`**, on the verifier's `absorb`. -/
theorem holds_absorb (h : Holds fs sponge) (x : E) (tag : Nat) :
    Holds (FsState.absorb π fs x tag.toUInt64) (Id.run (absorb (m := Id) π sponge x tag)) := by
  by_cases hn : fs.nPending = rateScalars
  · rw [absorb_full π x tag ((holds_count_eq h).mp hn)]
    simp only [FsState.absorb, hn, ↓reduceIte, duplex_snd]
    refine ⟨?_, rfl, (by decide : 1 ≤ rateScalars), h.ground⟩
    rw [← List.nil_append [(x, tag)], duplexInput_snoc _ _ _ _ _ (by decide), duplexInput_nil,
      h.state]
    rfl
  · have hroom := mt (holds_count_eq h).mpr hn
    have hlt : sponge.pending.length < 4 := Nat.lt_of_le_of_ne h.bound hroom
    rw [absorb_room π x tag hroom]
    simp only [FsState.absorb, hn, ↓reduceIte]
    refine ⟨?_, ?_, ?_, h.ground⟩
    · rw [duplexInput_snoc _ _ _ _ _ hlt, h.state, h.nPending]
    · rw [List.length_append, List.length_singleton, h.nPending]
    · rw [List.length_append, List.length_singleton]; exact hlt

/-- **`observe` is the verifier's `absorb` of a sent scalar.** -/
theorem holds_observe (h : Holds fs sponge) (x : E) :
    Holds (FsState.observe π fs x) (Id.run (absorb (m := Id) π sponge x dsObserve)) :=
  holds_absorb π h x dsObserve

/-- **`sample` is the verifier's `squeeze`**: its challenge and its sponge. -/
theorem holds_sample (h : Holds fs sponge) :
    (FsState.sample π fs).1 = (Id.run (squeeze (m := Id) π sponge)).1 ∧
      Holds (FsState.sample π fs).2 (Id.run (squeeze (m := Id) π sponge)).2 := by
  have hg := h.ground
  cases hs : sponge.ground with
  | some c =>
    rw [hs] at hg
    have hsq : Id.run (squeeze (m := Id) π sponge) = (c, { sponge with ground := none }) := by
      simp only [squeeze, hs]; rfl
    rw [hsq]
    simp only [FsState.sample, hg, true_and]
    exact ⟨h.state, h.nPending, h.bound, rfl⟩
  | none =>
    rw [hs] at hg
    have hsq : Id.run (squeeze (m := Id) π sponge) =
        (challengeOf (π (duplexInput sponge)),
          ⟨π (duplexInput sponge), [], none⟩) := by
      simp only [squeeze, duplex, hs]; rfl
    have hd := holds_duplex π h
    rw [hs] at hd
    rw [hsq]
    simp only [FsState.sample, hg]
    exact hd

/-- **The binding step of `grind` is the verifier's `absorbNonce`** on the scalar whose first limb
is the nonce. -/
theorem holds_absorbNonce (h : Holds fs sponge) (nonce : UInt64) :
    Holds (FsState.absorbNonce π fs nonce)
      (Id.run (absorbNonce (m := Id) π sponge (E.ofLimbs (K.ofLane nonce) 0 0))).2 := by
  have ha := holds_absorb π h (E.ofLimbs (K.ofLane nonce) 0 0) dsPowNonce
  have hd := holds_duplex π ha
  have hn : Id.run (absorbNonce (m := Id) π sponge (E.ofLimbs (K.ofLane nonce) 0 0)) =
      (Keccak.lane (π (duplexInput (Id.run (absorb (m := Id) π sponge
          (E.ofLimbs (K.ofLane nonce) 0 0) dsPowNonce)))) 3,
        ⟨π (duplexInput (Id.run (absorb (m := Id) π sponge
          (E.ofLimbs (K.ofLane nonce) 0 0) dsPowNonce))), [],
          some (challengeOf (π (duplexInput (Id.run (absorb (m := Id) π sponge
            (E.ofLimbs (K.ofLane nonce) 0 0) dsPowNonce)))))⟩) := by
    simp only [absorbNonce, duplex]; rfl
  rw [hn]
  refine ⟨hd.2.state, hd.2.nPending, hd.2.bound, ?_⟩
  simp only [FsState.absorbNonce]
  rw [hd.1]

end ProverAsm.Model.Transcript

end
