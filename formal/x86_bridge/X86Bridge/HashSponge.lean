module

public import X86Bridge.HashKeccak
public import X86.Pilot.SampleVecModel
public import Statement.Verifier.Transcript

/-!
# The sponges: the x86 models are `formal/`'s duplex

Two Rust structs hold the duplex sponge of `formal/Statement/Verifier/Transcript.lean` (`Sponge`, `absorb`, `squeeze`):

* the verifier's `Sponge` (`crates/verifier/src/transcript.rs`), modelled by `X86.Model.Sponge.Sponge` with the
  waiting scalars as a list, as the statement's: `toSponge` reads it as the statement's sponge, and `duplex`,
  `absorb`, `sample` and `skip` are the statement's `duplex`, `absorb`, `squeeze` and repeated squeezes
  (`duplex_eq`, `absorb_eq`, `sample_eq`, `skip_eq`);
* the prover's `FiatShamirState` (`crates/fiat_shamir_prover/src/lib.rs`), modelled by `X86.Pilot.SampleVecModel.Fs`,
  which writes the waiting scalars into the rate as they come and zeroes the rate after a permutation: its state is
  the statement's permutation input (`FsRel`), and its `sample` is the statement's `squeeze` (`fs_sample_rel`), so
  its `t`-th challenge is the statement's (`fs_iter_rel`, `fs_chal_eq`).

The permutation is Keccak-f[1600] (`kf`), the x86 model's being the statement's (`keccakF1600_eq`).
-/

@[expose] public section

namespace X86Bridge.Hash

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

/-- The deployed permutation, in the identity monad. -/
def kf (s : KeccakState) : Id KeccakState := pure (keccakF1600 s)

/-- The element of `E` whose limbs are the words `c0`, `c1`. -/
def eOf (c0 c1 : BitVec 64) : E := E.ofLimbs (BF64.ofBitVec c0) (BF64.ofBitVec c1)

theorem limb0_eOf (c0 c1 : BitVec 64) : (eOf c0 c1).limb 0 = BF64.ofBitVec c0 := rfl

theorem limb1_eOf (c0 c1 : BitVec 64) : (eOf c0 c1).limb 1 = BF64.ofBitVec c1 := rfl

theorem lane_ofBitVec (c : BitVec 64) : K.lane (BF64.ofBitVec c) = UInt64.ofBitVec c := rfl

theorem toUInt64_toNat (t : BitVec 64) : t.toNat.toUInt64 = UInt64.ofBitVec t := by
  apply UInt64.toBitVec_inj.mp
  simp

/-- The challenge of a state is its first two lanes. -/
theorem challengeOf_eq (s : KeccakState) :
    challengeOf s = eOf (X86.Model.Keccak.lane s 0).toBitVec (X86.Model.Keccak.lane s 1).toBitVec := rfl

/-! ## The rate's lanes of the waiting scalars -/

/-- Lane `j` of a list of blocks of four lanes. -/
theorem getD_flatMap4 {α : Type} (g : α → List UInt64) (hg : ∀ x, (g x).length = 4) :
    ∀ (L : List α) (j : Nat), (L.flatMap g).getD j 0 = (L[j / 4]?.map fun x => (g x).getD (j % 4) 0).getD 0
  | [], j => by simp
  | x :: L, j => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases hj : j < 4
    · rw [hg x, ite_eq_left hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      simp [List.getD_eq_getElem?_getD]
    · rw [hg x, ite_eq_right hj, ← List.getD_eq_getElem?_getD, getD_flatMap4 g hg L (j - 4)]
      have h1 : j / 4 = (j - 4) / 4 + 1 := by omega
      have h2 : j % 4 = (j - 4) % 4 := by omega
      rw [h1, h2, List.getElem?_cons_succ]

/-! ## The verifier's sponge -/

section Verifier

open X86.Model.Sponge

/-- The statement's sponge the x86 model holds: each waiting scalar `(c0, c1, tag)` as `(eOf c0 c1, tag)`. -/
def toSponge (s : X86.Model.Sponge.Sponge) : LeanVM.Protocol.Compile.Sponge :=
  ⟨s.state, s.pending.map (fun p => (eOf p.1 p.2.1, p.2.2.toNat)), s.ground.map fun g => eOf g.1 g.2⟩

theorem toSponge_state (s : X86.Model.Sponge.Sponge) : (toSponge s).state = s.state := rfl

/-- **`duplex`'s input is the statement's.** -/
theorem duplexIn_eq (s : X86.Model.Sponge.Sponge) : duplexIn s = duplexInput (toSponge s) := by
  unfold duplexIn duplexInput
  refine congrArg Vector.ofFn (funext fun j => ?_)
  by_cases hj : j.val < 16
  · simp only [hj, ↓reduceIte, inLane, toSponge, pendingLanes, List.flatMap_map]
    rw [getD_flatMap4 _ (fun _ => rfl)]
    cases s.pending[j.val / 4]? with
    | none => rfl
    | some p =>
      obtain ⟨c0, c1, t⟩ := p
      simp only [Option.map_some, Option.getD_some, limb0_eOf, limb1_eOf, lane_ofBitVec, toUInt64_toNat]
      have h4 : j.val % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize j.val % 4 = k at h4
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  · rw [ite_eq_right hj, inLane, ite_eq_right hj]
    rfl

/-- **`Sponge::duplex` is the statement's `duplex`.** -/
theorem duplex_eq (s : X86.Model.Sponge.Sponge) :
    toSponge (X86.Model.Sponge.duplex s) = Id.run (LeanVM.Protocol.Compile.duplex kf (toSponge s)) := by
  show toSponge { s with state := X86.Model.Keccak.keccakF1600 (duplexIn s), pending := [] } =
    ⟨keccakF1600 (duplexInput (toSponge s)), [], (toSponge s).ground⟩
  rw [duplexIn_eq, keccakF1600_eq]
  rfl

/-- **`Sponge::absorb` is the statement's `absorb`**, the scalar `eOf c0 c1` with the tag `tag`. -/
theorem absorb_eq (s : X86.Model.Sponge.Sponge) (c0 c1 tag : BitVec 64) :
    toSponge (X86.Model.Sponge.absorb s c0 c1 tag) =
      Id.run (LeanVM.Protocol.Compile.absorb kf (toSponge s) (eOf c0 c1) tag.toNat) := by
  have hlen : (toSponge s).pending.length = s.pending.length := List.length_map _
  unfold X86.Model.Sponge.absorb LeanVM.Protocol.Compile.absorb
  by_cases h : s.pending.length = 4
  · rw [ite_eq_left h, ite_eq_left (show (toSponge s).pending.length = rateScalars by rw [hlen, h]; rfl)]
    show toSponge _ = { Id.run (LeanVM.Protocol.Compile.duplex kf (toSponge s)) with
      pending := (Id.run (LeanVM.Protocol.Compile.duplex kf (toSponge s))).pending ++ [(eOf c0 c1, tag.toNat)] }
    rw [← duplex_eq]
    simp [toSponge]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (toSponge s).pending.length = rateScalars by rw [hlen]; exact h)]
    show toSponge _ = { toSponge s with pending := (toSponge s).pending ++ [(eOf c0 c1, tag.toNat)] }
    simp [toSponge]

/-- A squeeze with no ground challenge, over any permutation. -/
theorem squeeze_none_gen (F : KeccakState → KeccakState) (sp : LeanVM.Protocol.Compile.Sponge) (h : sp.ground = none) :
    Id.run (squeeze (fun s => (pure (F s) : Id KeccakState)) sp) =
      (challengeOf (F (duplexInput sp)), ⟨F (duplexInput sp), [], sp.ground⟩) := by
  obtain ⟨st, pd, g⟩ := sp
  cases h
  rfl

theorem squeeze_none (sp : LeanVM.Protocol.Compile.Sponge) (h : sp.ground = none) :
    Id.run (squeeze kf sp) =
      (challengeOf (keccakF1600 (duplexInput sp)), ⟨keccakF1600 (duplexInput sp), [], sp.ground⟩) :=
  squeeze_none_gen keccakF1600 sp h

theorem toSponge_duplex (s : X86.Model.Sponge.Sponge) :
    toSponge (X86.Model.Sponge.duplex s) = ⟨keccakF1600 (duplexInput (toSponge s)), [], (toSponge s).ground⟩ := by
  show toSponge { s with state := X86.Model.Keccak.keccakF1600 (duplexIn s), pending := [] } = _
  rw [duplexIn_eq, keccakF1600_eq]
  rfl

theorem sample_none (s : X86.Model.Sponge.Sponge) (hg : s.ground = none) :
    X86.Model.Sponge.sample s = (X86.Model.Sponge.duplex s,
      ((X86.Model.Keccak.lane (X86.Model.Sponge.duplex s).state 0).toBitVec,
        (X86.Model.Keccak.lane (X86.Model.Sponge.duplex s).state 1).toBitVec)) := by
  unfold X86.Model.Sponge.sample
  rw [hg]

/-- **`Sponge::sample` is the statement's `squeeze`**: the same challenge and the same sponge after. -/
theorem sample_eq (s : X86.Model.Sponge.Sponge) :
    Id.run (squeeze kf (toSponge s)) =
      (eOf (X86.Model.Sponge.sample s).2.1 (X86.Model.Sponge.sample s).2.2,
        toSponge (X86.Model.Sponge.sample s).1) := by
  cases hg : s.ground with
  | some v =>
    have hg' : (toSponge s).ground = some (eOf v.1 v.2) := by simp [toSponge, hg]
    unfold X86.Model.Sponge.sample squeeze
    rw [hg, hg']
    simp [toSponge]
  | none =>
    have hg' : (toSponge s).ground = none := by simp [toSponge, hg]
    have hst : (X86.Model.Sponge.duplex s).state = keccakF1600 (duplexInput (toSponge s)) := by
      rw [← toSponge_state, toSponge_duplex]
    rw [squeeze_none _ hg', sample_none s hg, toSponge_duplex, hst, challengeOf_eq]

/-- `k` squeezes of the statement's sponge, their challenges dropped. -/
def squeezeN : Nat → LeanVM.Protocol.Compile.Sponge → LeanVM.Protocol.Compile.Sponge
  | 0, sp => sp
  | k + 1, sp => (Id.run (squeeze kf (squeezeN k sp))).2

/-- **`Transcript::skip_samples` is `k` squeezes.** -/
theorem skip_eq (s : X86.Model.Sponge.Sponge) : ∀ k, toSponge (skip k s) = squeezeN k (toSponge s)
  | 0 => rfl
  | k + 1 => by
    show toSponge (X86.Model.Sponge.sample (skip k s)).1 = (Id.run (squeeze kf (squeezeN k (toSponge s)))).2
    rw [← skip_eq s k, sample_eq]

end Verifier

/-! ## The prover's Fiat-Shamir state -/

section Prover

open X86.Pilot.SampleVecModel

/-- **The prover's state holds the statement's sponge `sp`**: its Keccak state is the permutation input of `sp` (the
waiting scalars written over the rate, the rest of the rate zero, the capacity), its count the number of waiting
scalars, its held challenge `sp`'s. -/
structure FsRel (f : Fs) (sp : LeanVM.Protocol.Compile.Sponge) : Prop where
  state : f.state = duplexInput sp
  pend : f.pend = BitVec.ofNat 64 sp.pending.length
  ground : f.ground.map (fun g => eOf g.1 g.2) = sp.ground

/-- The rate zeroed is the input of a sponge with nothing waiting. -/
theorem zeroRate_eq (s : KeccakState) (g : Option E) : zeroRate s = duplexInput ⟨s, [], g⟩ := by
  unfold zeroRate duplexInput
  refine congrArg Vector.ofFn (funext fun j => ?_)
  by_cases hj : j.val < 16
  · simp [hj, pendingLanes]
  · simp only [hj, ↓reduceIte]
    rfl

/-- **`FiatShamirState::sample` is the statement's `squeeze`**: the same challenge, and the states after still
related. -/
theorem fs_sample_rel {f : Fs} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel f sp) :
    FsRel (sample f).1 (Id.run (squeeze kf sp)).2 ∧
      eOf (sample f).2.1 (sample f).2.2 = (Id.run (squeeze kf sp)).1 := by
  obtain ⟨hs, hp, hg⟩ := h
  cases hf : f.ground with
  | some v =>
    rw [hf] at hg
    have hg' : sp.ground = some (eOf v.1 v.2) := hg.symm
    unfold sample squeeze
    rw [hf, hg']
    exact ⟨⟨hs, hp, rfl⟩, rfl⟩
  | none =>
    rw [hf] at hg
    have hg' : sp.ground = none := hg.symm
    have hfs : sample f = (⟨zeroRate (X86.Model.Keccak.keccakF1600 f.state), none, 0⟩,
        ((X86.Model.Keccak.lane (X86.Model.Keccak.keccakF1600 f.state) 0).toBitVec,
          (X86.Model.Keccak.lane (X86.Model.Keccak.keccakF1600 f.state) 1).toBitVec)) := by
      unfold sample
      rw [hf]
    rw [hfs, squeeze_none _ hg', keccakF1600_eq, hs, challengeOf_eq, hg']
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact zeroRate_eq _ _
    · rfl
    · rfl
    · dsimp only

/-- **After `t` samples the states are still related.** -/
theorem fs_iter_rel {f : Fs} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel f sp) :
    ∀ t, FsRel (iter t f) (squeezeN t sp)
  | 0 => h
  | t + 1 => (fs_sample_rel (fs_iter_rel h t)).1

/-- **The prover's `t`-th challenge is the statement's**: the challenge of the `t + 1`-th squeeze. -/
theorem fs_chal_eq {f : Fs} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel f sp) (t : Nat) :
    eOf (chal f t).1 (chal f t).2 = (Id.run (squeeze kf (squeezeN t sp))).1 :=
  (fs_sample_rel (fs_iter_rel h t)).2

end Prover

end X86Bridge.Hash

end
