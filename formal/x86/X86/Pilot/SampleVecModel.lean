module

public import X86.Pilot.Sample
public import X86.Pilot.SpongeModel

/-!
# The prover's Fiat-Shamir state in memory, and `ProverState::sample` as its step

`FiatShamirState<F128>` inside `ProverState` (`crates/fiat_shamir_prover/src/lib.rs`), at `self`: the held challenge
`ground` when the low bit of the byte at 0 is set (as `sample` tests it), its limbs at 8 and 16, the Keccak state's
lanes from 24, `n_pending` at 224. `sample` returns the held challenge, or permutes the state, returns its first two
lanes and zeroes the rate and `n_pending`. `iter t s` is the state after `t` samples, `chal s t` the `t`-th challenge.
-/

namespace X86.Pilot.SampleVecModel

open X86.Model.Keccak
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

@[ext]
structure Fs where
  state : KeccakState
  ground : Option (BitVec 64 × BitVec 64)
  pend : BitVec 64

/-- The state with the rate's sixteen lanes zeroed. -/
def zeroRate (s : KeccakState) : KeccakState := Vector.ofFn fun j => if j.val < 16 then 0 else lane s j.val

/-- `FiatShamirState::sample`. -/
def sample (s : Fs) : Fs × (BitVec 64 × BitVec 64) :=
  match s.ground with
  | some v => ({ s with ground := none }, v)
  | none =>
    let K := keccakF1600 s.state
    (⟨zeroRate K, none, 0⟩, ((lane K 0).toBitVec, (lane K 1).toBitVec))

/-- The state after `t` samples. -/
def iter : Nat → Fs → Fs
  | 0, s => s
  | t + 1, s => (sample (iter t s)).1

/-- The `t`-th challenge drawn from `s`. -/
def chal (s : Fs) (t : Nat) : BitVec 64 × BitVec 64 := (sample (iter t s)).2

/-- The state at `self`. -/
def fsOf (d : DataMem) (self : BitVec 64) : Fs where
  state := lanesAt d (self + BitVec.ofNat 64 24)
  ground := if ((d.get? self).getD 0).toNat % 2 = 1 then
    some (word d (self + BitVec.ofNat 64 8), word d (self + BitVec.ofNat 64 16)) else none
  pend := word d (self + BitVec.ofNat 64 224)

theorem lanesAt_congr {d d' : DataMem} {p : BitVec 64}
    (h : ∀ j < 25, word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j))) :
    lanesAt d' p = lanesAt d p :=
  congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (h j.val j.isLt))

/-- The state reads only `self`'s 232 bytes. -/
theorem fsOf_congr {d d' : DataMem} {self : BitVec 64}
    (h : ∀ i < 232, d'.get? (self + BitVec.ofNat 64 i) = d.get? (self + BitVec.ofNat 64 i)) :
    fsOf d' self = fsOf d self := by
  have hw : ∀ o, o + 8 ≤ 232 → word d' (self + BitVec.ofNat 64 o) = word d (self + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (o + i) (by omega)
  have hb : d'.get? self = d.get? self := by
    have := h 0 (by decide)
    rwa [BitVec.add_zero] at this
  refine Fs.ext ?_ ?_ ?_
  · exact lanesAt_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hw _ (by omega)
  · simp only [fsOf]
    rw [hb, hw 8 (by decide), hw 16 (by decide)]
  · exact hw 224 (by decide)

section
variable [XHostV]

open X86.Pilot.Sample (selfOf stOf tagOf L) in
/-- **`sample`'s contract is the model's step.** -/
theorem sample_spec {m m' : MachineData} (hpre : Sample.Pre m) (hq : Sample.Post m m') :
    fsOf m'.dmem (selfOf m) = (sample (fsOf m.dmem (selfOf m))).1 ∧
      (m'.regs.get64 .rax, m'.regs.get64 .rdx) = (sample (fsOf m.dmem (selfOf m))).2 := by
  have s0 := hpre.sNw
  unfold NoWrap at s0
  obtain ⟨hz, hodd, heven, hsv⟩ := hq
  have hk8 : Mapped m'.dmem (selfOf m) 8 := (hpre.sMap.mono (n' := 8) (by decide)).of_kept hsv.2.1
  have hz' := SpongeModel.byte_even_of_word hk8 hz
  have hg' : (fsOf m'.dmem (selfOf m)).ground = none := by
    dsimp only [fsOf]
    rw [hz']
    rfl
  rcases Nat.mod_two_eq_zero_or_one (tagOf m) with ht | ht
  · have hg : (fsOf m.dmem (selfOf m)).ground = none := by
      unfold tagOf at ht
      dsimp only [fsOf]
      rw [ht]
      rfl
    obtain ⟨hax, hdx, hl0, hl1, h224, -⟩ := heven ht
    have hS : sample (fsOf m.dmem (selfOf m)) = (⟨zeroRate (L m), none, 0⟩,
        ((lane (L m) 0).toBitVec, (lane (L m) 1).toBitVec)) := by
      unfold sample
      rw [hg]
      rfl
    rw [hS]
    refine ⟨Fs.ext ?_ hg' h224, by rw [hax, hdx]⟩
    generalize L m = K at hl0 hl1 ⊢
    refine Vector.ext fun j hj => ?_
    simp only [fsOf, lanesAt, zeroRate, Vector.getElem_ofFn]
    by_cases h16 : j < 16
    · rw [show stOf m = selfOf m + BitVec.ofNat 64 24 from rfl] at hl0
      simp only [h16, ↓reduceIte, hl0 j h16]
      try rfl
    · rw [show stOf m = selfOf m + BitVec.ofNat 64 24 from rfl] at hl1
      simp only [h16, ↓reduceIte, hl1 j (by omega) hj, UInt64.ofBitVec_toBitVec]
  · have hg : (fsOf m.dmem (selfOf m)).ground =
        some (word m.dmem (selfOf m + BitVec.ofNat 64 8), word m.dmem (selfOf m + BitVec.ofNat 64 16)) := by
      unfold tagOf at ht
      dsimp only [fsOf]
      rw [ht]
      rfl
    obtain ⟨hax, hdx, hf⟩ := hodd ht
    have hw : ∀ o, 8 ≤ o → o + 8 ≤ 232 →
        word m'.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => hf.word fun i hi => by range_omega
    have hS : sample (fsOf m.dmem (selfOf m)) = ({ fsOf m.dmem (selfOf m) with ground := none },
        (word m.dmem (selfOf m + BitVec.ofNat 64 8), word m.dmem (selfOf m + BitVec.ofNat 64 16))) := by
      unfold sample
      rw [hg]
    rw [hS]
    refine ⟨Fs.ext ?_ hg' (hw 224 (by decide) (by decide)), by rw [hax, hdx]⟩
    exact lanesAt_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hw _ (by omega) (by omega)

end

end

end X86.Pilot.SampleVecModel
