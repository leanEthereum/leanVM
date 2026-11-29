module

public import X86.Model.Keccak

/-!
# The verifier's sponge, as a value

`verifier::transcript::Sponge` (`crates/verifier/src/transcript.rs`): the Keccak state, the scalars waiting to be
absorbed (`pending[..n_pending]`, each `(c0, c1, tag)`), and the challenge a grind drew. The pending entries past
`n_pending` are unobservable, so the model keeps only the first `n_pending`.
-/

namespace X86.Model.Sponge

open X86.Model.Keccak

@[expose] public section

@[ext]
structure Sponge where
  state : KeccakState
  pending : List (BitVec 64 × BitVec 64 × BitVec 64)
  ground : Option (BitVec 64 × BitVec 64)

/-- Lane `j` of `duplex`'s input: pending scalar `i` over lanes `4i..4i+4` as `[c0, c1, 0, tag]`, the rest of the
rate zero, the capacity kept. -/
def inLane (s : Sponge) (j : Nat) : BitVec 64 :=
  if j < 16 then
    match s.pending[j / 4]? with
    | some (c0, c1, t) => [c0, c1, 0, t].getD (j % 4) 0
    | none => 0
  else (lane s.state j).toBitVec

def duplexIn (s : Sponge) : KeccakState := Vector.ofFn fun j => UInt64.ofBitVec (inLane s j.val)

/-- `Sponge::duplex`. -/
def duplex (s : Sponge) : Sponge := { s with state := keccakF1600 (duplexIn s), pending := [] }

/-- `Sponge::absorb` (its precondition: no challenge held). -/
def absorb (s : Sponge) (c0 c1 tag : BitVec 64) : Sponge :=
  let s' := if s.pending.length = 4 then duplex s else s
  { s' with pending := s'.pending ++ [(c0, c1, tag)] }

/-- `Sponge::sample`: the ground challenge if one is held, else a duplex's first two lanes. -/
def sample (s : Sponge) : Sponge × (BitVec 64 × BitVec 64) :=
  match s.ground with
  | some v => ({ s with ground := none }, v)
  | none => let s' := duplex s; (s', ((lane s'.state 0).toBitVec, (lane s'.state 1).toBitVec))

/-- `k` samples, their challenges dropped (`Transcript::skip_samples`). -/
def skip : Nat → Sponge → Sponge
  | 0, s => s
  | k + 1, s => (sample (skip k s)).1

theorem sample_len (s : Sponge) : (sample s).1.pending.length ≤ s.pending.length := by
  unfold sample
  split <;> simp [duplex]

theorem skip_len (s : Sponge) (h : s.pending.length ≤ 4) : ∀ k, (skip k s).pending.length ≤ 4
  | 0 => h
  | k + 1 => Nat.le_trans (sample_len _) (skip_len s h k)

end

end X86.Model.Sponge
