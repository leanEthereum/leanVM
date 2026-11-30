module

public import X86.Pilot.RVGrind
public import X86.Pilot.ReplayScDefs

/-!
# `keccak::replay_keccak`: the model

`replay_keccak(transcript, shape, log_steps)` (`crates/verifier/src/keccak.rs`) on the transcript's observable state
(`TS`: the sponge and the stream offset), over the stream it reads (`Strm`), each call the model of its callee:
`next_scalar`, `skip_scalars`, `grind_check` (`RVGrind.nonceSt`), `sample`, `skip_samples` (`skip`), and
`replay_sumcheck` with no challenges kept (`ReplaySc.stepRS`; its `grind_check` has zero bits for every count it is
called with). A result is the error word `Result<(), VerifierError>` returns in RAX (`2` `StreamExhausted`, `3`
`GrindingNonce`, `15` `AnnouncedTableSizes`) or the state. The run is written as the chain of its calls, each piece
the rest of the function from one call on (`replayKeccak`'s docstring has the Rust).
-/

namespace X86.Pilot.RVKc

open X86 X86.Model.Keccak X86.Model.Sponge
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.RVGrind (nonceSt)

@[expose] public section

/-- The bit length of `n < 2 ^ k`, `k` the fuel. -/
def bitLenF : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n = 0 then 0 else bitLenF k (n / 2) + 1

/-- The bit length of `n < 2 ^ 128`: `64 - n.leading_zeros()` of a `u64`, `128 - n.leading_zeros()` of a `u128`. -/
def bitLen (n : Nat) : Nat := bitLenF 128 n

/-- `multilinear::log2_ceil`: `64 - value.saturating_sub(1).leading_zeros()`. -/
def log2Ceil (v : Nat) : Nat := bitLen (v - 1)

/-- `transcript::grinding_bits`: the bit length of `numerator - 1`, less `128 - SECURITY_BITS`, saturating. -/
def grindingBits (n : Nat) : Nat := (if n ≤ 1 then 0 else bitLen (n - 1)) - 3

/-- The stream a replay reads: the memory, the scalars' base and count, the transcript's `checked`. -/
structure Strm where
  d : DataMem
  b : BitVec 64
  L : Nat
  chk : Bool

/-- The transcript's observable state: the sponge and the stream offset. -/
abbrev TS := Sponge × Nat

/-- The error word, or the state. -/
abbrev Res := Except (BitVec 64) TS

/-- `Result<(), VerifierError>`'s RAX: `-1` for `Ok`. -/
def resWord : Res → BitVec 64
  | .ok _ => 18446744073709551615#64
  | .error e => e

/-- Stream scalar `i`'s limbs. -/
def c0 (z : Strm) (i : Nat) : BitVec 64 := word z.d (elemAt z.b i)
def c1 (z : Strm) (i : Nat) : BitVec 64 := word z.d (elemAt z.b i + BitVec.ofNat 64 8)

/-- `Transcript::next_scalar`. -/
def nextScalar (z : Strm) (x : TS) : Res :=
  if x.2 < z.L then .ok (absorb x.1 (c0 z x.2) (c1 z x.2) 1, x.2 + 1) else .error 2

/-- `Transcript::skip_scalars`. -/
def skipScalars (z : Strm) (c : Nat) (x : TS) : Res :=
  if c ≤ z.L - x.2 then .ok (absN z.d z.b x.1 x.2 c, x.2 + c) else .error 2

/-- `Transcript::grind_check`: the proof of work passes when the third lane's low `bits` bits are zero. -/
def grindCheck (z : Strm) (bits : Nat) (x : TS) : Res :=
  if bits = 0 then .ok x
  else if z.L ≤ x.2 then .error 2
  else if z.chk && !(if bits < 64 then (lane (nonceSt x.1 (c0 z x.2) (c1 z x.2)).state 2).toNat % 2 ^ bits == 0
      else (lane (nonceSt x.1 (c0 z x.2) (c1 z x.2)).state 2).toNat == 0) then .error 3
  else .ok (nonceSt x.1 (c0 z x.2) (c1 z x.2), x.2 + 1)

/-- `rounds` rounds of `transcript::replay_sumcheck` at `count`, from `r`. -/
def rsIter (z : Strm) (count : Nat) : Nat → ReplaySc.RS → ReplaySc.RS
  | 0, r => r
  | t + 1, r => ReplaySc.stepRS z.d z.b z.L (count - 1) (rsIter z count t r)

/-- `transcript::replay_sumcheck(transcript, count, rounds, _, None)`. -/
def replaySumcheck (z : Strm) (count rounds : Nat) (x : TS) : Res :=
  if (rsIter z count rounds ⟨x.1, x.2, [], false⟩).err then .error 2
  else .ok ((rsIter z count rounds ⟨x.1, x.2, [], false⟩).s, (rsIter z count rounds ⟨x.1, x.2, [], false⟩).off)

/-- What the shape fixes: the stream, `segments()`, `pack_bits() + segment_bits`, `slot_bits()`. -/
structure KP where
  z : Strm
  segs : Nat
  r1 : Nat
  slot : Nat

/-- A layer's pieces, each the rest of the layer from a call on: `layer` is `skip_scalars(PRODUCT_BITS)`, then `ly2`:
`grind_check(grinding_bits(PRODUCT_BITS - 1))`, then `ly3`: `sample`, `replay_sumcheck(3, pack_bits + segment_bits)`,
then `ly4`: `replay_sumcheck(4, LOCAL_BITS)`, then `ly5`: `skip_scalars(3)`,
    then `ly6`: `grind_check(grinding_bits(2))`,
`sample`. -/
def ly6 (p : KP) (x : TS) : Res := (grindCheck p.z (grindingBits 2) x).bind fun x => .ok ((sample x.1).1, x.2)
def ly5 (p : KP) (x : TS) : Res := (skipScalars p.z 3 x).bind (ly6 p)
def ly4 (p : KP) (x : TS) : Res := (replaySumcheck p.z 4 11 x).bind (ly5 p)
def ly3 (p : KP) (x : TS) : Res := (replaySumcheck p.z 3 p.r1 ((sample x.1).1, x.2)).bind (ly4 p)
def ly2 (p : KP) (x : TS) : Res := (grindCheck p.z (grindingBits 46) x).bind (ly3 p)
def layer (p : KP) (x : TS) : Res := (skipScalars p.z 47 x).bind (ly2 p)

/-- `n` layers. -/
def layers (p : KP) : Nat → TS → Res
  | 0, x => .ok x
  | n + 1, x => (layer p x).bind (layers p n)

/-- After the layers: with more than one segment `replay_sumcheck(3, slot_bits)` and a scalar (`tl1`), then
`replay_sumcheck(3, PACK_BITS)` (`tl2`), `replay_sumcheck(3, slot_bits)` (`tl3`), `skip_scalars(K_BITS)`. -/
def tl3 (p : KP) (x : TS) : Res := (replaySumcheck p.z 3 p.slot x).bind (skipScalars p.z 64)
def tl2 (p : KP) (x : TS) : Res := (replaySumcheck p.z 3 4 x).bind (tl3 p)
def tl1 (p : KP) (x : TS) : Res := (nextScalar p.z x).bind (tl2 p)
def tl0 (p : KP) (x : TS) : Res := if 1 < p.segs then (replaySumcheck p.z 3 p.slot x).bind (tl1 p) else tl2 p x

/-- From the loop on, `n` layers left. -/
def body (p : KP) (n : Nat) (x : TS) : Res := (layers p n x).bind (tl0 p)

/-- After the first grind: `skip_samples(segment_bits + LANE_BITS)`, the segments' scalar, `depth` layers. -/
def hd1 (p : KP) (sb dep : Nat) (x : TS) : Res :=
  if 1 < p.segs then (nextScalar p.z ((skip (sb + 5) x.1), x.2)).bind (body p dep)
  else body p dep ((skip (sb + 5) x.1), x.2)

/-- The shape's parameters: `segments() = ROUNDS / depth`, `segment_bits`, `pack_bits() + segment_bits` (wrapping),
`slot_bits() = log2_ceil(STATE_LANES * segments())`. -/
def kpOf (z : Strm) (ls dep : Nat) : KP :=
  ⟨z, 24 / dep, (ls - 4 + log2Ceil (24 / dep)) % 2 ^ 64, log2Ceil (25 * (24 / dep))⟩

/-- **`replay_keccak(transcript, KeccakShape { log_steps: ls, depth: dep }, la)`**:
```
require(la == shape.log_steps && shape.log_steps >= PACK_BITS, AnnouncedTableSizes)?;
let segment_bits = log2_ceil(shape.segments() as u64);
transcript.grind_check(grinding_bits((segment_bits + LANE_BITS) as u128))?;
transcript.skip_samples(segment_bits + LANE_BITS);
if shape.segments() > 1 { transcript.next_scalar()?; }
for _ in 0..shape.depth { /- layer -/ }
if shape.segments() > 1 { replay_sumcheck(transcript, 3, shape.slot_bits(), false, None)?; transcript.next_scalar()?; }
replay_sumcheck(transcript, 3, PACK_BITS, false, None)?;
replay_sumcheck(transcript, 3, shape.slot_bits(), false, None)?;
transcript.skip_scalars(K_BITS)?;
``` -/
def replayKeccak (z : Strm) (ls dep la : Nat) (x : TS) : Res :=
  if ¬(la = ls ∧ 4 ≤ ls) then .error 15
  else (grindCheck z (grindingBits (log2Ceil (24 / dep) + 5)) x).bind (hd1 (kpOf z ls dep) (log2Ceil (24 / dep)) dep)

theorem bind_ok {a : TS} {f : TS → Res} : (Except.ok a : Res).bind f = f a := rfl
theorem bind_err {e : BitVec 64} {f : TS → Res} : (Except.error e : Res).bind f = .error e := rfl

end

end X86.Pilot.RVKc
