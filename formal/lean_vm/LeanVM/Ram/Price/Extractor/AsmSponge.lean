module

public import LeanVM.Ram.Price.Extractor.AsmKeccak

/-!
# Price models: the sponge, the seed, the skeleton's replay

The models (`AsmKit.lean`) of `AS/Fast/Sponge.lean`, read off the compiled code that
`LinkAsmSponge.lean` prices. A model reads shapes only, so an absorption pays a duplex whether its
pending list is full or not, and a match its dearer branch. The transcript is read through
EthLib's `forward256`, a lookup of `fwd256M = 14000` (`forward256C_price_le`).

* `duplexM = 41111`: the waiting scalars' lanes, built once as an array, and one lookup;
* `seedBlockM = 47851`: a block of EthLib's Keccak-256 (`absorbBlock` at `absorbBlockM = 33471`,
  its lanes read through a closure over the message) and one lookup;
* `seedPerM = 139083`, `seedBaseM = 79067`: the seed of a program of `2^ℓ` instructions costs
  `2^ℓ · seedPerM + seedBaseM` (a block of `128` bytes per instruction);
* `skelOpM 64 = 121969`: one operation of the skeleton's replay, at most `64` roots.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## The duplex -/

/-- `forward256 d x` on a store a transcript fills (`forward256C_price_le`). -/
def fwd256M : ℕ := 14000

/-- `pendingLanes`: at most `rateScalars = 4` scalars, four lanes each, the lists appended. -/
def pendingLanesM : ℕ :=
  closure 0 + loop 4 (148 + capture cap) + call 2 + (loop 16 0 + loop 4 stop) + call 1 + body

/-- `duplexInputD sp`: the waiting scalars' lanes once, as an array, then per lane an entry or
the state's lane. -/
def duplexInputM : ℕ :=
  field + pendingLanesM + call 1 + arrOfList 16 + closure 2 + loop 25 33 + call 3 +
    arrOfList 25 + letIn + body

/-- `challengeOf`: two lanes, two conversions, the pair. -/
def challengeOfM : ℕ := call 1 + 2 * laneM + 2 * word + ctor 2 + body

/-- `duplexD d sp`: the input, the lookup, the sponge. -/
def duplexM : ℕ := call 2 + duplexInputM + call 2 + fwd256M + opt + ctor 3 + ctor 1 + body

/-- `absorbD d sp x tag`: the pending list's length, the duplex, the scalar appended. -/
def absorbM : ℕ :=
  call 4 + 2 * field + loop 4 0 + word + case + call 2 + duplexM + opt + loop 4 0 + 2 * ctor 2 +
    ctor 3 + ctor 1 + body

/-- `squeezeD d sp`: the ground challenge, or a duplex and its challenge. -/
def squeezeM : ℕ :=
  call 2 + field + opt + call 2 + duplexM + opt + call 1 + challengeOfM + ctor 3 + 2 * ctor 2 +
    ctor 1 + body

/-- `absorbNonceD d sp n`: an absorption, a duplex, a lane, the challenge. -/
def absorbNonceM : ℕ :=
  call 4 + absorbM + opt + call 2 + duplexM + opt + laneM + word + challengeOfM + ctor 3 +
    2 * ctor 2 + 2 * ctor 1 + body

/-! ## The seed -/

/-- `laneAt bytes i`: the byte at `i`, then seven more, each at `i + k` (`byteAtOrZero`). -/
def laneAtM : ℕ := field + arrGet + 7 * (field + word + arrGet + 3 * word + word) + body

/-- A lane read of the message through its closure. -/
def readLaneM : ℕ := laneAtM + call 2 + body + capture 1

/-- `blockLane` of a lane in the rate: the position, the test, the read. -/
def blockLaneM : ℕ := 5 * word + case + readLaneM + apply 1 + case + body

/-- `blockLane` of a lane in the capacity: the position and the test. -/
def blockLaneZeroM : ℕ := 3 * word + case + case + body

/-- `absorbBlock` at the rate `136`: `17` lanes read, `8` zero, `25` entries. -/
def absorbBlockM : ℕ :=
  25 * (arrGet + call 4 + word) + 17 * blockLaneM + 8 * blockLaneZeroM + 25 * ctor 2 +
    arrOfList 25 + body

/-- `State.xorLane S i v`, `i < 25`: the tests up to `i`, then the state rebuilt. -/
def xorLaneM : ℕ :=
  25 * (word + case) + 25 * arrGet + word + 25 * ctor 2 + arrOfList 25 + body

/-- `xorBlockByte 136 S p b`, `p / 8 < 17`: the position, the test, the lane. -/
def xorByteM : ℕ :=
  4 * word + case + (4 * word + 3 * word + xorLaneM + call 3) + case + body

/-- A block of `absorbBlocks`: the count, the block absorbed, one forward lookup, the next. -/
def seedBlockM : ℕ :=
  3 * word + absorbBlockM + call 4 + fwd256M + call 2 + call 6 + fields 1 + 2 * case + letIn +
    body

/-- `K.toBytes`: `bytesOfLane`, eight shifts, eight entries. -/
def toBytesM : ℕ := 22 * word + 8 * ctor 2 + body + call 1 + body + capture 0

/-- The seed's price per instruction: its `16` words' bytes, `128` bytes flattened and in the
array, a block. -/
def seedPerM : ℕ :=
  seedBlockM + 16 * (toBytesM + step) + 16 * (stop + step) + 128 * (step + (7 * A + 4))

/-- The tail of the absorption: the last block and the two padding bytes. -/
def seedTailM : ℕ :=
  closure 1 + word + absorbBlockM + call 4 + word + xorByteM + call 4 + word + xorByteM +
    call 4 + ctor 1 + letIn + letIn + fields 1

/-- The seed's price but its instructions': the message built, the last block and permutation,
the squeeze, the first state's permutation. -/
def seedBaseM : ℕ :=
  9 * ctor 2 + closure 0 + 3 * stop + call 2 + call 1 + loop 9 0 + call 2 + arrOfList 9 +
    ctor 1 + (arrSize + fields 1) + case + word + closure 1 + arrReplicate 25 +
    (word + ctor 1 + case + body) + call 6 + seedTailM + case + letIn + letIn +
    (fwd256M + call 2 + fields 1) + case + (4 * arrGet + ctor 4 + ctor 1 + fields 1) + case +
    letIn + (8 * field + 25 * ctor 2 + arrOfList 25 + fwd256M + call 2 + fields 1) + case + body

/-! ## The skeleton's replay -/

/-- A read: the stream and the ground matched, an absorption, the state, the history's entry. -/
def readOpM : ℕ := 3 * opt + call 4 + absorbM + opt + ctor 4 + 3 * ctor 2 + ctor 1

/-- A sample: a squeeze, the state, the entry. -/
def sampleOpM : ℕ := call 2 + squeezeM + opt + ctor 4 + 3 * ctor 2 + ctor 1

/-- A grind: the stream and the ground matched, the nonce absorbed, the state, the entry. -/
def grindOpM : ℕ := 3 * opt + call 3 + absorbNonceM + opt + ctor 4 + 3 * ctor 2 + ctor 1

/-- `digestFromHalves`: two halves read, eight lanes (`digestFromHalves_price_le`). -/
def digestM : ℕ := 451

/-- A commitment, `r` roots before it: two absorptions, the digest of the two scalars, the root
appended, the history's entry and the continuation's entry. -/
def commitOpM (r : ℕ) : ℕ :=
  6 * field + 2 * call 4 + 2 * absorbM + 4 * ctor 2 + digestM + call 1 + loop r 0 + call 2 +
    ctor 4 + closure 0 + (172 + 2 * step) + call 2 + 2 * letIn + 2 * fields 1 + 5 * case +
    4 * fields 2

/-- A query: the openings matched, the state, the entry. -/
def queryOpM : ℕ := opt + ctor 4 + 3 * ctor 2 + ctor 1

/-- One operation, the dearest, with the recursive call. -/
def skelOpM (r : ℕ) : ℕ :=
  case + max (max readOpM sampleOpM) (max grindOpM (max (commitOpM r) queryOpM)) + call 3 +
    case + body

/-- `bytecodeWordsF`'s price per instruction. -/
def bcPerM : ℕ :=
  gInstr + call 1 + gSlots + step + (7 * A + 4) + ctor 2 + step + 16 * (2 * get + 2 * step)

/-- `bytecodeWordsF`'s price but its instructions'. -/
def bcBaseM : ℕ :=
  call 1 + stop + (10 * A + 4) + letIn + stop + letIn + 16 * (2 * stop + 2 * step) + stop +
    loop 16 0 + body

/-- The models at `A = 3`. -/
theorem sponge_eq : duplexM = 41111 ∧ absorbBlockM = 33471 ∧ seedBlockM = 47851 ∧
    seedPerM = 139083 ∧ seedBaseM = 79067 ∧ bcPerM = 25485 ∧ bcBaseM = 30152 ∧
    skelOpM 64 = 121969 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
