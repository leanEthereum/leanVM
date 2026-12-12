module

public import LeanVM.Ram.Price.Extractor.AsmKeccak
import Mathlib.Tactic.Ring

/-!
# Price models: the sponge, the seed, the skeleton's replay

The models (`AsmKit.lean`) of `AS/Fast/{Sponge,HashIndex}.lean` and of the statement's helpers
they call (`pendingLanes`, `duplexInput`, `challengeOf`, `littleEndianLane`, `padBlock`,
`wordBytes`, `seedInput`). A model reads shapes only, so an absorption pays a duplex whether its
pending list is full or not, and a match its dearer branch.

* `duplexM`, about `2^16`: `duplexInputD` builds the waiting scalars' lanes once, as an array
  (`duplexInput` rebuilt them for each rate lane, `2^19`);
* `absorbBlockM`, about `2^17.5`: the block's lanes in one walk (`blockLanes`), as an array
  (`littleEndianLane` walked the block's list to each of its bytes, `Σ_{i<17} 8·(8i + 8)` cells,
  `2^22.1`); a whole block is read off the data, not cut off it (`absorbWithHD`);
* **`seedM_le`**: the seed of a program of `2^ℓ` instructions costs `2^19` per instruction
  (about a block of `136` bytes) and `2^19.4`;
* **`bytecodeWordsM_le`**: `2^14.6` per instruction and `2^14.9`;
* the replay: `skelOpM`, about `2^17.3`, an operation; a commitment `commitOpM 64` and an opening
  `queryOpM` besides, `dropByteM` a byte of an opening passed over (`sponge_eq`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## The duplex -/

/-- `pendingLanes`: at most `rateScalars = 4` scalars, four lanes each, the lists appended. -/
def pendingLanesM : ℕ :=
  call 1 + loop 4 (3 * field + 3 * word + 4 * ctor 2 + loop 4 0) + loop 4 0 + body

/-- `duplexInputD sp`: the waiting scalars' lanes once, as an array, then per lane the test, an
entry or the state's lane. -/
def duplexInputM : ℕ :=
  call 1 + 2 * field + call 1 + pendingLanesM + arrOfList 16 + letIn +
    ofFn 25 (word + case + get + laneM) + body

/-- `challengeOf`: three lanes, two `xor`s, the three limbs. -/
def challengeOfM : ℕ := call 1 + 3 * laneM + 2 * word + ctor 3 + body

/-- `duplexD d sp`: the input, the lookup, the sponge. -/
def duplexM : ℕ := call 2 + duplexInputM + call 2 + gFwd + opt + ctor 3 + ctor 1 + body

/-- `absorbD d sp x tag`: the pending list's length, the duplex, the scalar appended. -/
def absorbM : ℕ :=
  call 4 + 2 * field + nth 4 + word + case + call 2 + duplexM + opt + nth 4 + 2 * ctor 2 +
    ctor 3 + ctor 1 + body

/-- `squeezeD d sp`: the ground challenge, or a duplex and its challenge. -/
def squeezeM : ℕ :=
  call 2 + field + opt + call 2 + duplexM + opt + call 1 + challengeOfM + ctor 3 + 2 * ctor 2 +
    ctor 1 + body

/-- `absorbNonceD d sp n`: an absorption, a duplex, a lane, the challenge. -/
def absorbNonceM : ℕ :=
  call 4 + absorbM + opt + call 2 + duplexM + opt + laneM + word + challengeOfM + ctor 3 +
    2 * ctor 2 + 2 * ctor 1 + body

/-! ## Keccak-256 and the seed -/

/-- `wordBytes w`: eight shifts, products and conversions. -/
def wordBytesM : ℕ := call 1 + range 8 + loop 8 (5 * word) + body

/-- `leWordGo n bs k acc`, `n` rounds: the byte matched, the next position, `8k` and its
conversion, the byte converted and shifted, the `or`. -/
def leWordGoM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => leWordGoM n + (natCase + case + fields 2 + 7 * word + call 4 + body)

/-- `blockLanes n bs`: per lane a word of eight bytes, eight bytes dropped. -/
def blockLanesM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => blockLanesM n + (natCase + call 4 + leWordGoM 8 + nth 8 + ctor 2 + call 2 + body)

/-- `blockInput state lane`: per lane the test, the state's lane, below `17` the block's (its
closure applied, an entry) and the `xor`. -/
def blockInputM : ℕ := call 2 + ofFn 25 (word + case + laneM + lam + get + body + word) + body

/-- `absorbBlockHD d state block`: the block's lanes once, as an array, the input, the lookup. -/
def absorbBlockM : ℕ :=
  call 3 + call 2 + blockLanesM 17 + arrOfList 17 + letIn + closure 1 + call 2 + blockInputM +
    call 2 + gFwd + body

/-- `padBlock rem`, at most `135` bytes: its length, the zeros, the append, two `modify`s. -/
def padBlockM : ℕ := call 1 + 6 * loop 136 word + 4 * word + body

/-- `absorbWithHD d n state data`. -/
def absorbWithM : ℕ → ℕ
  | 0 => natCase + call 1 + padBlockM + call 3 + absorbBlockM + body
  | n + 1 => absorbWithM n + (natCase + call 3 + absorbBlockM + opt + nth 136 + call 4 + body)

/-- `keccak256HD d data` on `D` bytes. -/
def keccak256M (D : ℕ) : ℕ :=
  call 2 + nth D + num + loop 25 0 + call 4 + absorbWithM (D / 136) + opt + 4 * laneM +
    arrOfList 4 + ctor 1 + body

/-- `seedInput iv pd`: per lane, two tests, an entry. -/
def seedInputM : ℕ := call 2 + ofFn 25 (3 * word + 2 * case + get) + body

/-- `K.toBytes`. -/
def toBytesM : ℕ := call 1 + word + wordBytesM + body

/-- The seed's message, `versionTag` and the `16·2^ℓ` bytecode words' bytes: `9 + 2^(ℓ+7)`. -/
def seedLen (ℓ : ℕ) : ℕ := 9 + 2 ^ (ℓ + 7)

/-- `seedHD d bc pd` on the `16·2^ℓ` words of a program of `2^ℓ` instructions. -/
def seedM (ℓ : ℕ) : ℕ :=
  call 3 + gVersion + loop (16 * 2 ^ ℓ) (toBytesM + nth 8) + nth 9 + call 2 +
    keccak256M (seedLen ℓ) + opt + call 2 + seedInputM + call 2 + gFwd + body

/-- `bytecodeWordsF prog`: the slots of each instruction, the indices, `16` maps and appends. -/
def bytecodeWordsM (ℓ : ℕ) : ℕ :=
  call 1 + ofFn (2 ^ ℓ) (gInstr + call 1 + gSlots) + letIn + loop (2 ^ ℓ) (ctor 2) + letIn +
    loop 16 (loop (2 ^ ℓ) (2 * get) + nth (2 ^ ℓ)) + loop 16 0 + body

/-! ## The skeleton's replay -/

/-- A scalar off the proof's bytes: three words of eight bytes, each walked and folded. -/
def takeScalarM : ℕ := 30000

/-- A digest off the proof's bytes: thirty-two bytes walked, four words folded. -/
def takeDigestM : ℕ := 50000

/-- A digest's two halves: four lanes, two scalars. -/
def digestHalvesM : ℕ := 1000

/-- A read: a scalar taken, the ground matched, an absorption, the state, the history's entry. -/
def readOpM : ℕ := takeScalarM + 3 * opt + call 4 + absorbM + opt + ctor 4 + 3 * ctor 2 + ctor 1

/-- A sample: a squeeze, the state, the entry, the challenge kept for the next opening's
positions (a step of their reversal). -/
def sampleOpM : ℕ := call 2 + squeezeM + opt + ctor 4 + 3 * ctor 2 + ctor 1 + step

/-- A grind: a scalar taken, the ground matched, the nonce absorbed, the state, the entry. -/
def grindOpM : ℕ :=
  takeScalarM + 3 * opt + call 3 + absorbNonceM + opt + ctor 4 + 3 * ctor 2 + ctor 1

/-- A commitment, `r` roots before it: a digest taken, its halves, two absorptions, the root
appended. -/
def commitOpM (r : ℕ) : ℕ :=
  takeDigestM + 2 * digestHalvesM + 4 * opt + 2 * (call 4 + absorbM + opt) + nth r + 4 * field + 4 * word +
    arrOfList 4 + 2 * ctor 3 + ctor 1 + ctor 4 + 3 * ctor 2 + ctor 1

/-- An opening but its bytes: at most `256` positions of at most `64` bits drawn, made distinct
and sorted, the siblings of at most `64` levels counted. -/
def queryOpM : ℕ := 70000000

/-- A byte of an opening, passed over. -/
def dropByteM : ℕ := 210

/-- One operation, the dearest of a read, a sample and a grind, with the recursive call; a
commitment and an opening pay theirs besides. -/
def skelOpM : ℕ := case + max (max readOpM sampleOpM) grindOpM + call 4 + case + body

/-! ## Closed forms -/

theorem absorbWithM_eq (n : ℕ) : absorbWithM n =
    n * (natCase + call 3 + absorbBlockM + opt + nth 136 + call 4 + body) +
      (natCase + call 1 + padBlockM + call 3 + absorbBlockM + body) :=
  rec_eq (fun _ ↦ rfl) _

/-! ### The seed -/

/-- A block of the seed's absorption. -/
def seedBlockM : ℕ := natCase + call 3 + absorbBlockM + opt + nth 136 + call 4 + body

/-- The seed's price per instruction: its `16` words' bytes, `128` of the message, a block. -/
def seedPerM : ℕ := seedBlockM + 16 * (toBytesM + nth 8 + step) + 128 * step

/-- The seed's price but its instructions'. -/
def seedBaseM : ℕ :=
  call 3 + gVersion + stop + 10 * step + stop + call 2 + call 2 + 10 * step + stop + num +
    loop 25 0 + call 4 + (natCase + call 1 + padBlockM + call 3 + absorbBlockM + body) + opt +
    4 * laneM + arrOfList 4 + ctor 1 + body + opt + call 2 + seedInputM + call 2 + gFwd + body

/-- **The seed**: at most one block of `136` bytes per instruction. -/
theorem seedM_le (ℓ : ℕ) : seedM ℓ ≤ 2 ^ ℓ * seedPerM + seedBaseM := by
  have hb : (9 + 2 ^ (ℓ + 7)) / 136 ≤ 2 ^ ℓ := by rw [pow_add]; omega
  have hblk := Nat.mul_le_mul_right seedBlockM hb
  unfold seedM keccak256M seedLen seedPerM seedBaseM
  rw [absorbWithM_eq, ← seedBlockM]
  simp only [loop, nth_eq]
  rw [pow_add] at hblk ⊢
  generalize 2 ^ ℓ = x at hblk ⊢
  generalize (9 + x * 2 ^ 7) / 136 = b at hblk ⊢
  ring_nf at hblk ⊢
  omega

/-- `bytecodeWordsF`'s price per instruction. -/
def bcPerM : ℕ :=
  gInstr + call 1 + gSlots + step + (7 * A + 4) + ctor 2 + step + 16 * (2 * get + 2 * step)

/-- `bytecodeWordsF`'s price but its instructions'. -/
def bcBaseM : ℕ :=
  call 1 + stop + (10 * A + 4) + letIn + stop + letIn + 16 * (2 * stop + 2 * step) + stop +
    loop 16 0 + body

/-- **The bytecode's words.** -/
theorem bytecodeWordsM_le (ℓ : ℕ) : bytecodeWordsM ℓ ≤ 2 ^ ℓ * bcPerM + bcBaseM := by
  unfold bytecodeWordsM bcPerM bcBaseM
  simp only [ofFn, loop, nth_eq, arrOfList]
  generalize 2 ^ ℓ = x
  ring_nf
  omega

/-- The models at `A = 3`: a duplex about `2^16`, a block `2^17.5`, the seed `2^19` per
instruction, a replay operation `2^17.3`, a commitment `2^17.7` more. -/
theorem sponge_eq : duplexM = 64801 ∧ absorbBlockM = 188679 ∧ seedPerM = 516416 ∧
    seedBaseM = 670787 ∧ bcPerM = 33677 ∧ bcBaseM = 30152 ∧ skelOpM = 166658 ∧
    commitOpM 64 = 222086 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
