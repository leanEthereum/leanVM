module

public import Zkvm.Cost.Price.Extractor.AsmSponge
public import Isa.Semantics.Lemmas
public import Zkvm.FiatShamir.WithHash

/-!
# Price models: the replay's paths and the preimage index

The models (`AsmKit.lean`) of `AgreementSet/Fast/{Block,Replay,Preimage}.lean`: a path's entries
(`nodeKey`), a block read off two packed states (`laneOf`, `blockBytesP`, `topLane`, `topByte`,
`topLen`, `unpadLenP`) and the index's lookups (`pathBytesD`, `preimageInD`). No state is unpacked:
a number of at most `keyLimbs` limbs costs `bigOp` an operation, `bigMod l` a remainder by a number
of `l` limbs.

* `pathBytesM k`: `k` ancestors, each read once (three entries) and its block's bytes off the
  packed states (`blockBytesPM`). A lookup of `len` bytes walks at most `len / 136 + 1` of them
  (the path's length is `136` per ancestor, at most `len + 136`).
* `unpadLenPM`: the block unpadded on its number, a scan of `17` lanes, then `8` bytes, no list
  of bytes.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## Numbers of a state's size -/

/-- An operation on numbers of at most `keyLimbs` limbs: both fetched, at most `keyLimbs` limb
operations (`Op.price`), put. -/
def bigOp : ℕ := 2 * fetch + keyLimbs + put

/-- A remainder of a number of at most `keyLimbs` limbs by one of `l`: the quotient and the
product, at most `keyLimbs·l` limb operations each, the difference (`Op.price`). -/
def bigMod (l : ℕ) : ℕ := 2 * fetch + 2 * keyLimbs * l + keyLimbs + put

/-- `laneOf n i`: the shift, the low `64` bits (a remainder by `2^64`, two limbs). -/
def laneOfM : ℕ := call 2 + word + bigOp + bigMod 2 + body

/-! ## Paths as entries -/

/-- `nodeKey j f`. -/
def nodeKeyM : ℕ := call 2 + 2 * num + gTagKey + body

/-- An entry of a path read. -/
def entryM : ℕ := nodeKeyM + dget

/-- `blockBytesP s x`: the `xor`, per rate lane its word and its bytes appended. -/
def blockBytesPM : ℕ :=
  call 2 + bigOp + letIn + range 17 + loop 17 (lam + laneOfM + wordBytesM + nth 8) + body

/-! ## Unpadding a block -/

/-- `topLane V n`, `n` rounds: a shift, a test. -/
def topLaneM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => topLaneM n + (natCase + word + bigOp + num + case + call 2 + ctor 1 + body)

/-- `topByte u n`, `n` rounds: a shift, a test. -/
def topByteM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => topByteM n + (natCase + word + bigOp + num + case + call 2 + ctor 1 + body)

/-- `topLen V`: the lane, its shift, its byte, the length. -/
def topLenM : ℕ :=
  call 1 + call 2 + topLaneM 17 + opt + word + bigOp + call 2 + topByteM 8 + opt + 2 * word +
    ctor 1 + body

/-- `unpadLenP s x`: the block's number (a remainder by `2^1088`, `18` limbs), its top bit, the
rest scanned. -/
def unpadLenPM : ℕ :=
  call 2 + 2 * bigOp + bigMod 18 + letIn + bigOp + num + case + 2 * bigOp + bigMod 18 + call 1 +
    topLenM + body

/-! ## The index -/

/-- `pathBytesD d i acc` over `k` ancestors: per ancestor its parent read, its block's states
read and the block prepended. -/
def pathBytesM : ℕ → ℕ
  | 0 => call 3 + entryM + letIn + num + case + body
  | k + 1 => pathBytesM k +
      (entryM + letIn + num + case + 2 * entryM + call 2 + blockBytesPM + nth 136 + call 3 + body)

/-- `preimageInD d dg len`: the entry, the path's bytes, `len` of them. -/
def preimageInM (len : ℕ) : ℕ :=
  call 3 + gDigestKey + gTagKey + dget + letIn + 2 * num + case + call 3 +
    pathBytesM (len / 136 + 1) + nth len + ctor 1 + body

/-! ## Closed forms -/

theorem pathBytesM_eq (k : ℕ) : pathBytesM k =
    k * (entryM + letIn + num + case + 2 * entryM + call 2 + blockBytesPM + nth 136 + call 3 +
      body) + (call 3 + entryM + letIn + num + case + body) :=
  rec_eq (fun _ ↦ rfl) _

/-- The models at `A = 3`: a block unpadded, an ancestor walked (its block's `136` bytes as a
list). -/
theorem nodes_eq : unpadLenPM = 10642 ∧ pathBytesM 1 - pathBytesM 0 = 301610 := by
  refine ⟨rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
