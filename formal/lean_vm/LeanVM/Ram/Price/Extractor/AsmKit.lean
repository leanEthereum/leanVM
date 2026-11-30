module

public import LeanVM.Ram.Price.Extractor.Kit

/-!
# Price models of the extractor's assembly: the kit

What the models of `extractF`'s other parts (`Price/Extractor/Asm*.lean`: Keccak-f, the sponge
and the seed, the paths, the words, the run, the top level) add to `Kit.lean`:

* the dictionary's read and write at a key of at most `28` limbs (`dget`, `dset`, `dictGet_le`):
  every key `extractF` builds is below `2^1792` (a packed state has `25` limbs, a tag a byte);
* a primitive on numbers below `2^128` (`num`: counts, indices, lengths, at most `6` limb
  operations), `2^k` as a shift (`pow2`);
* `K`'s power by a counter (`kpow`), a list's entry by a walk (`nth`), a match (`opt`);
* the prices taken from elsewhere (`g*`: T5's keys, the statement's decoders, the other agent's
  tables): each a cap, constant over every argument `extractF` passes, that the assembly proves
  of the real price.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price
open LeanVM.Machine (limbs)

@[expose] public section

/-! ## Constructs -/

/-- The most limbs of a dictionary key. -/
def keyLimbs : ℕ := 28

/-- The dictionary's value at a key of at most `keyLimbs` limbs. -/
def dget : ℕ := fetch + (keyLimbs + 1 + (keyLimbs + A)) + (keyLimbs + A) + put

/-- The dictionary's key set, at most `keyLimbs` limbs. -/
def dset : ℕ := 2 * fetch + (keyLimbs + 1 + (keyLimbs + A)) + (keyLimbs + A) + put

theorem limbs_key_le {k : ℕ} (hk : k + 1 < 2 ^ (64 * keyLimbs)) : limbs (k + 1) ≤ keyLimbs :=
  (LeanVM.Cost.limbs_le_iff (by decide)).2 hk

theorem dictGet_le {k : ℕ} (hk : k + 1 < 2 ^ (64 * keyLimbs)) : dictGet k ≤ dget := by
  have := limbs_key_le hk
  unfold dictGet dictCell dget
  omega

theorem dictSet_le {k : ℕ} (hk : k + 1 < 2 ^ (64 * keyLimbs)) : dictSet k ≤ dset := by
  have := limbs_key_le hk
  unfold dictSet dictCell dset
  omega

/-- A primitive on numbers below `2^128`: both fetched, at most six limb operations, put. -/
def num : ℕ := 2 * fetch + 6 + put

/-- `2 ^ k`, a shift. -/
def pow2 : ℕ := word

/-- `x ^ e` in `K` by `e` products. -/
def kpow (e : ℕ) : ℕ := e * (kmul + natCase + call 2 + body) + natCase + body

/-- A list's entry `i` (`getD`, `take`, `drop`, `++` up to `i`): a walk of `i + 1` cells. -/
def nth (i : ℕ) : ℕ := loop (i + 1) 0

/-- A match on an `Option`, a pair or a structure, its fields bound. -/
def opt : ℕ := case + fields 2

/-- A recursion that adds `c` a round is linear. -/
theorem rec_eq {f : ℕ → ℕ} {c : ℕ} (h : ∀ n, f (n + 1) = f n + c) : ∀ n, f n = n * c + f 0
  | 0 => by simp
  | n + 1 => by rw [h, rec_eq h n, Nat.add_mul, Nat.one_mul]; omega

theorem nth_mono {i i' : ℕ} (h : i ≤ i') : nth i ≤ nth i' :=
  loop_mono (by omega) le_rfl

theorem nth_eq (i : ℕ) : nth i = (i + 1) * step + stop := by
  simp [nth, loop]

/-! ## Prices taken as caps

Each is the price of a function `extractF` calls on a fixed shape, which another task prices:
the assembly proves the function's price below the cap. -/

/-- `fwdD d x` (T5): a packed key, a read, an unpacked state. -/
def gFwd : ℕ := 2 ^ 15
/-- `packState` (T5). -/
def gPack : ℕ := 2 ^ 13
/-- `unpackState` (T5). -/
def gUnpack : ℕ := 2 ^ 15
/-- `capKey` (T5). -/
def gCapKey : ℕ := 2 ^ 14
/-- `tagKey t k`, on every key `extractF` builds (T5). -/
def gTagKey : ℕ := 2 ^ 8
/-- `digestKey` (T5). -/
def gDigestKey : ℕ := 2 ^ 12
/-- `prog.instructions i`. -/
def gInstr : ℕ := 2 ^ 8
/-- `instructionSlots`. -/
def gSlots : ℕ := 2 ^ 13
/-- `versionTag`. -/
def gVersion : ℕ := 2 ^ 15
/-- `decSizesL`, on the sizes' history, but its `439` per bytecode word (`decSizesL_price_le`). -/
def gDecSizes : ℕ := 2 ^ 29
/-- `decBodyL`, on the body's history (`decBodyL_price_le`). -/
def gDecBody : ℕ := 2 ^ 29
/-- `skSizes` and `skBodyL lay ρ` built (`skBodyL_price_le`). -/
def gSkel : ℕ := 2 ^ 29
/-- `lvC μ R i`, the fold table's literal rebuilt (`lvC_price_le`). -/
def gLvC : ℕ := 2 ^ 19
/-- `layout.placement c`. -/
def gPlacement : ℕ := 2 ^ 17
/-- `boundaryOfStack`. -/
def gBoundary : ℕ := 2 ^ 18
/-- `hatTable`, `derivConsts` and `KConsts.std`, built once (the other agent's tables). -/
def gTables : ℕ := 2 ^ 28

/-- The kit at `A = 3`. -/
theorem asmKit_eq : dget = 103 ∧ dset = 109 ∧ num = 24 ∧ opt = 53 ∧ kpow 1 = 479 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
