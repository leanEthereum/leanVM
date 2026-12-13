module

public import Zkvm.Extraction.AgreementSet.Fast.Sponge
public import Zkvm.Extraction.AgreementSet.TopC
import Snark.Sponge.KeccakHash

/-!
# The bytecode's hash on its own table of first forward answers

The first forward answers, in table `tagHash`: a forward query's input, packed, holds its answer's
number plus one unless it holds one already (`fwdHStepD`), read back by `fwdHD`. A fold of it from
an empty table answers as `fwdF (fwdIndex qs)` (**`fwdHD_foldl`**) and keeps the other tables
(`keeps_fwdHStepD`).

Keccak-256 through `fwdHD` (`keccak256HD`, a block's lanes read in one walk, `blockLanes`), and
the seed whose hash reads `tagHash` and whose last permutation reads `tagFwd` (**`seedHD_eq`**).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open Common Common.Parameters Common.Transcript Snark Cost.Ram
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash Snark.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Ram
open Common (PermutationQuery)

@[expose] public section

/-! ## The table -/

/-- One query into table `tagHash`: a forward query's answer kept unless its input has one. -/
def fwdHStepD (d : Dict) : PermutationQuery KeccakState × KeccakState → Dict
  | (.forward x, y) =>
    if d.get (tagKey tagHash (packState x)) = 0 then
      d.set (tagKey tagHash (packState x)) (packState y + 1)
    else d
  | (.inverse _, _) => d

/-- The permutation table `tagHash` answers. -/
def fwdHD (d : Dict) (x : KeccakState) : Option KeccakState :=
  let v := d.get (tagKey tagHash (packState x))
  if v = 0 then none else some (unpackState (v - 1))

theorem fwdHD_set (d : Dict) (x x' y : KeccakState) :
    fwdHD (d.set (tagKey tagHash (packState x)) (packState y + 1)) x' =
      if x = x' then some y else fwdHD d x' := by
  unfold fwdHD
  rw [get_set_tagKey d (by decide) (by decide)]
  by_cases h : x = x'
  · subst h
    simp [unpackState_packState]
  · simp [packState_inj, Ne.symm h, h]

theorem fwdHD_foldl_or (qs : List (PermutationQuery KeccakState × KeccakState)) (d : Dict)
    (x : KeccakState) :
    fwdHD (qs.foldl fwdHStepD d) x = (fwdHD d x).or (RpmVcv.firstForward qs x) := by
  induction qs generalizing d with
  | nil => simp [RpmVcv.firstForward]
  | cons q qs ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨q, y⟩ := q
    cases q with
    | inverse z => simp [fwdHStepD, RpmVcv.firstForward]
    | forward z =>
      simp only [fwdHStepD, RpmVcv.firstForward, List.find?_cons]
      by_cases hd : d.get (tagKey tagHash (packState z)) = 0
      · simp only [hd, ↓reduceIte, fwdHD_set]
        by_cases hx : z = x
        · subst hx
          have hn : fwdHD d z = none := by simp [fwdHD, hd]
          simp [hn]
        · simp [hx]
      · simp only [hd, ↓reduceIte]
        by_cases hx : z = x
        · subst hx
          obtain ⟨v, hv⟩ : ∃ v, fwdHD d z = some v := ⟨_, by simp [fwdHD, hd]; rfl⟩
          simp [hv]
        · simp [hx]

/-- **The table answers as the index of first forward answers**, from an empty table. -/
theorem fwdHD_foldl (qs : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    (hd : Fresh d tagHash) : fwdHD (qs.foldl fwdHStepD d) = fwdF (fwdIndex qs) := by
  funext x
  rw [fwdF_fwdIndex, fwdHD_foldl_or]
  simp [fwdHD, hd _]

theorem keeps_fwdHStepD (d : Dict) (q : PermutationQuery KeccakState × KeccakState) :
    Keeps [tagHash] d (fwdHStepD d q) := by
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse z => exact Keeps.refl _ _
  | forward z =>
    by_cases hd : d.get (tagKey tagHash (packState z)) = 0
    · simp only [fwdHStepD, hd, ↓reduceIte]
      exact Keeps.set (t := tagHash) (by decide) List.mem_cons_self _ _ _
    · simp only [fwdHStepD, hd, ↓reduceIte]
      exact Keeps.refl _ _

/-! ## Keccak-256 and the seed -/

/-- `absorbBlockWith` at `fwdHD d`, the block's lanes read in one pass. -/
def absorbBlockHD (d : Dict) (state : KeccakState) (block : List UInt8) : Option KeccakState :=
  let lanes := (blockLanes 17 block).toArray
  fwdHD d (blockInput state fun i ↦ lanes.getD i 0)

theorem absorbBlockHD_eq (d : Dict) (state : KeccakState) (block : List UInt8) :
    absorbBlockHD d state block = absorbBlockWith (m := Option) (fwdHD d) state block := by
  have h := blockInput_congr state (f := fun i ↦ (blockLanes 17 block).toArray.getD i 0)
    (g := littleEndianLane block) fun i hi ↦ by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
        getD_blockLanes 17 block i hi]
  rw [absorbBlockHD]
  exact congrArg (fwdHD d) h

/-- `absorbWith` at `fwdHD d`: a whole block read off the data, not cut off it. -/
def absorbWithHD (d : Dict) : ℕ → KeccakState → List UInt8 → Option KeccakState
  | 0, state, data => absorbBlockHD d state (padBlock data)
  | n + 1, state, data =>
    match absorbBlockHD d state data with
    | some state => absorbWithHD d n state (data.drop rate)
    | none => none

theorem absorbBlockHWith_take (d : Dict) (state : KeccakState) (data : List UInt8) :
    absorbBlockWith (m := Option) (fwdHD d) state (data.take rate) =
      absorbBlockWith (m := Option) (fwdHD d) state data :=
  congrArg (fwdHD d) (blockInput_congr state fun _ hi ↦ littleEndianLane_take data hi)

theorem absorbWithHD_eq (d : Dict) :
    ∀ (n : ℕ) (state : KeccakState) (data : List UInt8),
      absorbWithHD d n state data = absorbWith (m := Option) (fwdHD d) n state data
  | 0, _, _ => absorbBlockHD_eq _ _ _
  | n + 1, state, data => by
    rw [absorbWithHD, absorbWith, absorbBlockHD_eq, absorbBlockHWith_take]
    cases absorbBlockWith (m := Option) (fwdHD d) state data with
    | none => rfl
    | some s => exact absorbWithHD_eq d n s _

/-- `keccak256With` at `fwdHD d`. -/
def keccak256HD (d : Dict) (data : List UInt8) : Option Digest256 :=
  match absorbWithHD d (data.length / rate) (Vector.replicate 25 0) data with
  | some s => some #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]
  | none => none

theorem keccak256HD_eq (d : Dict) (data : List UInt8) :
    keccak256HD d data = Common.KeccakHash.keccak256With (m := Option) (fwdHD d) data := by
  unfold keccak256HD Common.KeccakHash.keccak256With
  rw [absorbWithHD_eq]
  cases absorbWith (m := Option) (fwdHD d) _ _ data <;> rfl

/-- The seed: the bytecode hashed through `fwdHD d`, the seed's permutation read from `fwdD d`. -/
def seedHD (d : Dict) (bytecode : List K) (publicInput : Digest256) : Option KeccakState :=
  match keccak256HD d (versionTag ++ bytecode.flatMap K.toBytes) with
  | some iv => fwdD d (seedInput iv publicInput)
  | none => none

theorem seedHD_eq (d : Dict) (bytecode : List K) (publicInput : Digest256) :
    seedHD d bytecode publicInput =
      seedWithHash (Common.KeccakHash.keccak256With (m := Option) (fwdHD d)) (fwdD d) bytecode
        publicInput := by
  unfold seedHD seedWithHash fiatShamirIvWithHash
  rw [keccak256HD_eq]
  cases Common.KeccakHash.keccak256With (m := Option) (fwdHD d) _ <;> rfl

end

end LeanVM.Extraction.AgreementSet.Direct
