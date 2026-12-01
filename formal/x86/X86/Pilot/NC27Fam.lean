module

public import X86.Pilot.NC27Defs

/-!
# `New_call_27`'s dispatch family

`transform` (in `commit_words`) dispatches `New_call_27` over `0..n` tasks with the closure at RDX: `self` at 0,
`&num_ntts` at 8, `&split` at 16, `done`'s data at 24 and vtable at 32, the elements (`(block, out)` pairs, 32 bytes
each) at 40, the chunk width at 48, the elements' count at 56. Every block `num_ntts * 2^R` words, every `out` `2^R`
digests. Everything is read at the dispatch entry `m` (`dataOf m` the closure), as `NC27`'s accessors read it at the
task's entry.

The family (`fam R`), for `ADispatchSpec` (tasks allocate: `NC27.PostK` gives `TaskOutA`'s `RegKept`): the task's
stack `NC27.wsz R + 128` bytes (`NC27.K`'s window), the read-only footprint (`ro`: the closure, `num_ntts`, `split`,
the elements, `self`, the twiddle rows of layers `split..split + R`, `butterfly`'s table, `done`'s data and vtable, the
hasher, `hash_many`'s tables), range `s..e`'s blocks and `out`s written (`out`), and its result (`post`): task `t`'s
block `tic` of layers `split..split + R` at index `t` over the dispatch entry's block, its digest `i` the first four
lanes of `LeafHasher::hash` of row `i` of the final block.
-/

namespace X86.Pilot.NC27Fam

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.TransformCache X86.Pilot.LeafHash
open X86.Pilot.KeccakF (rcL)
open X86.Pilot.PermuteAvx2 (m0L m1L)
open X86.Pilot.HashMany (endL)

@[expose] public section

section
variable [XHostV]

/-- `hash_many`'s tables. -/
def TabR (p : BitVec 64) : Prop :=
  InRange (KeccakF.tbl rcL) 192 p ∨ InRange (KeccakF.tbl m0L) 32 p ∨ InRange (KeccakF.tbl m1L) 32 p ∨
    InRange (KeccakF.tbl endL) 8 p

end

/-- The closure's words at the dispatch entry. -/
abbrev ca (m : MachineData) (o : Nat) : BitVec 64 := dataOf m + BitVec.ofNat 64 o
def selfA (m : MachineData) : BitVec 64 := word m.dmem (dataOf m)
def nnA (m : MachineData) : BitVec 64 := word m.dmem (ca m 8)
def spA (m : MachineData) : BitVec 64 := word m.dmem (ca m 16)
def cloA (m : MachineData) : BitVec 64 := word m.dmem (ca m 24)
def vtA (m : MachineData) : BitVec 64 := word m.dmem (ca m 32)
def bkA (m : MachineData) : BitVec 64 := word m.dmem (ca m 40)
def csA (m : MachineData) : Nat := (word m.dmem (ca m 48)).toNat
def totA (m : MachineData) : Nat := (word m.dmem (ca m 56)).toNat
def nnN (m : MachineData) : Nat := (word m.dmem (nnA m)).toNat
def splN (m : MachineData) : Nat := (word m.dmem (spA m)).toNat
def hsA (m : MachineData) : BitVec 64 := word m.dmem (cloA m)
/-- Task `t`'s block and `out`, and a block's words. -/
def bTA (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (bkA m + BitVec.ofNat 64 (32 * (csA m * t)))
def oTA (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (bkA m + BitVec.ofNat 64 (32 * (csA m * t) + 16))
def bNA (m : MachineData) (R : Nat) : Nat := nnN m * 2 ^ R

/-- Task `t`'s block at the end. -/
def TTA (m : MachineData) (R t : Nat) : Nat → BitVec 64 :=
  tic (twv m.dmem (selfA m)) (nnN m) R (splN m) (BitVec.ofNat 64 t)
    (fun i => word m.dmem (bTA m t + BitVec.ofNat 64 (8 * i)))

section
variable [AllocModel] [XHostV]

/-- **The family.** -/
def fam (R : Nat) : Family where
  S := NC27.wsz R + 128
  ro := fun m p => InRange (dataOf m) 64 p ∨ InRange (nnA m) 8 p ∨ InRange (spA m) 8 p ∨
    InRange (bkA m) (32 * totA m) p ∨ InRange (selfA m) 32 p ∨
    (∃ j < R, InRange (rowAt m.dmem (selfA m) (splN m + j)) (8 * (splN m + j)) p) ∨ InRange tbl 16 p ∨
    InRange (cloA m) 8 p ∨ InRange (vtA m) 48 p ∨ InRange (hsA m) 216 p ∨ TabR p
  out := fun m s e p => e ≤ DispatchKit.nOf m ∧ ∃ t, s ≤ t ∧ t < e ∧
    (InRange (bTA m t) (8 * bNA m R) p ∨ InRange (oTA m t) (NC27.oN R) p)
  post := fun m s e _ m1' => ∀ t, s ≤ t → t < e →
    (∀ i < bNA m R, word m1'.dmem (bTA m t + BitVec.ofNat 64 (8 * i)) = TTA m R t i) ∧
    ∀ i < 2 ^ R, ∀ j < 4, word m1'.dmem (oTA m t + BitVec.ofNat 64 (32 * i + 8 * j)) =
      (X86.Model.Keccak.lane (leafH m1'.dmem (hsA m) (bTA m t) i) j).toBitVec

end

end

end X86.Pilot.NC27Fam
