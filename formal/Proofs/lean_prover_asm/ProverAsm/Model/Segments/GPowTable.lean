module

public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Execute.GPow

/-!
# The g-power table the segments share

A segment reads the shared table through `SharedGPowTable` (`covers`, `lookup`, `find`). What the
merge's proof assumes of those reads is `LawfulSharedGPowTable`: on a good table (`Inv` of
`LawfulGPowTable`) a covered `pow` is the power, `grow_to` covers its index, coverage is downward
closed, an announced exponent is a logarithm below `MAX_INDEX`, and `find` is the logarithm below
its bound.

The model of `GPow` (`ProverAsm.Model.Hints.GPow`, `hints.rs:38`) is an instance of both, as of
`GPowTable` and `LawfulGPowTable` (`ProverAsm.Model.Execute.GPow`), from its soundness
(`ProverAsm.Model.Hints.Equiv`), so none of them is an assumption about the Rust's table.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (GPowTable LawfulGPowTable)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- What the merge's proof assumes of the shared table's reads. -/
class LawfulSharedGPowTable (T : Type) [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] :
    Prop where
  pow_covers {t : T} {k : Nat} : LawfulGPowTable.Inv t → SharedGPowTable.covers t k = true →
    GPowTable.pow t k = g ^ k
  covers_growTo {t : T} {k : Nat} : LawfulGPowTable.Inv t → k < Execute.maxIndex →
    SharedGPowTable.covers (GPowTable.growTo t k) k = true
  covers_mono {t : T} {k k' : Nat} : SharedGPowTable.covers t k = true → k' ≤ k →
    SharedGPowTable.covers t k' = true
  covers_lt {t : T} {k : Nat} : LawfulGPowTable.Inv t → SharedGPowTable.covers t k = true →
    k < Execute.maxIndex
  lookup_sound {t : T} {x : K} {k : Nat} : LawfulGPowTable.Inv t →
    SharedGPowTable.lookup t x = some k → g ^ k = x ∧ k < Execute.maxIndex
  find_iff {t : T} {x : K} {bound k : Nat} : LawfulGPowTable.Inv t → bound ≤ Execute.maxIndex →
    (SharedGPowTable.find t x bound = some k ↔ k < bound ∧ g ^ k = x)

/-- `GPow`'s reads a segment makes. -/
instance : SharedGPowTable GPow where
  covers := GPow.covers
  lookup := GPow.lookup
  find := GPow.findBelow

instance : LawfulSharedGPowTable GPow where
  pow_covers ht hk := ht.pow_eq hk
  covers_growTo ht hk := (ht.growTo hk).2.1
  covers_mono {t k k'} hk hle := by
    change t.covers k' = true
    change t.covers k = true at hk
    rw [GPow.covers_iff] at hk ⊢
    exact lt_of_le_of_lt (Nat.div_le_div_right hle) hk
  covers_lt {t k} ht hk := by
    change t.covers k = true at hk
    rw [GPow.covers_iff] at hk
    have := ht.strides_le
    change k < 2 ^ 30
    omega
  lookup_sound ht h := ht.lookup h
  find_iff ht hb := ht.findBelow _ hb _

end

end ProverAsm.Model.Segments
