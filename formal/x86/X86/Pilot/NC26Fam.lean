module

public import X86.Pilot.NC26Defs

/-!
# `New_call_26`'s dispatch family

`top_layers` (in `commit_words`) dispatches `New_call_26` over `0..n` tasks with the closure at RDX: `self` at 0,
`&layer` at 8, `&n_runs` at 16, the runs (`Range`-like pairs, 16 bytes each: a pointer and a length in words) at 24,
`width = 2^g` at 32, the runs' count at 40. Everything is read at the dispatch entry `m` (`dataOf m` the closure), as
`NC26`'s accessors read it at the task's entry.

The family (`fam`), for `ADispatchSpec` (`layers` allocates: `NC26.Post` gives `TaskOutA`'s `RegKept`): the task's
stack `stack + 272` bytes (`NC26.K`'s window), the read-only footprint (`ro`: the closure, `layer`, `n_runs`, the
runs' array, `self`, the twiddle rows of layers `layer..layer + g`, `butterfly`'s table), range `s..e`'s runs written
(`out`: runs `width s .. width e`), and its result (`post`): run `j` of task `t` is `layers`' output on the task's runs
at the dispatch entry, index `t / n_runs`.
-/

namespace X86.Pilot.NC26Fam

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.TransformCache

@[expose] public section

/-- The closure's words at the dispatch entry. -/
abbrev ca (m : MachineData) (o : Nat) : BitVec 64 := dataOf m + BitVec.ofNat 64 o
def selfA (m : MachineData) : BitVec 64 := word m.dmem (dataOf m)
def layA (m : MachineData) : BitVec 64 := word m.dmem (ca m 8)
def nrA (m : MachineData) : BitVec 64 := word m.dmem (ca m 16)
def rsA (m : MachineData) : BitVec 64 := word m.dmem (ca m 24)
def csA (m : MachineData) : Nat := (word m.dmem (ca m 32)).toNat
def totA (m : MachineData) : Nat := (word m.dmem (ca m 40)).toNat
def layN (m : MachineData) : Nat := (word m.dmem (layA m)).toNat
def nrN (m : MachineData) : Nat := (word m.dmem (nrA m)).toNat
def gA (m : MachineData) : Nat := Nat.log2 (csA m)
/-- Run `k`'s pointer and length in words. -/
def rpA (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (rsA m + BitVec.ofNat 64 (16 * k))
def rlA (m : MachineData) (k : Nat) : Nat := (word m.dmem (rsA m + BitVec.ofNat 64 (16 * k + 8))).toNat

/-- Run `j` of task `t`'s word `w` at the end. -/
def outA (m : MachineData) (t j w : Nat) : BitVec 64 :=
  Lay.colF (Lay.preP (twv m.dmem (selfA m)) (gA m) (layN m) (BitVec.ofNat 64 (t / nrN m)) (gA m))
    (fun k => word m.dmem (rpA m (csA m * t + k) + BitVec.ofNat 64 (8 * w))) j

section
variable [AllocModel] [XHostV]

/-- **The family.** -/
def fam : Family where
  S := stack + 272
  ro := fun m p => InRange (dataOf m) 48 p ∨ InRange (layA m) 8 p ∨ InRange (nrA m) 8 p ∨
    InRange (rsA m) (16 * totA m) p ∨ InRange (selfA m) 32 p ∨
    (∃ i < gA m, InRange (rowAt m.dmem (selfA m) (layN m + i)) (8 * (layN m + i)) p) ∨ InRange Lay.tbl 16 p
  out := fun m s e p => e ≤ nOf m ∧ ∃ k, csA m * s ≤ k ∧ k < csA m * e ∧ InRange (rpA m k) (8 * rlA m k) p
  post := fun m s e _ m1' => ∀ t, s ≤ t → t < e → ∀ j < csA m, ∀ w < rlA m (csA m * t),
    word m1'.dmem (rpA m (csA m * t + j) + BitVec.ofNat 64 (8 * w)) = outA m t j w

end

end

end X86.Pilot.NC26Fam
