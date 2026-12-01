module

public import X86.Pilot.CovDefs
public import X86.Pilot.CovExitWalks
public import X86.Pilot.CovModel

/-!
# `coverage::sorted_firsts`: the postcondition and the exit

`Post`: `out` holds `Vec { cap: n, ptr, len }` with `len = |sorted_firsts(claims)|`, `ptr` dangling (8) at `n = 0`,
else a block born in the call, live with `8 n` bytes, whose first `len` words are the result; the caller's registry
entries kept; every byte outside `out`, the block, the registry, the callees' window and the frame as it was.

`exit238`: from the exit's cut, the walk writes R13, R12, RAX to `out` and returns.
-/

namespace X86.Pilot.Cov

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [AllocModel]

/-- Claim `i`'s 64 bytes at the entry. -/
def keyOf (m : MachineData) (i : Nat) : List UInt8 :=
  (List.range 64).map fun r => (m.dmem.get? (clOf m + BitVec.ofNat 64 (64 * i + r))).getD 0

/-- `sorted_firsts(claims)`. -/
def firsts (m : MachineData) : List Nat := CovModel.sortedFirsts (keyOf m) (nOf m)

/-- The result's pointer. -/
def ptrOf (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The postcondition. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (nOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (firsts m).length ∧
    (nOf m = 0 → ptrOf m m' = BitVec.ofNat 64 8) ∧
    (nOf m ≠ 0 → HeapBlk m (ptrOf m m') (nOf m * 8) m' ∧
      ∀ t < (firsts m).length, word m'.dmem (ptrOf m m' + BitVec.ofNat 64 (8 * t)) =
        BitVec.ofNat 64 ((firsts m).getD t 0)) ∧
    Keep m m' ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ (nOf m ≠ 0 ∧ InRange (ptrOf m m') (nOf m * 8) q) ∨
      InRange base size q ∨ InRange (winBase m 176 120) (stack + 120) q ∨
      InRange (rspOf m - BitVec.ofNat 64 176) 176 q) ∧
    Saved m m'

end

/-- **A word a leaf wrote** at offset `o` of a region. -/
theorem leaf_wordAt [Labels] {S : SState} {env : Env} {d : MachineData} (hm : Match env S d) (hwf : env.WF) {r : Nat}
    {b : BitVec 64} {sz o : Nat} (hb : env.regions[r]? = some (b, sz)) (h8 : o + 8 ≤ sz) :
    word d.dmem (b + BitVec.ofNat 64 o) = (loadSym S.mem r o 8).eval env := by
  have h := (hm.loadSym hwf hb (o := o) (n := 8) h8 (by decide)).1
  unfold word
  rw [h]
  simp

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData}

end

end

end X86.Pilot.Cov
