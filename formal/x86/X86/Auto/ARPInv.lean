module

public import X86.Auto.ARPDefs
public import X86.Auto.ARPWalks
public import X86.Auto.ViewFn
public import X86.Auto.Outer
public import X86.Auto.Leaf
public import X86.Pilot.RoundPolySteps
public meta import X86.Auto.ARPWalks
public meta import X86.Sym

/-!
# `add_round_poly`: the erased entry, the invariants, the entry

The cuts run over the entry with the bytes `add_scalar` may change erased (`E0`: `self`'s last 232 bytes and the
stream's block, `At2H.erase`), the outer ranges the allocator's window below the frame and the registry (`OA`) with
the one-byte ranges `J` of the bytes `add_scalar` allocates and frees. The invariant is the classic `Tr` (the state
and the stream after the scalars sent so far, from `RoundPoly`'s kit) with the named values.
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf lenM capM ptrM blkM eqOf t0 Tr doneL fixOf geo)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- The bytes the calls may change: `self`'s last 232 and the stream's block. -/
def XB (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (selfOf m + BitVec.ofNat 64 24) 232 a ∨ InRange (ptrM m) (blkM m) a

/-- The entry with them erased. -/
noncomputable abbrev E0 (m : MachineData) : MachineData := eraseM m (XB m)

/-- The outer ranges: `add_scalar`'s and `grind`'s window below the frame, the registry. -/
noncomputable abbrev OA (m : MachineData) : List (BitVec 64 × Nat) := allocO (E0 m) 48 600

/-- **The invariant**: the named values, turn `j`, the transcript after the first `l` scalars of `doneL`. -/
def I (m : MachineData) (j l : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = BitVec.ofNat 64 (16 * nOf m) ∧ g 19 = BitVec.ofNat 64 (16 * fixOf m) ∧ g 20 = BitVec.ofNat 64 (16 * j) ∧
    j < nOf m ∧ Tr m d.dmem (doneL m l)

omit [XHost] in
theorem winBase_eq (m : MachineData) : winBase (E0 m) 48 600 = W 648 m := by
  unfold winBase W
  rw [show stack + 600 + 48 = stack + 648 by omega]
  rfl

end

end

end X86.Auto.ARP
