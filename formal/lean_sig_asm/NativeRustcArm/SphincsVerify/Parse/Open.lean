module

public import NativeRustcArm.SphincsVerify.Parse.Call
public import NativeRustc.Sphincs.ParseMem

/-!
# The openings' loop: its invariant

At `b3`, turn `c` (`AtOpen c`): the frame, the key at `56` (the message pointer's word at `48`),
the randomizer's copy at `10024`, the first `c` openings of the parsed signature at `10520`
(`openPre`), and the loop's registers.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

namespace Run

variable (r : Run)

/-- The first `c` FORS openings in rustc's layout, from the raw signature. -/
def openPre (c : Nat) : List UInt8 := ((List.range c).map (ParseMem.obytesB r.sigBytes)).flatten

/-- What the parse keeps while it builds the openings: the key, the message pointer's word, the
randomizer's copy, the openings built. -/
def OpenMem (c : Nat) (d : DataMem) : Prop :=
  BytesAt d (r.off 56) r.pkBytes ∧ BytesAt d (r.off 48) (wordBytes (UInt64.ofBitVec r.msgPtr)) ∧
    BytesAt d (r.off 10024) r.sig.randomizer ∧ BytesAt d (r.off 10520) (r.openPre c)

/-- The loop's registers at turn `c`. -/
def OpenRegs (c : Nat) (m : MachineData) : Prop :=
  RegIs m .X19 5544 ∧ RegIs m .X20 r.sigPtr ∧ RegIs m .X21 (r.off 22544) ∧
    RegIs m .X22 (r.off 23840) ∧ RegIs m .X23 (r.off 92) ∧ RegIs m .X24 (r.off 10024) ∧
    RegIs m .X25 (r.sigPtr + BitVec.ofNat 64 (108 + 198 * c)) ∧ RegIs m .X26 (r.off 10520) ∧
    RegIs m .X27 (r.sigPtr + BitVec.ofNat 64 5562) ∧
    RegIs m .X28 (BitVec.ofNat 64 (2 ^ 64 - 5544 + 198 * c))

/-- **At `b3`, turn `c`.** -/
def AtOpen (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m

end Run

end

end NativeRustcArm.SphincsVerifyProof
