module

public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import NativeRustcVm.RodataLemmas
public import NativeRustcArm.Spec.Keccak

/-!
# The read-only data of `leanvm_verify`'s AArch64 program

Each item of `NativeRustcVmArm.Vm.rodata` is at its label (`itemLabel`, `rodataAddr`).
`RodataAt m n` says every item's bytes are there, not wrapping around, apart from the `n` bytes
below SP: the precondition of a function reading the data. The labels follow `Item.all`, in
assembly order.

The program's data is exactly these bytes by `NativeRustcVmArm.Rodata.data_eq`
(`NativeRustcVmArm/Rodata/Items.lean`).
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeRustcVm.Data

@[expose] public section

/-- Each item's label in the AArch64 program. -/
def itemLabel : Item → Label
  | .zero => Vm.Symbols.rodata0Label
  | .one => Vm.Symbols.rodata1Label
  | .keccakOutputWindows => Vm.Symbols.rodata2Label
  | .keccakInputWindows => Vm.Symbols.rodata3Label
  | .rmfeProject => Vm.Symbols.rodata4Label
  | .keccakRC => Vm.Symbols.rodata5Label
  | .yInv => Vm.Symbols.rodata6Label
  | .rmfeEmbed => Vm.Symbols.rodata7Label
  | .keccakRho => Vm.Symbols.rodata8Label
  | .tuples => Vm.Symbols.rodata9Label
  | .tables => Vm.Symbols.rodata10Label
  | .padding => Vm.Symbols.rodata11Label
  | .pushBlocks => Vm.Symbols.rodata12Label
  | .pullBlocks => Vm.Symbols.rodata13Label
  | .countBlocks => Vm.Symbols.rodata14Label
  | .perChallenge => Vm.Symbols.rodata15Label
  | .queryTable => Vm.Symbols.rodata16Label
  | .queryLevels => Vm.Symbols.rodata17Label
  | .forms => Vm.Symbols.rodata18Label
  | .terms => Vm.Symbols.rodata19Label
  | .keccakSlot => Vm.Symbols.rodata20Label
  | .keccakVirtual => Vm.Symbols.rodata21Label

section
variable [Kraken.Labels]

/-- An item's address: its label's. -/
def rodataAddr (t : Item) : BitVec 64 := (Kraken.label! (itemLabel t)).toBitVec

/-- **The read-only data at its labels**, apart from the `n` bytes below SP. -/
def RodataAt (m : MachineData) (n : Nat) : Prop :=
  NativeRustcVm.RodataAt m.dmem rodataAddr (stackBelow m n) n

/-- The `n` bytes from `a` are apart from every item of the read-only data. -/
def RodataApart (a : BitVec 64) (n : Nat) : Prop := NativeRustcVm.RodataApart rodataAddr a n

end

end

namespace RodataAt

public section

variable [Kraken.Labels] {m : MachineData} {n : Nat}

theorem bytesAt (h : RodataAt m n) (t : Item) :
    NativeRustcVm.BytesAt m.dmem (rodataAddr t) t.bytes :=
  NativeRustcVm.RodataAt.bytesAt h t

theorem noWrap (h : RodataAt m n) (t : Item) : NativeRustcVm.NoWrap (rodataAddr t) t.bytes.length :=
  NativeRustcVm.RodataAt.noWrap h t

theorem apart (h : RodataAt m n) (t : Item) :
    NativeRustcVm.Apart (rodataAddr t) t.bytes.length (stackBelow m n) n :=
  NativeRustcVm.RodataAt.apart h t

/-- The data stays at its labels in a state whose memory changed only in the stack, apart from a
stack range inside the first. -/
theorem mono {m' : MachineData} {n' : Nat} (h : RodataAt m n)
    (hs : NativeRustcVm.SameOutside m.dmem m'.dmem (NativeRustcVm.InRange (stackBelow m n) n))
    (hsb : NativeRustcVm.NoWrap (stackBelow m n) n)
    (h1 : (stackBelow m n).toNat ≤ (stackBelow m' n').toNat)
    (h2 : (stackBelow m' n').toNat + n' ≤ (stackBelow m n).toNat + n) : RodataAt m' n' :=
  NativeRustcVm.RodataAt.mono (NativeRustcVm.RodataAt.of_sameOutside h hs hsb) h1 h2

/-- The data stays at its labels in a state of the same memory, apart from a stack range inside
the first. -/
theorem mono_of_dmem {m' : MachineData} {n' : Nat} (h : RodataAt m n) (hd : m'.dmem = m.dmem)
    (h1 : (stackBelow m n).toNat ≤ (stackBelow m' n').toNat)
    (h2 : (stackBelow m' n').toNat + n' ≤ (stackBelow m n).toNat + n) : RodataAt m' n' := by
  have : NativeRustcVm.RodataAt m'.dmem rodataAddr (stackBelow m n) n := hd ▸ h
  exact NativeRustcVm.RodataAt.mono this h1 h2

end

end RodataAt

end NativeRustcVmArm
