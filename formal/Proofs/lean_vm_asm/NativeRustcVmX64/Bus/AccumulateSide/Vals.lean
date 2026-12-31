module

public import NativeRustcVmX64.Bus.AccumulateSide.Calls

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Bus.AccumulateSide

@[expose] public section

abbrev noWrites (_ : BitVec 64) : Prop := False

theorem noWrites_outs {m0 : MachineData} : ∀ q, noWrites q → outs m0 q := fun _ h ↦ h.elim

/-- Argument spills kept until the beginning of the table loop. -/
def frontCore : List (Sym × Nat) :=
  [(Lw 56, 0), (Lw 144, 1), (Lw 16, 2), (Lw 72, 3), (Lw 136, 4), (Lw 128, 5), (Lw 64, 6)]

def frontArgs : List (Sym × Nat) :=
  [(Rg .r9, 0), (Rg .r8, 1), (Rg .rcx, 2), (Rg .rdx, 3), (Rg .rsi, 4), (Rg .rdi, 5)]

def knownSum : List (Sym × Nat) := [(Rg .rax, 13), (Rg .rdx, 14), (Rg .rcx, 15)]
def knownSpill : List (Sym × Nat) := [(Lw 120, 13), (Lw 104, 14), (Lw 112, 15)]
def onesSum : List (Sym × Nat) := [(Rg .r13, 16), (Rg .rbp, 17), (Rg .rbx, 18)]
def betaSpill : List (Sym × Nat) := [(Lw 96, 10), (Lw 88, 11), (Lw 80, 12)]
def knownFixed : List (Sym × Nat) := frontCore ++ betaSpill ++ [(Rg .r15, 7), (Lw 8, 19)]
def knownCursor : List (Sym × Nat) := [(Rg .r13, 21), (Rg .r14, 22)]
def knownHead : List (Sym × Nat) := knownFixed ++ knownCursor ++ knownSum ++ [(Rg .r11, 8), (Rg .rdi, 9)]
def knownAfter : List (Sym × Nat) := frontCore ++ [(Rg .r15, 7), (Rg .r11, 8)] ++ knownSum
def onesFixed : List (Sym × Nat) := frontCore ++ knownSpill ++ [(Rg .r14, 23), (Rg .r12, 24)]
def onesHead : List (Sym × Nat) := onesFixed ++ onesSum ++ [(Rg .r15, 25), (Rg .r11, 8)]
def frontDone : List (Sym × Nat) := frontCore ++ knownSpill ++ onesSum ++ [(Rg .r11, 8)]
def entrySpill : List (Sym × Nat) := frontCore ++ [(Rg .r15, 7), (Rg .r11, 8), (Rg .rdi, 9), (Lw 8, 20)] ++ knownSum

section
variable [Labels]

/-- Invariant values at either framework loop. The other loop's count can remain zero. -/
def frontV (SL : BusLayoutW) (m0 : MachineData) (i j : Nat) : Nat → UInt64
  | 0 => UInt64.ofBitVec (reg m0 .r9)
  | 1 => UInt64.ofBitVec (reg m0 .r8)
  | 2 => UInt64.ofBitVec (reg m0 .rcx)
  | 3 => UInt64.ofBitVec (reg m0 .rdx)
  | 4 => UInt64.ofBitVec (reg m0 .rsi)
  | 5 => UInt64.ofBitVec (reg m0 .rdi)
  | 6 => SL.framework.size.toUInt64
  | 7 => UInt64.ofBitVec (off (stackArg m0 1) 16)
  | 8 => UInt64.ofBitVec (stackArg m0 7)
  | 9 => 8
  | 10 => (betaA m0).c0
  | 11 => (betaA m0).c1
  | 12 => (betaA m0).c2
  | 13 => (knA SL m0 i).c0
  | 14 => (knA SL m0 i).c1
  | 15 => (knA SL m0 i).c2
  | 16 => (onesF SL (ptA m0) j).c0
  | 17 => (onesF SL (ptA m0) j).c1
  | 18 => (onesF SL (ptA m0) j).c2
  | 19 => (16 * cA SL m0).toUInt64
  | 20 => (cA SL m0).toUInt64
  | 21 => (16 * i).toUInt64
  | 22 => UInt64.ofBitVec (off (stackArg m0 2) (16 + 24 * i))
  | 23 => UInt64.ofBitVec (off (stackArg m0 1) (16 + 16 * SL.framework.size))
  | 24 => 0
  | 25 => UInt64.ofBitVec (off (stackArg m0 1) (16 + 16 * j))
  | _ => 0

end
end
end NativeRustcVmX64.Bus.AccumulateSide
