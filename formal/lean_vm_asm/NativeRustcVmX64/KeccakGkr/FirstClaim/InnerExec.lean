module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec
public meta import NativeRustcVmX64.Code.Vm.FirstClaim
public meta import NativeRustcVmX64.Transcript.Frame

/-! The two register allocations of the `first_claim` window loop. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim

@[expose] public section

/-- The window in the first or second half of a word's table record. -/
inductive InnerKind where
  | first | second

def InnerKind.cursor : InnerKind → Reg64 | .first => .r13 | .second => .rbx
def InnerKind.stop : InnerKind → Reg64 | .first => .rbx | .second => .r12
def InnerKind.scaleLo : InnerKind → Reg64 | .first => .rdi | .second => .r15
def InnerKind.scaleHi : InnerKind → Reg64 | .first => .rsi | .second => .rbp
def InnerKind.oldLo : InnerKind → Reg64 | .first => .r12 | .second => .r14
def InnerKind.oldHi : InnerKind → Reg64 | .first => .r14 | .second => .r13

def InnerKind.loadBlock : InnerKind → List Directive | .first => b8 | .second => b14
def InnerKind.storeBlock : InnerKind → List Directive | .first => b9 | .second => b15
def InnerKind.loadOffset : InnerKind → Nat | .first => b8Offset | .second => b14Offset
def InnerKind.storeOffset : InnerKind → Nat | .first => b9Offset | .second => b15Offset
def InnerKind.exitOffset : InnerKind → Nat | .first => b10Offset | .second => b16Offset
def InnerKind.headLabel : InnerKind → Label | .first => label_6 | .second => label_11

/-- Region 1 is the current element; the cursor is its base. -/
def innerS (q : InnerKind) : SState :=
  init [904, 16] [(.rsp, .ptr 0 8)] [] [] [(.reg q.cursor, 1, 0)]

def nextBit : Sym := .bin .add .W64 (.reg .rcx) (.lit 1)
def monomial : Sym := .bin .shl .W64 (.lit 1) (.reg .rcx)
def nextCursor (q : InnerKind) : Sym := .bin .add .W64 (.lit 16) (.reg q.cursor)
def updateLo (q : InnerKind) : Sym := .bin .xor .W64 (.reg .rax) (.reg q.oldLo)
def updateHi (q : InnerKind) : Sym := .bin .xor .W64 (.reg .rdx) (.reg q.oldHi)
def again (q : InnerKind) : SBool := (SBool.cmp .eq .W64 (nextCursor q) (.reg q.stop)).not

def loaded (q : InnerKind) : SState := after q.loadBlock (innerS q)
def stored (q : InnerKind) : SState := after q.storeBlock (innerS q)

structure LoadOk (q : InnerKind) : Prop where
  frame : MidOk 896 0 slots (loaded q) = true
  writes : ∀ w ∈ (loaded q).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 24 ≤ w.off ∧ w.off + w.n ≤ 32)
  bit : ∀ i < 8, findWrite 0 (24 + i) (loaded q).mem = some (nextBit, i)
  oldLo : (loaded q).reg q.oldLo = some (.load 1 0 8)
  oldHi : (loaded q).reg q.oldHi = some (.load 1 8 8)
  arg0 : (loaded q).reg .rdi = some (.reg q.scaleLo)
  arg1 : (loaded q).reg .rsi = some (.reg .rsi)
  arg2 : (loaded q).reg .rdx = some monomial
  arg3 : (loaded q).reg .rcx = some (.lit 0)
  savedLo : (loaded q).reg .r15 = some (.reg q.scaleLo)
  savedHi : (loaded q).reg .rbp = some (.reg q.scaleHi)
  keep : atoms (loaded q) [q.cursor, q.stop] = true

structure StoreOk (q : InnerKind) : Prop where
  frame : MidOk 896 8 slots (stored q) = true
  writes : ∀ w ∈ (stored q).mem, w.r = 1 ∧ w.off + w.n ≤ 16
  lo : ∀ i < 8, findWrite 1 i (stored q).mem = some (updateLo q, i)
  hi : ∀ i < 8, findWrite 1 (8 + i) (stored q).mem = some (updateHi q, i)
  cursor : (stored q).reg q.cursor = some (nextCursor q)
  bit : (stored q).reg .rcx = some (.load 0 24 8)
  scaleLo : (stored q).reg q.scaleLo = some (.reg .r15)
  scaleHi : (stored q).reg q.scaleHi = some (.reg .rbp)
  keep : atoms (stored q) [q.stop, .r15, .rbp] = true
  argHi : (stored q).reg .rsi = some (.reg .rbp)

end

set_option Elab.async false

sym_block e8 := exec b8 (innerS .first)
sym_block e9 := exec b9 (innerS .first)
sym_block e14 := exec b14 (innerS .second)
sym_block e15 := exec b15 (innerS .second)

public section

theorem InnerKind.load_in_code (q : InnerKind) : q.loadBlock.IsInfixAt code q.loadOffset := by
  cases q
  · exact b8_in_code
  · exact b14_in_code

theorem InnerKind.store_in_code (q : InnerKind) : q.storeBlock.IsInfixAt code q.storeOffset := by
  cases q
  · exact b9_in_code
  · exact b15_in_code

theorem InnerKind.load_nonempty (q : InnerKind) : q.loadBlock ≠ [] := by cases q <;> decide
theorem InnerKind.store_nonempty (q : InnerKind) : q.storeBlock ≠ [] := by cases q <;> decide

theorem InnerKind.load_next (q : InnerKind) : q.loadOffset + q.loadBlock.length = q.storeOffset := by
  cases q
  · exact b8_next
  · exact b14_next

theorem InnerKind.store_next (q : InnerKind) : q.storeOffset + q.storeBlock.length = q.exitOffset := by
  cases q
  · exact b9_next
  · exact b15_next

theorem InnerKind.head_label (q : InnerKind) : q.loadBlock[0]? = some (.label q.headLabel) := by
  cases q <;> rfl

theorem InnerKind.saved_cursor (q : InnerKind) : calleeSaved q.cursor = true := by cases q <;> rfl
theorem InnerKind.saved_stop (q : InnerKind) : calleeSaved q.stop = true := by cases q <;> rfl
theorem InnerKind.saved_oldLo (q : InnerKind) : calleeSaved q.oldLo = true := by cases q <;> rfl
theorem InnerKind.saved_oldHi (q : InnerKind) : calleeSaved q.oldHi = true := by cases q <;> rfl

theorem inner_load_exit (q : InnerKind) : exec q.loadBlock (innerS q) =
    some (loaded q, .call NativeRustcVmX64.Vm.EWMul.entryLabel) := by
  cases q
  · exact e8.trans (by rw [loaded, InnerKind.loadBlock, after_eq e8])
  · exact e14.trans (by rw [loaded, InnerKind.loadBlock, after_eq e14])

theorem inner_store_exit (q : InnerKind) : exec q.storeBlock (innerS q) =
    some (stored q, .cond (again q) q.headLabel) := by
  cases q
  · exact e9.trans (by rw [stored, InnerKind.storeBlock, after_eq e9]; rfl)
  · exact e15.trans (by rw [stored, InnerKind.storeBlock, after_eq e15]; rfl)

theorem inner_load_ok (q : InnerKind) : LoadOk q := by
  cases q
  · constructor <;> rw [loaded, InnerKind.loadBlock, after_eq e8] <;> decide +kernel
  · constructor <;> rw [loaded, InnerKind.loadBlock, after_eq e14] <;> decide +kernel

theorem inner_store_ok (q : InnerKind) : StoreOk q := by
  cases q
  · constructor <;> rw [stored, InnerKind.storeBlock, after_eq e9] <;> decide +kernel
  · constructor <;> rw [stored, InnerKind.storeBlock, after_eq e15] <;> decide +kernel

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
