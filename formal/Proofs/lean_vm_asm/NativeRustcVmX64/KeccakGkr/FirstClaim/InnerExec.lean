module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.FirstClaim
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec

/-! The two register allocations of the cubic `first_claim` window loop. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim

@[expose] public section

inductive InnerKind where
  | first | second
  deriving DecidableEq

abbrev InnerKind.cursor (_ : InnerKind) : Reg64 := .r14
def InnerKind.headLabel : InnerKind → Label | .first => label_19 | .second => label_14
def InnerKind.monoReg : InnerKind → Reg64 | .first => .rbx | .second => .r12
def InnerKind.oldLo : InnerKind → Reg64 | .first => .r15 | .second => .r13
def InnerKind.prodLo : InnerKind → Reg64 | .first => .r12 | .second => .rbx
def InnerKind.oldHi : InnerKind → Sym | .first => .load 0 32 8 | .second => .reg .r15
def InnerKind.scaleTop : InnerKind → Sym | .first => .reg .r13 | .second => .load 0 24 8
def InnerKind.stopOff : InnerKind → Nat | .first => 24 | .second => 32

def InnerKind.loadBlock : InnerKind → List Directive | .first => b8 | .second => b16
def InnerKind.mulHiBlock : InnerKind → List Directive | .first => b9 | .second => b17
def InnerKind.mulTopBlock : InnerKind → List Directive | .first => b10 | .second => b18
def InnerKind.storeBlock : InnerKind → List Directive | .first => b11 | .second => b19
def InnerKind.loadOffset : InnerKind → Nat | .first => b8Offset | .second => b16Offset
def InnerKind.mulHiOffset : InnerKind → Nat | .first => b9Offset | .second => b17Offset
def InnerKind.mulTopOffset : InnerKind → Nat | .first => b10Offset | .second => b18Offset
def InnerKind.storeOffset : InnerKind → Nat | .first => b11Offset | .second => b19Offset
def InnerKind.exitOffset : InnerKind → Nat | .first => b12Offset | .second => b20Offset

/-- Region 1 is the current cubic element. -/
def innerS : SState := init [1336, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .r14, 1, 0)]
def localS : SState := init [1336] [(.rsp, .ptr 0 8)]

def nextBit : Sym := .bin .add .W64 (.reg .rcx) (.lit 1)
def monomial : Sym := .bin .shl .W64 (.lit 1) (.reg .rcx)
def nextCursor : Sym := .bin .add .W64 (.lit 24) (.reg .r14)
def updateLo (q : InnerKind) : Sym := .bin .xor .W64 (.reg q.prodLo) (.reg q.oldLo)
def updateHi (q : InnerKind) : Sym := .bin .xor .W64 (.reg .rbp) q.oldHi
def updateTop : Sym := .bin .xor .W64 (.reg .rax) (.load 0 40 8)
def again (q : InnerKind) : SBool := (SBool.cmp .eq .W64 (nextCursor) (.load 0 q.stopOff 8)).not

def loaded (q : InnerKind) : SState := after q.loadBlock innerS
def mulHiState (q : InnerKind) : SState := after q.mulHiBlock localS
def mulTopState (q : InnerKind) : SState := after q.mulTopBlock localS
def stored (q : InnerKind) : SState := after q.storeBlock innerS

abbrev wordWrite (S : SState) (r o : Nat) (v : Sym) : Prop :=
  ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)

structure LoadOk (q : InnerKind) : Prop where
  frame : MidOk 1328 0 slots (loaded q) = true
  writes : ∀ w ∈ (loaded q).mem, w.r = 0 ∧
    (w.off + w.n ≤ 8 ∨ (32 ≤ w.off ∧ w.off + w.n ≤ 56)) ∧
    (q.stopOff + 8 ≤ w.off ∨ w.off + w.n ≤ q.stopOff)
  bit : wordWrite (loaded q) 0 48 nextBit
  oldMid : q = .first → wordWrite (loaded q) 0 32 (.load 1 8 8)
  oldMidReg : q = .second → (loaded q).reg .r15 = some (.load 1 8 8)
  oldTop : wordWrite (loaded q) 0 40 (.load 1 16 8)
  oldLo : (loaded q).reg q.oldLo = some (.load 1 0 8)
  mono : (loaded q).reg q.monoReg = some monomial
  arg0 : (loaded q).reg .rdi = some monomial
  arg1 : (loaded q).reg .rsi = some (.reg .r8)
  keep : atoms (loaded q) ([.r14, .rbp] ++ (match q with | .first => [.r13] | .second => [])) = true

abbrev CallOk (S : SState) (arg0 arg1 : Sym) (dst : Reg64) (rs : List Reg64) : Prop :=
  MidOk 1328 0 slots S = true ∧ within S 0 8 = true ∧
  S.reg .rdi = some arg0 ∧ S.reg .rsi = some arg1 ∧ S.reg dst = some (.reg .rax) ∧
  atoms S rs = true

def InnerKind.kept (q : InnerKind) : List Reg64 :=
  [.r14, q.monoReg, q.oldLo] ++ (match q with | .first => [.r13] | .second => [.r15])

structure StoreOk (q : InnerKind) : Prop where
  frame : MidOk 1328 8 slots (stored q) = true
  writes : ∀ w ∈ (stored q).mem, w.r = 1 ∧ w.off + w.n ≤ 24
  lo : wordWrite (stored q) 1 0 (updateLo q)
  hi : wordWrite (stored q) 1 8 (updateHi q)
  top : wordWrite (stored q) 1 16 updateTop
  cursor : (stored q).reg .r14 = some nextCursor
  bit : (stored q).reg .rcx = some (.load 0 48 8)
  scaleLo : (stored q).reg .r8 = some (.load 0 88 8)
  scaleHi : (stored q).reg .rbp = some (.load 0 80 8)
  keep : q = .first → (stored q).reg .r13 = some (.reg .r13)

end

set_option Elab.async false

sym_block e8 := exec b8 innerS
sym_block e9 := exec b9 localS
sym_block e10 := exec b10 localS
sym_block e11 := exec b11 innerS
sym_block e16 := exec b16 innerS
sym_block e17 := exec b17 localS
sym_block e18 := exec b18 localS
sym_block e19 := exec b19 innerS

public section

theorem InnerKind.load_in_code (q : InnerKind) : q.loadBlock.IsInfixAt code q.loadOffset := by
  cases q
  · exact b8_in_code
  · exact b16_in_code

theorem InnerKind.mulHi_in_code (q : InnerKind) : q.mulHiBlock.IsInfixAt code q.mulHiOffset := by
  cases q
  · exact b9_in_code
  · exact b17_in_code

theorem InnerKind.mulTop_in_code (q : InnerKind) : q.mulTopBlock.IsInfixAt code q.mulTopOffset := by
  cases q
  · exact b10_in_code
  · exact b18_in_code

theorem InnerKind.store_in_code (q : InnerKind) : q.storeBlock.IsInfixAt code q.storeOffset := by
  cases q
  · exact b11_in_code
  · exact b19_in_code

theorem InnerKind.load_nonempty (q : InnerKind) : q.loadBlock ≠ [] := by cases q <;> native_decide
theorem InnerKind.mulHi_nonempty (q : InnerKind) : q.mulHiBlock ≠ [] := by cases q <;> native_decide
theorem InnerKind.mulTop_nonempty (q : InnerKind) : q.mulTopBlock ≠ [] := by cases q <;> native_decide
theorem InnerKind.store_nonempty (q : InnerKind) : q.storeBlock ≠ [] := by cases q <;> native_decide

theorem InnerKind.load_next (q : InnerKind) : q.loadOffset + q.loadBlock.length = q.mulHiOffset := by
  cases q
  · exact b8_next
  · exact b16_next

theorem InnerKind.mulHi_next (q : InnerKind) : q.mulHiOffset + q.mulHiBlock.length = q.mulTopOffset := by
  cases q
  · exact b9_next
  · exact b17_next

theorem InnerKind.mulTop_next (q : InnerKind) : q.mulTopOffset + q.mulTopBlock.length = q.storeOffset := by
  cases q
  · exact b10_next
  · exact b18_next

theorem InnerKind.store_next (q : InnerKind) : q.storeOffset + q.storeBlock.length = q.exitOffset := by
  cases q
  · exact b11_next
  · exact b19_next

theorem InnerKind.head_label (q : InnerKind) : q.loadBlock[0]? = some (.label q.headLabel) := by cases q <;> rfl

theorem inner_load_exit (q : InnerKind) : exec q.loadBlock innerS =
    some (loaded q, .call NativeRustcVmX64.Vm.Kmul.entryLabel) := by
  cases q
  · exact e8.trans (by rw [loaded, InnerKind.loadBlock, after_eq e8])
  · exact e16.trans (by rw [loaded, InnerKind.loadBlock, after_eq e16])

theorem inner_hi_exit (q : InnerKind) : exec q.mulHiBlock localS =
    some (mulHiState q, .call NativeRustcVmX64.Vm.Kmul.entryLabel) := by
  cases q
  · exact e9.trans (by rw [mulHiState, InnerKind.mulHiBlock, after_eq e9])
  · exact e17.trans (by rw [mulHiState, InnerKind.mulHiBlock, after_eq e17])

theorem inner_top_exit (q : InnerKind) : exec q.mulTopBlock localS =
    some (mulTopState q, .call NativeRustcVmX64.Vm.Kmul.entryLabel) := by
  cases q
  · exact e10.trans (by rw [mulTopState, InnerKind.mulTopBlock, after_eq e10])
  · exact e18.trans (by rw [mulTopState, InnerKind.mulTopBlock, after_eq e18])

theorem inner_store_exit (q : InnerKind) : exec q.storeBlock innerS =
    some (stored q, .cond (again q) q.headLabel) := by
  cases q
  · exact e11.trans (by rw [stored, InnerKind.storeBlock, after_eq e11]; rfl)
  · exact e19.trans (by rw [stored, InnerKind.storeBlock, after_eq e19]; rfl)

theorem inner_load_ok (q : InnerKind) : LoadOk q := by
  cases q
  · constructor <;> simp only [loaded, InnerKind.loadBlock, after_eq e8] <;> native_decide
  · constructor <;> simp only [loaded, InnerKind.loadBlock, after_eq e16] <;> native_decide

theorem inner_hi_ok (q : InnerKind) :
    CallOk (mulHiState q) (.reg q.monoReg) (.reg .rbp) q.prodLo q.kept := by
  cases q
  · rw [mulHiState, InnerKind.mulHiBlock, after_eq e9]; native_decide
  · rw [mulHiState, InnerKind.mulHiBlock, after_eq e17]; native_decide

theorem inner_top_ok (q : InnerKind) :
    CallOk (mulTopState q) (.reg q.monoReg) q.scaleTop .rbp (q.prodLo :: q.kept) := by
  cases q
  · rw [mulTopState, InnerKind.mulTopBlock, after_eq e10]; native_decide
  · rw [mulTopState, InnerKind.mulTopBlock, after_eq e18]; native_decide

theorem inner_store_ok (q : InnerKind) : StoreOk q := by
  cases q
  · constructor <;> simp only [stored, InnerKind.storeBlock, after_eq e11] <;> native_decide
  · constructor <;> simp only [stored, InnerKind.storeBlock, after_eq e19] <;> native_decide

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
