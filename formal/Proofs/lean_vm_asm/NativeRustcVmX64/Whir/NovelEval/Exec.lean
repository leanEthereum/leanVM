module

public import NativeRustcVmX64.Whir.MathFrame
public import NativeRustcVmX64.Program.Steps
public import Bridge.NativeRustcVmX64.Code.Vm.NovelEval
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.NovelEval
public meta import NativeRustcVmX64.Whir.MathFrame

/-!
# The pinned x86-64 `novel_eval` blocks

The 432-byte frame includes the callees' return-address slot. At offset `120` lies the output
pointer, at `128` the 32-word basis, and at `384` the six saved registers. During doubling the
frame's lower words are scalar spills; during accumulation they hold the coefficient's high
limbs, two scalar products and the number of terms.
-/

namespace NativeRustcVmX64.Whir.NovelEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.NovelEval
open NativeRustcVmX64.Field (frameS midS)
open NativeRustcVmX64.Whir (gotMidS)
open NativeRustcVmX64.Arrays (keepsRegs freeRegs)
open NativeRustcVmX64.Ring NativeRustcVmX64.Program
open NativeRustcVmX64.Transcript (after)

@[expose] public section

abbrev F : Nat := 432
abbrev N : Nat := novelEvalStack
abbrev scalarLabel := NativeRustcVmX64.Vm.Kmul.entryLabel

def slots : List (Nat × Reg64) :=
  [(424, .rbp), (416, .r15), (408, .r14), (400, .r13), (392, .r12), (384, .rbx)]

def savedW : List Write := slots.zipIdx |>.map fun (p, i) ↦ ⟨0, p.1, 8, .var i⟩

/-- The prologue and the GOT call that initializes the basis. -/
def b0a : List Directive := b0.take 8
def b0b : List Directive := b0.drop 8
abbrev entryS : SState := frameS F

/-- All windows of the basis computation are read-only. -/
def ro (_ : Nat) : Bool := false

def baseW (i : Nat) : Write := ⟨0, 128 + 8 * i, 8, .var (32 + i)⟩
def outW : Write := ⟨0, 120, 8, .var 10⟩
def argsR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 6), (.r13, .var 7), (.r14, .var 8), (.r12, .var 9),
    (.r15, .var 10), (.rbx, .lit 0)]

def tInit : SState := tpl [F + 8] argsR savedW

def whatAddr (j : Nat) : Sym :=
  if j = 0 then .var 9 else .bin .add .W64 (.var 9) (.lit (8 * j))

def useWhat (j : Nat) (T : SState) : SState :=
  { T with regions := [F + 8, 8], aliases := [(whatAddr j, 1, 0)] }

def noWindow (T : SState) : SState := { T with regions := [F + 8], aliases := [] }

/-- `32+i` denotes basis word `i`; `64+j` denotes the current `What`. -/
def norm (j : Nat) (v : Sym) : Sym :=
  if v == .lit 1 then .var 32 else if v == .load 1 0 8 then .var (64 + j) else v

def getReg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.reg r)

/-- Drop the volatile registers and the call-return slot, and name the next result. Otherwise
keep the scalar registers and the complete 8-byte spills of the previous block. -/
def nextTpl (j : Nat) (T S : SState) (result : Option Nat) : SState :=
  let rs := allRegs.filterMap fun r ↦
    if r = .rsp then some (r, .ptr 0 8) else
    match result with
    | some i => if r = .rax then some (r, .var i) else
      if calleeSaved r then some (r, norm j (getReg S r)) else none
    | none => some (r, norm j (getReg S r))
  let offsets := (S.mem.filterMap fun w ↦ if w.r == 0 && w.off >= 8 then some w.off else none).eraseDups
  let ws := offsets.filterMap fun o ↦
    match findWrite 0 o S.mem with
    | some (v, 0) => match norm j v with
      | .var i => some ⟨0, o, 8, .var i⟩
      | _ => none
    | _ => none
  tpl T.regions rs ws [] T.aliases

def rL (call : Bool) (S T : SState) := (rlinks call S T).getD []
def wL (S T : SState) := (wlinks S T.mem).getD []
def linksOk (j : Nat) (S T : SState) (call : Bool) : Bool :=
  (rL call S T ++ wL S T).all fun p ↦ norm j p.2 == .var p.1

/-- One step of the straight-line doubling code, with the exact code offset. -/
structure Site where
  block : List Directive
  off : Nat

def afterCall (j i : Nat) (T : SState) (s : Site) : SState :=
  useWhat j (nextTpl j T (after s.block T) (some (32 + 2^j + i)))

def callOk (j i o : Nat) (T : SState) (s : Site) : Bool :=
  let S := after s.block T
  let U := afterCall j i T s
  decide ((code.drop o).take s.block.length = s.block) && (s.off == o) && decide (s.block ≠ []) &&
    COk F scalarLabel s.block T U [F + 8, 8] ro (rL true S U) (wL S U) &&
    linksOk j S U true &&
    (S.reg .rdi |>.map (norm j)) == some (.var (32 + i)) &&
    (S.reg .rsi |>.map (norm j)) == some (.var (64 + j)) &&
    U.reg .rax == some (.var (32 + 2^j + i)) && U.reg .rdx == some (.reg .rdx)

def chainTpl (j : Nat) : Nat → SState → List Site → SState
  | _, T, [] => T
  | i, T, s :: ss => chainTpl j (i + 1) (afterCall j i T s) ss

def chainOk (j : Nat) : Nat → Nat → SState → List Site → Bool
  | _, _, _, [] => true
  | i, o, T, s :: ss =>
    callOk j i o T s && chainOk j (i + 1) (o + s.block.length) (afterCall j i T s) ss

def stepsLen (ss : List Site) := (ss.map (·.block.length)).sum

end

set_option Elab.async false

sym_block run_b0a := exec b0a entryS
sym_block run_b0b := exec b0b (gotMidS F "memset")

public theorem b0a_entry : (∀ p ∈ slots, p.1 + 8 ≤ F ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0a entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b0a entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b0a entryS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (after b0a entryS).reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8], (after b0a entryS).reg r = some (.reg r)) := by
  native_decide

public theorem b0b_call : keepsRegs (gotMidS F "memset") (after b0b (gotMidS F "memset")) (freeRegs slots) = true ∧
    (after b0b (gotMidS F "memset")).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b0b (gotMidS F "memset")).mem, w.r = 0 ∧ w.off + w.n ≤ 8) := by
  native_decide

public theorem slots_ok : ∀ p ∈ slots, 384 ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide
public theorem freeRegs_nil : freeRegs slots = [] := by native_decide

end NativeRustcVmX64.Whir.NovelEval
