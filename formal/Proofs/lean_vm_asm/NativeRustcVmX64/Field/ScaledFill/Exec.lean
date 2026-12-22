module

public import NativeRustcVmX64.Field.ScaledFill.LinS
public import NativeRustcVmX64.Field.Parts
public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.ScaledFill
public meta import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Arrays.Common
public meta import Bridge.NativeRustcVmX64.Code.Vm.ScaledFill

/-! Symbolic blocks of `Scaled::fill`. The frame's six pushes start at offset 232;
its three table descriptors start at 184. The table block writes one cubic window. -/

namespace NativeRustcVmX64.Field.ScaledFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ScaledFill NativeRustcVmX64.Field
  NativeRustcVmX64.Field.Lin NativeRustcVmX64.Field.LinS NativeRustcVmX64.Arrays

@[expose] public section

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(272, .rbp), (264, .r15), (256, .r14), (248, .r13), (240, .r12), (232, .rbx)]

/-- At a table: the frame, the table (region 1) at R8, RBP 16 above. -/
def tabS : SState := init [288, 1536] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0), (.rbp, .ptr 1 16)]

/-- `n` turns of `b6`, which fills the upper half of the window. -/
def tableChain : Nat → SState → Option SState
  | 0, S => some S
  | n + 1, S =>
    match exec b6 S with
    | some (S', x) => if x = .cond (.lit (n != 0)) label_4 then tableChain n S' else none
    | none => none

/-- A table: `b5`, 32 turns of `b6`, `b7`. -/
def tableRun : Option (SState × Exit) :=
  match exec b5 tabS with
  | some (S1, .fall) => (tableChain 32 S1).bind (exec b7)
  | _ => none

/-- The forms of a window's entries and next power, from one limb of its power. -/
def windowF (f : Form) : List Form × Form :=
  (List.range 6).foldl (fun acc _ ↦ (acc.1 ++ acc.1.map (xorF · acc.2), timesXF acc.2)) ([litF 0], f)

/-- The forms of limbs 0, 1, and 2, starting from R9, R13, and R10. -/
def F0 : List Form × Form := windowF (atomF (Reg64.r9.idx + 1))
def F8 : List Form × Form := windowF (atomF (Reg64.r13.idx + 1))
def F16 : List Form × Form := windowF (atomF (Reg64.r10.idx + 1))

/-- The 8 bytes at `o` in the table are one value of the form `f`. -/
def wordOk (S : SState) (o : Nat) (f : Form) : Bool :=
  match findWrite 1 o S.mem with
  | some (v, 0) => checkF 40 v f && (List.range 8).all fun i ↦ findWrite 1 (o + i) S.mem == some (v, i)
  | _ => false

/-- The argument region is read only in the prologue. -/
def entryS : SState := init [288, 24] [(.rsp, .ptr 0 280), (.rsi, .ptr 1 0)]

/-- Start of a limb's descriptor lookup, with its index known. -/
def headS (t : Nat) : SState := init [288] [(.rsp, .ptr 0 8), (.rcx, .lit t)]

def head3 (t : Nat) : SState × Exit := (exec b3 (headS t)).getD (headS t, .fall)
def head4 (t : Nat) : SState × Exit := (exec b4 (head3 t).1).getD (headS t, .fall)

/-- `11` times one table's width, as computed by the descriptor lookup. -/
def limitS (t : Nat) : Sym :=
  .bin .add .W64 (.load 0 (184 + 16 * t) 8)
    (.bin .shl .W64 (.bin .add .W64 (.load 0 (192 + 16 * t) 8)
      (.bin .mul .W64 (.load 0 (192 + 16 * t) 8) (.lit 2))) (.lit 9))

end

set_option Elab.async false

sym_part tr := tableRun
sym_part e0 := exec b0 entryS
sym_part sw := exec b2 (midS 280)
sym_part epi := exec b9 (midS 280)

public theorem tr_facts : tr.exit = .cond (.not (.cmp .eq .W64 (.ptr 1 1536) (.load 0 64 8))) label_3 ∧
    tr.out.reg .rsp = some (.ptr 0 8) ∧ tr.out.reg .r8 = some (.ptr 1 1536) ∧
    tr.out.reg .rbp = some (.ptr 1 1552) ∧
    (tr.out.reg .r9).map (checkF 40 · F0.2) = some true ∧
    (tr.out.reg .r13).map (checkF 40 · F8.2) = some true ∧
    (tr.out.reg .r10).map (checkF 40 · F16.2) = some true ∧
    (∀ w ∈ tr.out.mem, (w.r = 1 ∧ w.off + w.n ≤ 1536) ∨
      (w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 168 ∧ (w.off + w.n ≤ 56 ∨ 72 ≤ w.off))) ∧
    ∀ n < 64, wordOk tr.out (24 * n) (F0.1.getD n []) = true ∧
      wordOk tr.out (24 * n + 8) (F8.1.getD n []) = true ∧
      wordOk tr.out (24 * n + 16) (F16.1.getD n []) = true := by native_decide

public theorem length_F : F0.1.length = 64 ∧ F8.1.length = 64 ∧ F16.1.length = 64 := by native_decide

public theorem slots_ok : ∀ p ∈ ScaledFill.slots, 232 ≤ p.1 ∧ p.1 + 8 ≤ 280 := by native_decide
public theorem freeRegs_slots : Arrays.freeRegs ScaledFill.slots = [] := by native_decide

@[expose] public section

def descS : Nat → Sym
  | 0 => .reg .rdi
  | 1 => .bin .add .W64 (.reg .rdi) (.lit 16896)
  | _ => .bin .add .W64 (.lit 33792) (.reg .rdi)

def nextLimb : Sym := .bin .add .W64 (.load 0 56 8) (.lit 1)

end

public theorem entry_cert :
    e0.exit = .jump label_1 ∧ e0.out.reg .rsp = some (.ptr 0 8) ∧
      e0.out.reg .rcx = some (.lit 0) ∧ e0.out.reg .rdx = some (.load 1 8 8) ∧
    (∀ p ∈ slots, ∀ i < 8, findWrite 0 (p.1 + i) e0.out.mem = some (.reg p.2, i)) ∧
    (∀ w ∈ e0.out.mem, w.r = 0 ∧ w.off + w.n ≤ 280) ∧
    (∀ i < 8, findWrite 0 (8 + i) e0.out.mem = some (.load 1 16 8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) e0.out.mem = some (.load 1 0 8, i)) ∧
    ∀ t < 3, (∀ i < 8, findWrite 0 (184 + 16 * t + i) e0.out.mem = some (descS t, i)) ∧
      (∀ i < 8, findWrite 0 (192 + 16 * t + i) e0.out.mem = some (.lit 11, i)) := by native_decide

public theorem head_cert (t : Nat) (ht : t < 3) :
    exec b3 (headS t) = some (head3 t) ∧ exec b4 (head3 t).1 = some (head4 t) ∧
    (head3 t).2 = .cond (.cmp .eq .W64
      (.bin .and .W64 (.load 0 (192 + 16 * t) 8) (.load 0 (192 + 16 * t) 8)) (.lit 0)) label_6 ∧
    (head4 t).2 = .fall ∧ (head4 t).1.reg .rsp = some (.ptr 0 8) ∧
    (head4 t).1.reg .r8 = some (.load 0 (184 + 16 * t) 8) ∧
    (head4 t).1.reg .rbp = some (.bin .add .W64 (.load 0 (184 + 16 * t) 8) (.lit 16)) ∧
    (head4 t).1.reg .r9 = some (.load 0 16 8) ∧ (head4 t).1.reg .r13 = some (.reg .rdx) ∧
    (head4 t).1.reg .r10 = some (.load 0 8 8) ∧
    (∀ w ∈ (head4 t).1.mem, w.r = 0 ∧ 24 ≤ w.off ∧ w.off + w.n ≤ 72) ∧
    (∀ i < 8, findWrite 0 (24 + i) (head4 t).1.mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (56 + i) (head4 t).1.mem = some (.lit t, i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) (head4 t).1.mem = some (limitS t, i)) := by
  interval_cases t <;> native_decide

public theorem switch_cert :
    sw.exit = .cond (.cmp .eq .W64 nextLimb (.lit 3)) label_7 ∧
      sw.out.reg .rcx = some nextLimb ∧
      sw.out.reg .rdx = some (.bin .xor .W64 (.load 0 16 8) (.load 0 8 8)) ∧
      sw.out.reg .rsp = some (.ptr 0 8) ∧
    (∀ w ∈ sw.out.mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (8 + i) sw.out.mem = some (.load 0 24 8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) sw.out.mem = some (.load 0 8 8, i)) := by native_decide

public theorem epi_cert : Arrays.restores slots 280 epi.out = true ∧ epi.out.mem = [] ∧
    epi.exit = .ret (.load 0 280 8) := by native_decide

end NativeRustcVmX64.Field.ScaledFill
