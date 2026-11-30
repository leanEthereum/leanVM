module

public import X86.Spec.CallStep
public import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, the dispatch's walks

Region 0 is the frame: 216 bytes from 208 below the return address (a callee's return address at 0, the locals at 8
to 160, the pushes at 160 to 208). The entry dispatches through `.LJTI202_0` on the `RHint`'s `u32` tag (region 1),
the table's entry a known word, the label it holds (region 2): one walk per tag (`fE t`), from the entry to the arm's
label, a cut.
-/

namespace X86.Pilot.ApplyHint

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48

@[expose] public section

def jtL : Label := ".LJTI.Execute_apply_hint_73260f48.0"

/-- `.LJTI202_0`'s entry `t`: the arm of `RHint`'s variant `t`, in declaration order. -/
def armLab : Nat → Label
  | 0 => ".LExecute_apply_hint_73260f48_8" | 1 => ".LExecute_apply_hint_73260f48_12" | 2 => ".LExecute_apply_hint_73260f48_1"
  | 3 => ".LExecute_apply_hint_73260f48_20" | 4 => ".LExecute_apply_hint_73260f48_2" | 5 => ".LExecute_apply_hint_73260f48_25"
  | 6 => ".LExecute_apply_hint_73260f48_32" | 7 => ".LExecute_apply_hint_73260f48_35" | 8 => ".LExecute_apply_hint_73260f48_38"
  | 9 => ".LExecute_apply_hint_73260f48_47" | 10 => ".LExecute_apply_hint_73260f48_52" | 11 => ".LExecute_apply_hint_73260f48_54"
  | 12 => ".LExecute_apply_hint_73260f48_63" | 13 => ".LExecute_apply_hint_73260f48_73" | 14 => ".LExecute_apply_hint_73260f48_80"
  | _ => ".LExecute_apply_hint_73260f48_5"

/-- Arm `t`'s directive. -/
def armAt : Nat → Nat
  | 0 => 14 | 1 => 379 | 2 => 303 | 3 => 321 | 4 => 148 | 5 => 441 | 6 => 506 | 7 => 352 | 8 => 585 | 9 => 268
  | 10 => 527 | 11 => 47 | 12 => 180 | 13 => 466 | 14 => 23 | _ => 312

/-- The entry at tag `t`. -/
def SE (t : Nat) : SState :=
  ((init [216, 4, 128] [(.rsp, .ptr 0 208), (.rdi, .ptr 1 0)] [(jtL, 2)]).withKnownBytes 1 0 4 (.lit t)).withKnownBytes
    2 (8 * t) 8 (.label (armLab t))

/-- The entry's walk at tag `t`, to arm `t`. -/
def fE (t : Nat) : Option (List Leaf) := run code ((13, armAt t) :: jumps) [armAt t] 0 (SE t)

def t32 (q : Reg64) : Sym := .un .trunc .W32 (.reg q)

/-- The pushes. -/
def pushes : List (Reg64 × Nat) := [(.rbx, 160), (.r12, 168), (.r13, 176), (.r14, 184), (.r15, 192), (.rbp, 200)]

/-- The registers the entry keeps. -/
def keptE : List Reg64 := [.rbx, .r15, .rcx, .rdx, .rsi, .r8, .r9]

/-- The leaf at arm `t`: the arguments moved (`h` R13, `fp` R14, `m` RBP, `advice` R12), the pushes and the return
address in the frame, nothing else written. -/
def fELeaf (t : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at (armAt t) && lf.S.regions == [216, 4, 128] && lf.S.reg .rsp == some (.ptr 0 8) &&
    lf.S.reg .r13 == some (.ptr 1 0) && lf.S.reg .rdi == some (.ptr 1 0) && lf.S.reg .r14 == some (t32 .rsi) &&
    lf.S.reg .rbp == some (.reg .rdx) && lf.S.reg .r12 == some (.reg .r8) &&
    keptE.all (fun q => lf.S.reg q == some (.reg q)) &&
    pushes.all (fun q => loadSym lf.S.mem 0 q.2 8 == .reg q.1) && loadSym lf.S.mem 0 208 8 == .load 0 208 8 &&
    writesWithin lf.S [(0, 160, 208)]

/-- The entry's walk at tag `t` has one leaf, `fELeaf`'s. -/
def fEOk (t : Nat) : Bool :=
  match fE t with
  | some [lf] => fELeaf t lf
  | _ => false

theorem fE_ok : ∀ t < 16, fEOk t = true := by decide +kernel

theorem fE_some {t : Nat} (ht : t < 16) : ∃ lf, fE t = some [lf] ∧ fELeaf t lf = true := by
  have h := fE_ok t ht
  unfold fEOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.ApplyHint
