module

public import X86.Pilot.ConstraintsProveCuts
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `Constraints_prove`: a round's head, one walk per variable

Walk `wR mm` from directive 102 to 159 (the round's shapes, the sums' zeros, the claim and `u` written) with R15 the
literal `mm + 1`, so every shape folds to a literal; `wR_ok` decides each leaf's facts for `mm < 40` against
`vecsOf`, `chunkOf`, `tasksOf`, `blocksOf`, `perOf`, `vpcOf` (region 0 offsets are frame offsets plus 32).
-/

namespace X86.Pilot.ConstraintsProveWalksR

open X86.Sym X86.Code.F.Constraints_prove X86.Pilot.ConstraintsProveCuts

@[expose] public section

/-- The start, R15 the rounds left. -/
def SR (mm : Nat) : SState := (init [832] [(.rsp, .ptr 0 32), (.r15, .lit (mm + 1))]).withAlign 0 5

/-- The walk at variable `mm`. -/
def wR (mm : Nat) : Option (List Leaf) := run code jumps [159] 102 (SR mm)

/-- `zeta[mm]`'s address as the walk leaves it (the zero offset folded away). -/
def zS (mm : Nat) : Sym := if mm = 0 then .load 0 312 8 else .bin .add .W64 (.lit (16 * mm)) (.load 0 312 8)

/-- Its leaf's facts. -/
def rLeaf (mm : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 159 && lf.conds == [] &&
  ([.rbx, .rbp, .r9, .r10, .r11, .r12, .r13] : List Reg64).all (fun q => lf.S.reg q == some (.reg q)) &&
  lf.S.reg .rsp == some (.ptr 0 32) && lf.S.reg .r15 == some (.lit mm) &&
  lf.S.reg .r8 == some (.lit (vecsOf mm)) && loadSym lf.S.mem 0 128 8 == .reg .rax &&
  loadSym lf.S.mem 0 160 8 == .reg .r11 && loadSym lf.S.mem 0 48 8 == .lit 0 &&
  loadSym lf.S.mem 0 768 8 == .lit 0 && loadSym lf.S.mem 0 328 8 == .lit 0 && loadSym lf.S.mem 0 336 8 == .lit 0 &&
  loadSym lf.S.mem 0 56 8 == zS mm &&
  loadSym lf.S.mem 0 96 8 == .lit (tasksOf mm) && loadSym lf.S.mem 0 120 8 == .lit (48 * blocksOf mm) &&
  loadSym lf.S.mem 0 152 8 == .lit (perOf mm) && loadSym lf.S.mem 0 224 8 == .lit mm &&
  loadSym lf.S.mem 0 304 8 == .lit (2 * 2 ^ mm) && loadSym lf.S.mem 0 664 8 == .lit (vpcOf mm) &&
  loadSym lf.S.mem 0 696 8 == .lit (blocksOf mm) && loadSym lf.S.mem 0 704 8 == .lit (chunkOf mm) &&
  loadSym lf.S.mem 0 712 8 == .lit (16 * mm) &&
  writesWithin lf.S [(0, 48, 64), (0, 96, 104), (0, 120, 136), (0, 152, 168), (0, 224, 232), (0, 304, 312),
    (0, 328, 344), (0, 664, 672), (0, 696, 720), (0, 768, 776)] && lf.S.regions == [832]

def rOk (mm : Nat) : Bool :=
  match wR mm with
  | some [lf] => rLeaf mm lf
  | _ => false

theorem wR_ok : ∀ mm < 40, rOk mm = true := by decide +kernel

theorem wR_some {mm : Nat} (h : mm < 40) : ∃ lf, wR mm = some [lf] ∧ rLeaf mm lf = true := by
  have h := wR_ok mm h
  unfold rOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.ConstraintsProveWalksR
