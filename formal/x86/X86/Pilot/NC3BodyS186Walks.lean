module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_3
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walks of a run's head

Run `x`'s head (186) to its first pack's (218), one walk per run (`wX x`, RDX known): `js[x] / 8` checked against
frame word 216 (a leaf at the `ud2`, `cB`), the bits' chunk (`rcxS`) and the three rows' pointers. No memory written.
-/

namespace X86.Pilot.NC3BodyS186Walks

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

def SXr (x : Nat) : SState := fr [] [(.rdx, .lit x)]
def wX (x : Nat) : Option (List Leaf) := run code jumps [218] 186 (SXr x)

/-- `js[x] / 8`. -/
def jsS (x : Nat) : Sym := .bin .shr .W64 (.load 0 (256 + 8 * x) 8) (.lit 3)
/-- The bounds check's branch to the `ud2`. -/
def cB (x : Nat) : SBool := .not (.cmp .ult .W64 (jsS x) (.load 0 216 8))
/-- `bits[js[x] / 8]`. -/
def rcxS (x : Nat) : Sym :=
  .bin .add .W64 (.load 0 56 8) (.bin .shl .W64 (.bin .add .W64 (jsS x) (.bin .mul .W64 (jsS x) (.lit 2))) (.lit 9))

def rowP (x : Nat) : Sym := .ptr 0 ((736 + 2048 * x : Nat) : Int)

/-- At pack 0's head. -/
def okC (x : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 218 && lf.conds == [(cB x, false)] && frOk lf.S && lf.S.reg .rax == some (.lit (x + 1)) &&
    lf.S.reg .rcx == some (rcxS x) && lf.S.reg .rsi == some (rowP x) && lf.S.reg .rdi == some (rowP ((x + 1) % 5)) &&
    lf.S.reg .rdx == some (rowP ((x + 2) % 5)) && lf.S.reg .r8 == some (.lit 0) && lf.S.reg .r9 == some (.lit 0) &&
    kp lf.S [.rbx, .r12, .r13, .r14, .r15] && [RegMm.mm8, .mm9, .mm10, .mm11, .mm12].all (fun r =>
      lf.S.vreg r == some (.reg r)) && writesWithin lf.S [] && lf.S.regions == [35584, 56]

def xLeaf (x : Nat) (lf : Leaf) : Bool := (lf.stop == .stuck 414 && lf.conds == [(cB x, true)]) || okC x lf

def xOk (x : Nat) : Bool :=
  match wX x with
  | some lv => lv.all (xLeaf x)
  | none => false

theorem xOk_all : ∀ x < 5, xOk x = true := by decide +kernel

theorem wX_some {x : Nat} (hx : x < 5) : ∃ lv, wX x = some lv ∧ ∀ lf ∈ lv, xLeaf x lf = true := by
  have h := xOk_all x hx
  unfold xOk at h
  split at h
  next lv hlv => exact ⟨lv, hlv, fun lf hl => List.all_eq_true.mp h lf hl⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC3BodyS186Walks
