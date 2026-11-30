module

public import X86.Pilot.NC4BodyWalks2
public import X86.Pilot.NC4BodyModel2
public meta import X86.Pilot.NC4BodyWalks2
public meta import X86.Pilot.NC4BodyModel2

/-!
# The walks of `skip::sums`' fold body (`New_call_4`), stage 3: the weights' runs

From 190 for step `z` of row `r`, the positions known (one walk per step, `wW r z`): each position's two runs of eight
words, `words[js[x]..]` and `words[BITS + js[x]..]` (the weights' words, region 2), staged at frame 928, then
`memcpy` of the 640 bytes to frame 288. The loop's flag is a byte register: a leaf where it reads zero after `movb $1`
is refuted (`flagZ_false`). The bounds checks fold, the positions being known.
-/

namespace X86.Pilot.NC4BodyWalks3

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel2

@[expose] public section

def SW (r z : Nat) : SState := (fr [25600] [(.r13, .ptr 2 0)]).withKnownList
  ((List.range 5).map fun c => ⟨0, 160 + 8 * c, 8, .lit (jsN r z c)⟩)
def wW (r z : Nat) : Option (List Leaf) := run code jumps [] 190 (SW r z)

/-- At `memcpy(frame 288, frame 928, 640)`: the runs staged, RBX the step's count less one. -/
def wLeaf (r z : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call "memcpy" 251 && lf.S.regions == [92032, 56, 25600] && callOk lf.S &&
    lf.S.reg .rdi == some (.ptr 0 288) && lf.S.reg .rsi == some (.ptr 0 928) && lf.S.reg .rdx == some (.lit 640) &&
    lf.S.reg .rbx == some (.bin .sub .W64 (.load 0 128 8) (.lit 1)) && kp lf.S [.r12] &&
    lf.S.reg .r13 == some (.ptr 2 0) &&
    ((List.range 5).all fun x => (List.range 2).all fun h => (List.range 8).all fun i =>
      loadSym lf.S.mem 0 (928 + 128 * x + 64 * h + 8 * i) 8 == .load 2 (8 * (jsN r z x + 1600 * h + i)) 8) &&
    writesWithin lf.S [(0, 24, 32), (0, 144, 160), (0, 224, 264), (0, 288, 416), (0, 928, 1568)]

/-- A flag read zero just after `movb $1`. -/
def isFlagZ : SBool → Bool
  | .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 _ (.lit 1)) (.lit 1)) (.lit 0) => true
  | _ => false

def wOk (r z : Nat) : Bool :=
  match wW r z with
  | some lv => lv.all fun lf =>
    lf.stop == .call "memcpy" 251 && (wLeaf r z lf || lf.conds.any fun p => p.2 && isFlagZ p.1)
  | none => false

theorem flagZ_false [Labels] (E : Env) (x : Sym) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.lit 1)) (.lit 1)) (.lit 0)).eval E = false := by
  show (low .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (x.eval E) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1))
    == low .W8 (BitVec.ofNat 64 0)) = false
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

theorem isFlagZ_false [Labels] (E : Env) {c : SBool} (h : isFlagZ c = true) : c.eval E = false := by
  unfold isFlagZ at h
  split at h
  next x => exact flagZ_false E x
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks3
