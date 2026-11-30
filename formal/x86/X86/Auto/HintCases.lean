module

public import X86.Auto.HintDefs
public import X86.Auto.HintSym
public import X86.Auto.Jump

/-!
# `Reader::hint`: the cases that read nothing more

A case is the record's tag `t` (`16`: past the table). Its entry `cE t` knows the tag and the table; `jumpAll` walks
every case of `pureTags` at once and `leafOk` checks each leaf: a `ret` writing `Some` (the tag, and each field of
`RHint.lay` as the record's word `fldOk`, the model's checks `okA` among the leaf's conditions), or `None` (the tag
word `-1`, one of `okA` negated), or refuted by the case's conditions. Tags 4, 6, 7 and 15 read the reader.
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Code.F.Hint_ff2c07b7
open X86.Auto.JumpHintDemo (tgts jtL jtOf)
open X86.Pilot.RHint (lay)

@[expose] public section

abbrev labs : List (Label × Nat) := [(jtL, 128)]

def tagW (t : Nat) : List Write := if t < 16 then [⟨3, 4, 4, .lit t⟩] else []

/-- Case `t`'s entry: the frame, the result (1), the reader (2), the record (3), the table (4). -/
def cE (t : Nat) : Cut2H :=
  caseEntry code (jtOf t) [] 112 [(5, 40), (4, 16), (3, 44)] labs (tableWords 4 tgts ++ tagW t)

def pureTags : List Nat := [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 16]

/-- Past the table: the bound check's `ja`. -/
def tagGt : SBool := gtLit .W64 (ld 4) 15

def asmA (t : Nat) : List (SBool × Bool) := if t < 16 then [] else [(tagGt, true)]

/-- A `BitsDest`'s flag is below 2. -/
def dOk (o : Nat) : SBool := .cmp .eq .W32 (dE (ld o)) (.lit 2)

/-- `jae`: the flag at 36 is not below 2. -/
def aeOk : SBool := (SBool.cmp .ult .W32 (ld 36) (.lit 2)).not

/-- The model's checks (`hintOk`) in case `t`, as the binary's compares. -/
def okA (t : Nat) : List (SBool × Bool) :=
  if t = 8 then [(dOk 8, false)]
  else if t = 9 ∨ t = 10 ∨ t = 12 then [(dOk 12, false)]
  else if t = 11 then [(dOk 12, false), (aeOk, false)]
  else if t = 16 then [(tagGt, false)]
  else []

inductive Kd | cpy | dst | flg
  deriving DecidableEq

/-- How word `j` (after the pc) of the record is stored. -/
def kind (t j : Nat) : Kd :=
  if (t = 8 ∧ j = 1) ∨ ((t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12) ∧ j = 2) then .dst
  else if t = 11 ∧ j = 8 then .flg else .cpy

/-- The symbolic values word `j`'s four bytes can have in a leaf. -/
def forms : Kd → Nat → List Sym
  | .cpy, j => [ld (4 * (j + 1)), .un (.bytes 4 4) .W64 (pk (ld (4 * j)) (ld (4 * (j + 1)))),
      .un (.bytes 4 4) .W64 (pl (ld (4 * j)) (ld (4 * (j + 1))))] ++
      (if j ≤ 8 then [.un (.bytes 0 4) .W64 (pl (ld (4 * (j + 1))) (ld (4 * (j + 2))))] else [])
  | .dst, j => [.un .trunc .W32 (dE (ld (4 * (j + 1)))),
      .un (.bytes 0 4) .W64 (pk (ld (4 * (j + 1))) (ld (4 * (j + 2))))]
  | .flg, j => [fl (ld (4 * (j + 1)))]

def fldOk (S : SState) (t j off : Nat) : Bool := (forms (kind t j) j).contains (loadSym S.mem 1 off 4)

def layOk (t : Nat) (S : SState) : Bool := (lay t true).all fun p => fldOk S t p.1 p.2

def tagIs (S : SState) (c : Nat) : Bool := loadSym S.mem 1 0 4 == .lit c

def retK (t : Nat) (lf : Leaf) : Bool :=
  lf.S.regions[1]? == some 40 && (tagIs lf.S t && layOk t lf.S && condsSub (okA t) lf.conds ||
    tagIs lf.S 4294967295 && condsHit (okA t) lf.conds)

def leafOk (t : Nat) : Leaf → Bool := retOrNo 112 (cE t) [1] (asmA t) (retK t)

/-- **Every pure case's walk and leaves.** -/
theorem allOk : jumpAll code [] pureTags jtOf cE leafOk = true := by decide +kernel

end

end X86.Auto.Hint
