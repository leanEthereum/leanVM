/-
  LeanVM.Guest.B1.Sig.XmssPopsSpec

  What each piece of `verify_lean_xmss`'s segment pops, named: the hinted index's shifts, the
  randomizer and the digit words, each group's arms' chain starts, each window's arms' siblings.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPopsKit
public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.XmssSat

/-!
# The pieces' pops, named

`xPopSpec i` is what piece `i` of the check's segment (`xP i`, cut as the link cuts it) pops, as
names (`PiecePops`): the prologue the leaf index's shifts `his[0..4]` (`"lx_index"`), the
randomizer's cells (`"randomizer"`) and the digit groups' words (`"lx_digits"`); arm `k` of digit
group `p` its three chains' hinted starts (`"chain_starts"`); arm `k` of window `w` the hinted
sibling of each of its levels (`"lx_path"`); the leaf's dispatch and the root's loads nothing.
`xPopsOk i` is the check the kernel evaluates for piece `i`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- Arm `k` of digit group `p`: its three chains' hinted starts. -/
def xGroupPops (p k : ℕ) : List (PopN LxName) :=
  (List.range 3).map fun r => ("chain_starts", [.start (3 * p + r) k 0, .start (3 * p + r) k 1])

/-- Arm `k` of window `w`: the hinted sibling of each of its levels. -/
def xWindowPops (w k : ℕ) : List (PopN LxName) :=
  (List.range (lxLevels w)).map fun r => ("lx_path", [.sib w k r 0, .sib w k r 1])

/-- The prologue's entries: the leaf index's shifts, the randomizer, the digit groups' words. -/
def xProloguePops : List (PopN LxName) :=
  [("lx_index", (List.range 5).map .his), ("randomizer", [.rho 0, .rho 1]),
    ("lx_digits", (List.range 24).map .grp)]

/-- **What piece `i` of the check pops**, named. -/
def xPopSpec (i : ℕ) : PiecePops LxName :=
  if i = 0 then ⟨xProloguePops, none⟩
  else if i ≤ 24 then ⟨[], some (.v (.grp (i - 1)), (List.range 64).map (xGroupPops (i - 1)))⟩
  else if i = 25 then ⟨[], some (.v (.win 5), [[], []])⟩
  else if i ≤ 30 then
    ⟨[], some (.v (.win (i - 26)), (List.range (lxWinArms (i - 26))).map (xWindowPops (i - 26)))⟩
  else ⟨[], none⟩

/-- Piece `i` pops as `xPopSpec i` says. -/
noncomputable def xPopsOk (i : ℕ) : Bool := lxMap.piecePopsOk (xPopSpec i) (xP i)

end
end LeanVM.Guest.B1.Sig
