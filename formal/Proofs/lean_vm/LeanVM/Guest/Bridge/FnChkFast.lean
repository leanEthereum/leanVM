/-
  LeanVM.Guest.Bridge.FnChkFast

  A function's bridge checks as the kernel evaluates them in fewer steps (`kernel_copy`), equal to them.
-/

module

public import LeanVM.Guest.Bridge.FnChk
public import LeanVM.Guest.ListK
public import LeanVM.Guest.Bridge.JumpCellsDefs
meta import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.Memory.LoopsFast
import LeanVM.Guest.CheckFast

/-!
# A function's bridge checks, for the kernel

`bridge_chk%` (`Bridge/ChkLit.lean`) decides `fnChkJcK`, a function's checks with its jump cells'. Over a context
with its tables written out (`alignLit`, `Bridge/Align/`) it decides `fnChkJcL`, whose witness and computed hints read
the context's cell trie (`fnChkJc_of_L`), on its copy (`kernel_copy`, `LeanVM.Guest.KernelCopy`), equal to it
(`fnChkJcL.kc_eq`): the projection functions as projections, the `casesOn`s, matchers, `cond`, `&&` and `||` as their
recursors and the instances of `+` and `*` on `ℕ` unfolded, the results beta-reduced.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Core

open LeanVM.Guest.Check (getF)

@[expose] public section

/-- `fnChkJcK` over a context whose cell trie is given (`alignLit`, `Bridge/Align/`): the witness
and computed hints' checks read that trie, not one built from the cells. -/
noncomputable def fnChkJcL (c : ℕ) (X : AlignCtx) (n : ℕ) (cf : Core.Fn) (P : B2C.Plumb)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint))
    (cs : List ℕ) (extra : List (ℕ × ℕ)) (C : Check.Cert) (main : Bool) : Bool :=
  fnChkJcW c X n cf P code d cs extra C main
    (X.locOk && witPairJcAt X n extra (locT X.loc) C cf.body)

kernel_copy fnChkJcL within LeanVM.Guest.Bridge LeanVM.Guest.CoreMode LeanVM.Guest.B2C
  keep bufsJumpsK mergeP spanP blockAtR cntL cntS cntA blockM callsSpS callsSpL
    callsSpA noRet noRetArms blockAll armsAll witDestK blockS armsS blockB stmtB armsB noRetB
    revStep
  unfold Option.getD List.isEmpty HAdd.hAdd instHAdd Add.add instAddNat HMul.hMul instHMul Mul.mul
    instMulNat
  replace ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq
    Check.setF.kc_eq
  lift_lambdas 8

end

public section

/-- **A function's checks and its jump cells' check** from `fnChkJcL`, over a context equal to the
function's. -/
theorem fnChkJc_of_L {c : ℕ} {locs : List ℕ} {ex : List (ℕ × ℕ)} {entry : ℕ} {mn : Bool}
    {p : B2C.Plumb} {pows : Exec.PowTree} {jt : Exec.Trie ℕ} {ents : List (FnId × ℕ)} {halt len : ℕ}
    {Y : AlignCtx} {n : ℕ} {cf : Core.Fn} {P : B2C.Plumb} {code : List OffsetInstruction}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {cs : List ℕ} {extra : List (ℕ × ℕ)}
    {C : Check.Cert} {main : Bool}
    (hY : AlignCtx.ofData locs ex entry mn p pows jt ents halt len = Y)
    (hc : (getF idxCores c).getD default = cf)
    (h : fnChkJcL c Y n cf P code d cs extra C main = true) :
    FnChk (AlignCtx.ofData locs ex entry mn p pows jt ents halt len) n cf P code d cs extra locs ∧
      jcDataD P n C extra cf code main = true := by
  subst hY
  refine fnChkJc_of_K (fast := true) hc ?_
  rw [fnChkJcK, witPairJcK, Bool.cond_true, Exec.Trie.seq_eq]
  exact h

end

end LeanVM.Guest.Bridge
