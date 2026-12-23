/-
  LeanVM.Guest.CoreMode.FrameFast

  The frame walk's, the pairing's and the core route's checks as the kernel evaluates them in fewer steps
  (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.CoreMode.FrameK
public import LeanVM.Guest.CoreMode.PairDefs
public import LeanVM.Guest.CheckFast
public import LeanVM.Guest.ListK
public import LeanVM.Guest.CoreMode.CodeK
public import LeanVM.Guest.CoreMode.CallsK
public import LeanVM.Guest.CoreMode.HeapLocFast
meta import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.CoreMode.FaRetK

/-!
# The frame walk's, the pairing's and the core route's checks, for the kernel

The frame modules decide `FK.frameWinK`, the core route's modules the walk of a function with frame runs with their own checks (`frameCoreK`), the pairing modules the pairing's pass `pairGoK`, and the
core route's modules (`core.py`) their functions' checks (`codeOkK`, `callsBK`, `ownOk`, …) on their copies (`kernel_copy`, `LeanVM.Guest.KernelCopy`): the projection functions as projections, the `casesOn`s and
matchers as their recursors, the result beta-reduced. Each check's copy is equal to it (`frameOkK.kc_eq`, …). One
`kernel_copy` makes them all, so that the helpers they share are copied once; those the heap items' copies
already hold are theirs (`HeapLocFast.lean`). The copies read a callee's heap cells at a cursor
down its mode signature's products (`fitPostK` for `fitPost`), and a function's promised products
at one down its promised cells (`sigOkPostK` for `sigOkPost`).
-/

namespace LeanVM.Guest.CoreMode.FK

@[expose] public section

kernel_copy frameOkK frameWinK pairGoK codeOkK callsBK callsBLK ownOk retVOk bodyCoreK shapeRestK nzrOkK faRetK faTailK
    faCallK loopCodeK frameCoreK
    within LeanVM.Guest.CoreMode
  keep instDecidableEqCRun instDecidableEqCCell instDecidableEqCIdx CIdx.ctorIdx CRes.ctorIdx stmtsAll armsAll subAll allTopK
    facDomL
  replace ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq fitPostK_eq sigOkPostK_eq
  lift_lambdas 8

end

end LeanVM.Guest.CoreMode.FK
