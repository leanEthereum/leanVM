/-
  LeanVM.Guest.B1.LeanPcs.FoldRoundsAtGrindChk

  What the placement and the exactness read of a grinding iteration's block, checked by the kernel
  at every deployed grind width.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FoldRounds
public import LeanVM.Guest.B1.Gkr.GlsWords
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.Whir.WinEx
public import LeanVM.Guest.Exact.Pins

/-!
# A grinding iteration's block, statically

The block `grindLoopA bits` inlines `grind_check`, whose length depends on the grind width, so
what the placement reads of it is checked by the kernel, once over the deployed widths, and once
over the specializations for the pinned hints.

* `grindLoadOk`: a load of the block: the chain's two pairs through the value `7`, the round's
  three words through `11`, the sponge's capacity through `8`, the challenge's cell, or a window's
  table read.
* `grindLoop_chk`: the block is flat atoms, with one frame run, the state left at the value `54`,
  and only such loads.
* `grindLoop_pins`: every computed hint of a grinding helper but its window hints is pinned by the
  atoms around it (`pinsAll`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Memory

@[expose] public section

/-- A load of a grinding iteration's block, by its pointer's value and its offset. -/
def grindLoadOk (bits : ℕ) (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 7) && decide (q.2 < 4)) || (decide (q.1 = .n 11) && decide (q.2 < 3)) ||
    (decide (q.1 = .n 8) && decide (8 ≤ q.2 ∧ q.2 < 13)) ||
    (decide (q.1 = .n (grindEnd bits + 7)) && decide (q.2 = 0)) ||
    (decide (q.1 = .n (72 + (gcW bits + 7))) && decide (q.2 = 0)) ||
    (decide (q.2 = 0) && (List.range (gcW bits)).any fun i ↦
      decide (q.1 = .n (72 + (gcW bits + 9 * (i + 1) + 6))))

/-- The block at `bits` is flat atoms without a `HeapBuf`, its one frame run is the state left at
the value `54`, pointed to by the value after the claim's, and its loads are `grindLoadOk`. -/
def grindLoopChk (bits : ℕ) : Bool :=
  (grindLoopA bits).all LeanVM.Core.Stmt.flat && (grindLoopA bits).all noLoadIte &&
    (grindLoopA bits).all Tables.gwNoDisp &&
    ((grindLoopA bits).filterMap Main.Stmt.allocSz).isEmpty &&
    decide ((grindLoopA bits).filterMap Main.Stmt.addrS = [(.n (grindEnd bits + 6), .n 54)]) &&
    ((grindLoopA bits).filterMap Main.Stmt.callS).isEmpty &&
    ((grindLoopA bits).filterMap Stmt.loadS).all (grindLoadOk bits)

/-- **Every deployed grind width's block passes the placement's check.** -/
theorem grindLoop_chk : grindBitsDeployed.all grindLoopChk = true := by decide +kernel

/-- A window hint. -/
def isWin (a : Atom) : Bool := !a.noWin

/-- A grinding helper's computed hints but its window hints are pinned (`pinsAll`). -/
def grindPinChk (e : ℕ × FnId × FnId) : Bool :=
  e.1 == 0 ||
    Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll [] (grindLoopBody e.1 e.2.2)

/-- **Every grinding helper's computed hints but its window hints are pinned.** -/
theorem grindLoop_pins : foldRoundsTable.all grindPinChk = true := by decide +kernel

end
end LeanVM.Guest.B1.LeanPcs
