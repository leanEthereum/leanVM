/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.StackWords

  **Reading a frame's words through the stores of a straight-line stretch**, and moving a `Vec` header: helpers every
  allocating function with a stack-resident `Vec` header uses (track F's `powers`, `Scaler::new`'s pattern).

  ## Main results

  * `gsn`: a read past a store at another constant offset from the same base
  * `getMem_setMem_below`: a read at or above `top - k` past a store at `top - k'`, `k < k'`
  * `VecAtH.move`: the same three header words at another address hold the same `Vec`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Tactic.Heap

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff

/-- **A read past a store at another offset from the same base.** -/
theorem gsn {M : MachineState} {A c1 c2 v : Word} (h : c1 ≠ c2) :
    (M.setMem (A + c1) v).getMem (A + c2) = M.getMem (A + c2) :=
  MachineState.getMem_setMem_ne fun e => h (by simpa using e.symm)

/-- **A read at or above `top - k` past a store at `top - k'`** (the word `c` is `-k'`), `k < k'`, both below `top`. -/
theorem getMem_setMem_below {M : MachineState} {top a c v : Word} {k k' : Nat} (hc : c.toNat + k' = 2 ^ 64)
    (hk : k < k') (hk' : k' ≤ top.toNat) (ha : top.toNat - k ≤ a.toNat) :
    (M.setMem (top + c) v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add] at this
    omega

/-- **A `Vec` header moved**: the same three words at another address hold the same `Vec`. -/
theorem VecAtH.move {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → List Hole → Prop}
    {M : MachineState} {a a' : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz ElemAt M a xs bs)
    (hc : M.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) :
    VecAtH sz ElemAt M a' xs bs := by
  obtain ⟨cap, ptr, buf, ebs, h1, h2, h3, h4⟩ := h
  exact ⟨cap, ptr, buf, ebs, hc.trans h1, hp.trans h2, hl.trans h3, h4⟩

end Rv64mc.ProofF.Shared
