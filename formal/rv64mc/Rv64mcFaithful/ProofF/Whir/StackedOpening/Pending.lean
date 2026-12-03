/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Pending

  **Other tracks' statements `verify_stacked_opening` names that are not yet on the faithful branch**, copied verbatim
  from their owners' branches so that W2's statements name the owners' exact predicates now (`WFcommon.md` section 7:
  never a weakened restatement). Each is replaced by an import when its owner's file reaches the faithful branch; the
  namespace `Pending` keeps the copies apart from the owners' `def`s until then.

  * From track F, `formal/rv64mc-faithful-wf3` at `0ef67dae61` (`Shared/Repr/Multilinear.lean`): `PlacementAtH`,
    `RingWeightOwnsH`, `StackWeightAtH`, `KeptH`, `SlotH`, `SlotOut`, `FreshBufs`; (`Shared/Contracts/Field.lean`):
    `powersP`, `PowersPre`, `PowersPost`, `PowersC`; (`Shared/Contracts/Multilinear.lean`, with F's slot apartness of
    `f671125ee2`): `eqAboveP`, `multilinearEvalEP`, `MultilinearEvalEPre`, `MultilinearEvalEPost`,
    `MultilinearEvalEC`.
  * From track T, `formal/rv64mc-faithful-wt4` (`Shared/Contracts/VecRuntime.lean`, as F copies it in
    `Shared/Repr/PendingRingWeight.lean`): `RingWeightAtH`.

  ## Main definitions

  * `RingWeightAtH`, `PlacementAtH`, `RingWeightOwnsH`, `StackWeightAtH`, `KeptH`, `SlotH`, `SlotOut`, `FreshBufs`
  * `powersP`, `PowersPre`, `PowersPost`, `PowersC`, `eqAboveP`
  * `multilinearEvalEP`, `MultilinearEvalEPre`, `MultilinearEvalEPost`, `MultilinearEvalEC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mc.CoreH.Contract
import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Whir.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-- **The `RingWeight` at `a`** (T's): its point's `Vec<E>` at `a` owning `bp`, its coefficients' at `a + 24` owning
`bc` (`GenF.Layouts.RingWeight`). -/
def RingWeightAtH (M : MachineState) (a : Word) (pt cs : List (Word × Word)) (bp bc : List Hole) : Prop :=
  EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.RingWeight.point) pt bp ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.RingWeight.coefficients) cs bc

/-- **A `Placement` at `a` is `pl`**: `variables` (below `2^64`) and `index` at `GenF.Layouts.Placement`'s offsets. -/
def PlacementAtH (M : MachineState) (a : Word) (pl : Model.PlacementRust) : Prop :=
  pl.variableCount < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Placement.variables) = BitVec.ofNat 64 pl.variableCount ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Placement.index) = pl.index

/-- **A `RingWeight` at `a` is `w`, owning `bs`**: `RingWeightAtH` of its `point` and `coefficients`, the point's
blocks first. -/
def RingWeightOwnsH (M : MachineState) (a : Word) (w : Model.RingWeightRust) (bs : List Hole) : Prop :=
  ∃ bp bc, bs = bp ++ bc ∧ RingWeightAtH M a (w.point.map Model.limbs) (w.coefficients.map Model.limbs) bp bc

/-- **A `StackWeight` at `a` is `sw`, owning `bs`** (`GenF.Layouts.StackWeight`, niche-encoded). -/
def StackWeightAtH (M : MachineState) (a : Word) : Model.StackWeightRust → List Hole → Prop
  | .eq point, bs =>
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.StackWeight.Eq.tag ∧
        EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.Eq.f0) (point.map Model.limbs) bs
  | .ring w, bs =>
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.StackWeight.Ring.tag ∧
        RingWeightOwnsH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.Ring.f0) w bs
  | .placedRing pl w, bs =>
      GenF.Layouts.StackWeight.nicheVariants ≤
          (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.tagOffset) -
            BitVec.ofNat 64 GenF.Layouts.StackWeight.nicheStart).toNat ∧
        PlacementAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.PlacedRing.f0) pl ∧
        RingWeightOwnsH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.PlacedRing.f1) w bs

/-- **The `n` bytes from `a` are kept by an allocating callee** entered at `sp` with the blocks in use `live`, owning
`own`: none is in its write set without `Out`. -/
def KeptH (env : EnvH) (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n →
    ¬ MayWriteH env.stackLimit env.alloc live own sp (fun _ => False) x

/-- **An allocating callee's `sret` slot** of `n` bytes at `a` (F's): 8-aligned, in a window, in the caller's stack
or inside a block in use the call does not own. -/
def SlotH (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ inWindow a n = true ∧
    ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
      ∃ b ∈ live, b ∉ own ∧ b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.stop)

/-- **The `n` bytes of the slot at `a0`**, a contract's `Out`. -/
def SlotOut (n : Nat) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n

/-- **The `alloc` shape's live set on return** (F's). -/
def FreshBufs (live own bufs live' : List Hole) : Prop :=
  live'.Perm (bufs ++ live.diff own) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own

/-- **`powers`' peak and drift** for `count` terms. -/
def powersP (count : Nat) : Nat := if count = 0 then 0 else alignSize (GenF.Layouts.E.byteSize * count)

/-- **`powers`' arguments**: it owns nothing; the result's `Vec` header at `a0` (`SlotH`). -/
def PowersPre (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize

/-- **`powers`' result**: `Model.powersM (a1, a2) a3` as a `Vec<E>` at `a0` owning the returned blocks. -/
def PowersPost (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FreshBufs live own bufs live' ∧
    EVecAtH m' (regs .x10) (Model.powersM (regs .x11, regs .x12) (regs .x13).toNat) bufs

/-- **`powers(base, count)`**, total (F's `Field.Powers.total_image`). -/
def PowersC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need PowersPre PowersPost (SlotOut GenF.Layouts.Vec.byteSize)
    (fun regs _ => powersP (regs .x13).toNat) (fun regs _ => powersP (regs .x13).toNat)

/-- **`eq_above`'s peak**: the selector point of `d` coordinates. -/
def eqAboveP (d : Nat) : Nat := if d = 0 then 0 else alignSize (GenF.Layouts.E.byteSize * d)

/-- **`multilinear_eval::<E>`'s peak** for a table of `t` entries and a point of `n` coordinates. -/
def multilinearEvalEP (t n : Nat) : Nat :=
  if n < 64 ∧ t = 2 ^ n then
    alignSize (GenF.Layouts.E.byteSize * t) + if 256 ≤ t / 2 then alignSize (GenF.Layouts.E.byteSize * 1408) else 0
  else 0

/-- **`multilinear_eval::<E>`'s arguments** (with the slot apart from both slices, F's `f671125ee2`). -/
def MultilinearEvalEPre (env : EnvH) (mle pt : List E) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * mle.length) ∧
    ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m ∧
    KeptH env live [] (regs .x2) (regs .x13) (GenF.Layouts.E.byteSize * pt.length) ∧
    (mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * mle.length ≤ (regs .x10).toNat) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
      (regs .x13).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat)

/-- **`multilinear_eval::<E>`'s result**, two-sided by `ResultEAtH`; both slices unchanged. -/
def MultilinearEvalEPost (env : EnvH) (mle pt : List E) (_live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  ResultEAtH m' (regs .x10) (Model.multilinearEvalRust mle pt) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m' ∧ ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m'

/-- **`multilinear_eval::<E>(mle, point)`**, total (F's `Multilinear.MultilinearEvalE.total_image`). -/
def MultilinearEvalEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mle pt, ScopedTH env p i need (MultilinearEvalEPre env mle pt)
    (MultilinearEvalEPost env mle pt)
    (SlotOut GenF.Layouts.ResultE.byteSize) (fun _ _ => multilinearEvalEP mle.length pt.length)

end Rv64mc.ProofF.Whir.Pending
