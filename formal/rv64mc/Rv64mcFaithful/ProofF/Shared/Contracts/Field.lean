/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Field

  **The frozen contracts of track F's field kernels** (`waves.md` 2.3), over `HoldsTH`. Those of wave F1 and `KInvC`
  reach no allocator, so each is the plain shape of `MemsetH` (`WFcommon.md` section 2): it writes only its own
  stack and never stops. `ESumChainC` frees (the drop shape, no stop) and `PowersC` allocates (`ContractTH`, stopping
  only without `Room`).

  * `ClmulC`: `verifier::field::clmul(a, b) -> u128`, `Model.clmul` (`Spec.Field.Clmul.Post`, reused);
  * `EMulC`: `<E as Mul>::mul`, `Model.eMul` on the limbs (`Spec.Field.EMul.Post`, reused);
  * `EPowC`: `E::pow(self, exponent)`, `Model.ePow` of `self`'s limbs. Unlike the legacy image's `GEN.pow`
    (`Spec.Field.EPow`), the faithful image's `pow` takes `self` (`a0`, `a1`) and the exponent (`a2`).

  * `KInvC` (wave F2): `K::inv`, `Model.kInv` (`Spec.Field.KInv.Post`, reused): the inverse in `K`, zero to zero;
  * `ESumChainC` (wave F2): `E::sum` over `Chain<IntoIter<E>, IntoIter<E>>`, passed by reference (`a0`): the sum of
    both halves' remaining elements (`Model.eSum`), and both halves' buffers freed (the `DropSpecT` shape:
    `HoldsTH` with `HeapW`, no stop, `HeapPost` at drift `0`, the live set the entry's without exactly the freed
    blocks). A half is `None` (its buffer word `0`) or an `IntoIter` (`IntoIterEAtH`); `ESumChainC.toContractTH`
    restates it as a `ContractTH`.

  * `PowersC` (wave F3): `powers(base, count) -> Vec<E>`, `Model.powersM` of `base`'s limbs: `ContractTH` in the
    `alloc` shape (`WFcommon.md` sections 2 to 4), the result's header at the `sret` slot `a0` (`SlotH`), owning the
    one buffer it returns (`FreshBufs`), peak and drift `alignSize (16 count)` (none for `count = 0`); it stops only
    without `Room` (at the image's allocator, whose heap ends below `2^63`, `capacity_overflow`, where `16 count`
    exceeds `isize::MAX`, has no `Room` either).

  The owner's theorems: `Field.Clmul.total_image`, `Field.EMul.total_image`, `Field.EPow.total_image`,
  `Field.KInv.total_image`, `Field.ESumChain.total_image`, `Field.Powers.total_image`, each at the image's function
  for every `need` at least its `GenF.Needs` value.

  ## Main definitions

  * `ClmulC`, `EMulC`, `EPowPost`, `EPowC`, `KInvC`
  * `IntoIterEAtH`, `OptIntoIterEAtH`, `ChainHdr`, `ESumChainPre`, `ESumChainC`
  * `powersP`, `PowersPre`, `PowersPost`, `PowersC`

  ## Main results

  * `ESumChainC.toContractTH`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Spec.Field.EMul
import Rv64mc.Spec.Field.KInv
import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.Shared.Repr.Multilinear

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field

/-- **`clmul(a, b)`**: the carry-less product `Model.clmul a b`, low word in `a0`, high word in `a1`; it writes only
its stack and never stops. -/
def ClmulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) Clmul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`<E as Mul>::mul(self, rhs)`**: `self`'s limbs in `a0`, `a1`, `rhs`'s in `a2`, `a3`; `Model.eMul`'s limbs in
`a0`, `a1`; it writes only its stack and never stops. -/
def EMulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) EMul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- `E::pow`'s result: `Model.ePow` of `self`'s limbs (`a0`, `a1`) and the exponent (`a2`), in `a0`, `a1`. -/
def EPowPost (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.ePow (regs .x10, regs .x11) (regs .x12)).1 ∧
    r' .x11 = (Model.ePow (regs .x10, regs .x11) (regs .x12)).2

/-- **`E::pow(self, exponent)`**: `Model.ePow`'s limbs (`EPowPost`); it writes only its stack and never stops. -/
def EPowC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) EPowPost (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`K::inv(self)`**: `Model.kInv a0` in `a0` (zero to zero); it writes only its stack and never stops. -/
def KInvC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) KInv.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

open Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared in
/-- **An `IntoIter<E>` at `a` with `es` left, owning `bs`**: its 32 bytes `buf`, `ptr`, `cap`, `end` (the offsets
`E::sum<Chain>` reads), the buffer of `16 cap` bytes at `buf` (`BufH`, its block `bs`), the elements left from `ptr`
to `end = ptr + 16 |es|` inside the buffer. Only where an element is left are `buf` nonzero and `ptr` 8-aligned
(`WFcommon` section 3: an empty buffer's pointer dangles); `OptIntoIterEAtH.of_eVecAtH`
(`Shared/Lemmas/IntoIter.lean`) builds it from a `Vec<E>`. -/
def IntoIterEAtH (M : MachineState) (a : Word) (es : List (Word × Word)) (bs : List Hole) : Prop :=
  ∃ (buf cap : Nat) (ptr : Word), M.getMem a = BitVec.ofNat 64 buf ∧ M.getMem (a + 8#64) = ptr ∧
    M.getMem (a + 16#64) = BitVec.ofNat 64 cap ∧ M.getMem (a + 24#64) = ptr + BitVec.ofNat 64 (16 * es.length) ∧
    BufH (BitVec.ofNat 64 buf) (16 * cap) bs ∧ buf ≤ ptr.toNat ∧ ptr.toNat + 16 * es.length ≤ buf + 16 * cap ∧
    buf + 16 * cap < 2 ^ 64 ∧ (es = [] ∨ buf ≠ 0 ∧ ptr.toNat % 8 = 0) ∧
    ∀ k (h : k < es.length), EAtH M (ptr + BitVec.ofNat 64 (16 * k)) es[k]

open Rv64mc.Heap.Llff in
/-- **An `Option<IntoIter<E>>` at `a`**: `None` its buffer word `0`, owning nothing; `Some` an `IntoIterEAtH`. -/
def OptIntoIterEAtH (M : MachineState) (a : Word) : Option (List (Word × Word)) → List Hole → Prop
  | none, bs => M.getMem a = 0#64 ∧ bs = []
  | some es, bs => IntoIterEAtH M a es bs

open Rv64mc.Heap.Llff in
/-- **Where the `Chain` lies**: 8-aligned, its 64 bytes on the caller's stack, or inside a block in use other than
the buffers `B` it owns. The code reads the header before it frees anything, so `B` is excluded only for
simplicity; it holds at the one call site, whose `Chain` is on its stack. -/
def ChainHdr (live B : List Hole) (sp a : Word) : Prop :=
  a.toNat % 8 = 0 ∧ ((sp.toNat ≤ a.toNat ∧ a.toNat + 64 ≤ 0xc0000000) ∨
    ∃ b ∈ live, b ∉ B ∧ b.addr ≤ a.toNat ∧ a.toNat + 64 ≤ b.stop)

open Rv64mc.Heap.Llff in
/-- `E::sum<Chain>`'s precondition: the `Chain` at `a0` (`ChainHdr`), its halves `xs` (at `a0`) and `ys` (at
`a0 + 32`) owning `ba` and `bb`, distinct and owned by the call. -/
def ESumChainPre (xs ys : Option (List (Word × Word))) (ba bb : List Hole) (live own : List Hole)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  ChainHdr live (ba ++ bb) (regs .x2) (regs .x10) ∧ OptIntoIterEAtH m (regs .x10) xs ba ∧
    OptIntoIterEAtH m (regs .x10 + 32#64) ys bb ∧ (ba ++ bb).Nodup ∧ ∀ b ∈ ba ++ bb, b ∈ own

open Rv64mc.Heap Rv64mc.Heap.Llff in
/-- **`E::sum(chain)`** with `need` bytes of stack, never stopping: from the `Chain` (`ESumChainPre`) and the ghost
allocator in memory, `Model.eSum` of both halves' elements left, in order, in `a0`, `a1`, and both buffers freed
(`HeapPost` at drift `0`: the live set the entry's without exactly `ba ++ bb`, none of them in use). It writes its
stack, the allocator's static and the heap outside the blocks in use it does not own. -/
def ESumChainC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys ba bb live own τ, HoldsTH env p i need
    (fun regs m => ESumChainPre xs ys ba bb live own regs m ∧ HeapPre env.alloc live own τ m)
    (fun _ _ r' m' => r' .x10 = (Model.eSum (xs.getD [] ++ ys.getD [])).1 ∧
      r' .x11 = (Model.eSum (xs.getD [] ++ ys.getD [])).2 ∧
      HeapPost env.alloc live own τ 0
        (fun live' => live' = live.diff (ba ++ bb) ∧ ∀ b ∈ ba ++ bb, b ∉ live') m')
    (HeapW env live own fun _ _ _ => False)

open Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared in
/-- **`powers`' peak and drift** for `count` terms: the result's buffer (`Vec::with_capacity(count)`), none for
`count = 0`. -/
def powersP (count : Nat) : Nat := if count = 0 then 0 else alignSize (GenF.Layouts.E.byteSize * count)

open Rv64mc.Heap.Llff Rv64mc.ProofF.Shared in
/-- **`powers`' arguments**: it owns nothing; the result's `Vec` header at `a0` (`SlotH`); `base`'s limbs in `a1`,
`a2` and `count` in `a3`, any. -/
def PowersPre (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize

open Rv64mc.Heap.Llff Rv64mc.ProofF.Shared in
/-- **`powers`' result**: `Model.powersM (a1, a2) a3`, the `count` powers `1, base, base^2, ...`, as a `Vec<E>` at
`a0` (`EVecAtH`) owning the returned blocks `bufs` (`FreshBufs`). -/
def PowersPost (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FreshBufs live own bufs live' ∧
    EVecAtH m' (regs .x10) (Model.powersM (regs .x11, regs .x12) (regs .x13).toNat) bufs

open Rv64mc.ProofF.Shared in
/-- **`powers(base, count)`**, total: `Model.powersM`, `ContractTH` in the `alloc` shape at peak and drift
`powersP count`; it writes its stack, the slot, the allocator's static and the heap outside the blocks in use, and
stops only without `Room`. The owner's theorem: `Field.Powers.total_image`. -/
def PowersC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need PowersPre PowersPost (SlotOut GenF.Layouts.Vec.byteSize)
    (fun regs _ => powersP (regs .x13).toNat) (fun regs _ => powersP (regs .x13).toNat)

open Rv64mc.Heap Rv64mc.Heap.Llff in
/-- **`ESumChainC` as a `ContractTH`** (for `ContractTH.call`): the register facts moved under `HeapPost`'s
live set, peak and drift `0`, the stop `False` widened to `HeapStop`. -/
theorem ESumChainC.toContractTH {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ESumChainC env p i need)
    (xs ys : Option (List (Word × Word))) (ba bb : List Hole) :
    ContractTH env p i need (fun live own _ => ESumChainPre xs ys ba bb live own)
      (fun live _ _ _ _ r' _ live' => r' .x10 = (Model.eSum (xs.getD [] ++ ys.getD [])).1 ∧
        r' .x11 = (Model.eSum (xs.getD [] ++ ys.getD [])).2 ∧ live' = live.diff (ba ++ bb) ∧
        ∀ b ∈ ba ++ bb, b ∉ live')
      (fun _ _ _ => False) (fun _ _ => 0) (fun _ _ => 0) := fun live own τ =>
  ((h xs ys ba bb live own τ).mono_post
    (fun _ _ _ _ _ ⟨h10, h11, h', lv, hat, hr, hs⟩ => ⟨h', lv, hat, hr, h10, h11, hs⟩)
    fun _ _ _ _ hw => hw).mono_stop fun _ _ _ _ _ hf => hf.elim

end Rv64mc.ProofF.Shared.Contracts

/--
info: 'Rv64mc.ProofF.Shared.Contracts.ESumChainC.toContractTH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.Contracts.ESumChainC.toContractTH
