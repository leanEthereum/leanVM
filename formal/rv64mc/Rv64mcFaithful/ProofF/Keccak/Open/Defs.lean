/-
  Rv64mcFaithful.ProofF.Keccak.Open.Defs

  **The contract of `keccak::open`** (`GenF.Idx.Verifier.Keccak.Open`, 1,900 instructions; `maps/keccak-open.md`):
  `open(transcript, shape, claim, first, count, value) -> Result<(Vec<E>, [E; 64], E), VerifierError>`, the result's
  slot (1,064 bytes, `GenF.Layouts.ResultLayerOut`) in `a0`, the transcript in `a1`, `log_steps` and `depth` in `a2`,
  `a3`, the claim (`keccak::Claim`, by reference) in `a4`, `first` and `count` in `a5`, `a6`, the value's limbs in
  `a7`, `t3`.

  **Shape.** `ContractTH`, `alloc`: it owns nothing, returns the slot's `Vec<E>` (which `sumcheck` allocated) and
  frees the three vectors it allocates itself (the equalities, the two kernels). Its post is the Model's
  `Model.openRust ⟨log_steps, depth⟩ claim first count value` run on the transcript's state, two-sided: `Ok` (the
  first word not the niche) with the slot's `Vec`, the row, the value and the transcript's next state exactly where
  the Model has a value; `Err` (the niche) with nothing left allocated exactly where it fails.

  **The stop** is T's exact shape (`ContractXTH`): `a0 = 2` without `Room` for `openP` (the allocation at label 52 or
  a callee's) or at `sumcheck`'s panic (`openFail`: `absorb`'s assertion, the Model's failure by panic), which needs
  nothing of the transcript's ground challenge from `verify_keccak`. **What `Pre` excludes**, every other panic:
  * `depth ≤ 24`: the prologue computes `slot_bits` by comparisons of `depth` that give `5` above `12`, where the Model
    gives `log2_ceil(25 · 0) = 0` above `24`;
  * `4 ≤ log_steps ≤ |point| + 4`: `claim.point[pack_bits..]` (`slice_index_fail` otherwise, `pack_bits` wrapping
    below `4`);
  * `|point| - pack_bits < 59`: `eq_kernel`'s own bound (`Pending.EqKernelC`);
  * `count ≤ 2^(|point| - pack_bits)` and `25 (first + count) ≤ 2^slotBits`: the two `panic_bounds_check`s, the
    segment kernel's and the slot kernel's indices (every index the loops reach is below these);
  * `|weights| = 1600` (`KeccakSized`): 25 whole lanes of 64, so the slot index `25 (first + segment) + lane` stays
    below the bound above and every chunk is a whole one.
  At `verify_keccak`'s two sites (`first, count` = `1, segments - 1` and `0, segments`) all hold at the shape `walk`
  passes (`keccak_shape`: `depth = 12`), with the claims `KeccakSized`: `campaign/faithful/wk2-defence.md` traces each.

  Peak `openP`: the equalities, `sumcheck`'s peak (`Pending.scP 3 slotBits`, the slot's buffer in it) and the two
  kernels' peaks (`Pending.ekP`); drift: the slot's buffer (`Pending.scD slotBits`) above the equalities it was
  allocated beside.

  ## Main definitions

  * `shapeOf`, `vecPtrAt`, `BufRd`, `OpenPre`, `OpenPost`, `OpenOut`, `openP`, `openD`, `OpenC`
-/

import Rv64mcFaithful.ProofF.Keccak.Pending
import Rv64mcFaithful.ProofF.Shared.Repr.Keccak
import Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Shared (ReadOk DstOk)

/-- The shape `open` is called with: `log_steps` in `a2`, `depth` in `a3`. -/
def shapeOf (regs : Reg → Word) : Model.KeccakShape := ⟨(regs .x12).toNat, (regs .x13).toNat⟩

/-- The claim's `point` coordinates the segment kernel takes: `|point| - pack_bits`. -/
def tailOf (c : KeccakClaim) (logSteps : Nat) : Nat := c.point.length - (logSteps - 4)

/-- The claim's `Vec` at field `o` (`point` or `weights`): its buffer pointer. -/
def vecPtrAt (regs : Reg → Word) (m : MachineState) (o : Nat) : Word :=
  m.getMem (regs .x14 + BitVec.ofNat 64 (o + GenF.Layouts.Vec.ptr))

/-- **A claim's buffer the code reads by doublewords**: empty, or its pointer 8-aligned and its `16 n` bytes in a
window. -/
def BufRd (ptr : Word) (n : Nat) : Prop :=
  n = 0 ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (GenF.Layouts.E.byteSize * n) = true)

/-- **`open`'s precondition**, owning nothing: the transcript `t` at `a1` owning `bs` through its proof and the
result slot at `a0` as T's heap-using transcript methods ask them (`TranscSlotPre`: the transcript writable and off
the free heap, its proof's blocks in use, the slot 8-aligned, writable, off the free heap and apart from the
transcript, the `Proof` and its blocks), the slot and the transcript's 360 bytes moreover on the caller's stack, so
that no allocation, free or store into a block reaches them; the claim `c` at `a4` owning `bsc`: its 88-byte header
on the caller's stack or inside a block in use (`HdrAtN`) and in a window (`ReadOk`), its blocks in use and apart
from the transcript, apart from the slot, its `point` and `weights` buffers 8-aligned and in a window, `1600` weights
(`KeccakSized`: 25 whole lanes); the value `v`'s limbs in `a7`, `t3`; and the bounds that rule out every panic. -/
def OpenPre (env : EnvH) (t : Model.TState) (bs : List Hole) (c : KeccakClaim) (bsc : List Hole) (v : E)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧
    TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultLayerOut.byteSize t m ∧
    (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + GenF.Layouts.ResultLayerOut.byteSize ≤ 0xc0000000 ∧
    (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ 0xc0000000 ∧
    KeccakClaimAtH m (regs .x14) c bsc ∧ (∀ b ∈ bsc, b ∈ live) ∧
    Drop.Claim.HdrAtN live [] (regs .x2) (regs .x14).toNat GenF.Layouts.KeccakClaim.byteSize ∧
    ReadOk env (regs .x2) (regs .x14) GenF.Layouts.KeccakClaim.byteSize ∧
    (∀ b ∈ bsc, ApartB (regs .x11) GenF.Layouts.Transcript.byteSize b) ∧
    Spec.Transcript.Apart (regs .x14) GenF.Layouts.KeccakClaim.byteSize (regs .x10)
      GenF.Layouts.ResultLayerOut.byteSize ∧
    Spec.Transcript.Apart (regs .x14) GenF.Layouts.KeccakClaim.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
    BufRd (vecPtrAt regs m GenF.Layouts.KeccakClaim.point) c.point.length ∧
    BufRd (vecPtrAt regs m GenF.Layouts.KeccakClaim.weights) c.weights.length ∧
    regs .x17 = (Model.limbs v).1 ∧ regs .x28 = (Model.limbs v).2 ∧
    (regs .x13).toNat ≤ 24 ∧ 4 ≤ (regs .x12).toNat ∧ (regs .x12).toNat - 4 ≤ c.point.length ∧
    tailOf c (regs .x12).toNat < 59 ∧ (regs .x16).toNat ≤ 2 ^ tailOf c (regs .x12).toNat ∧
    25 * ((regs .x15).toNat + (regs .x16).toNat) ≤ 2 ^ (shapeOf regs).slotBits ∧ c.weights.length = 1600

/-- **`open`'s panic**: `sumcheck`'s (`sumcheckFail`, `absorb`'s assertion), its first and only transcript call, of
degree `3` over `slotBits` rounds without equalities from the value `v`; no other callee can panic under `OpenPre`. -/
def openFail (t : Model.TState) (v : E) (regs : Reg → Word) : Prop :=
  sumcheckFail 3 (List.replicate (shapeOf regs).slotBits none) ([], v) t

/-- **`open`'s result, two-sided**: where `Model.openRust` has a value, the slot is `Ok` with a `Vec<E>` of the
slot's challenges whose buffer is new and in use (the live set a permutation of it and the entry's, T's form), the
row's 64 `E`s at `+ 0x18`, the value at `+ 0x418`, and the transcript at its next state owning the same `bs`, its
proof where it was (so that `verify_keccak`'s second call finds it); where it fails without a panic, the slot's
first word is the niche, the live set as it was, and no panic (`¬ openFail`). -/
def OpenPost (env : EnvH) (t : Model.TState) (bs : List Hole) (c : KeccakClaim) (v : E) (live _own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) :
    Prop :=
  match (Model.openRust (shapeOf regs) c (regs .x15).toNat (regs .x16).toNat v).run t with
  | some ((slot, row, v'), t') =>
    m'.getMem (regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag ∧
      (∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
        EVecAtH m' (regs .x10) (slot.map Model.limbs) bufs) ∧
      EListAtH m' (regs .x10 + 0x18#64) (row.map Model.limbs) ∧ EAtH m' (regs .x10 + 0x418#64) (Model.limbs v') ∧
      TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag ∧ live'.Perm live ∧
      ¬ openFail t v regs

/-- What it writes besides its stack and the heap's free and fresh blocks: the result slot, the transcript
(`TrOut`, as T's callees write it). -/
def OpenOut (regs : Reg → Word) (_m : MachineState) (w : Word) : Prop :=
  (regs .x10).toNat ≤ w.toNat ∧ w.toNat < (regs .x10).toNat + GenF.Layouts.ResultLayerOut.byteSize ∨
    TrOut (regs .x11) w

/-- The claim's point length as `open` reads it: the `len` of the `Vec` at `claim + 0x18`. -/
def pointLenAt (regs : Reg → Word) (m : MachineState) : Nat :=
  (m.getMem (regs .x14 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len))).toNat

/-- **`open`'s peak**: the equalities (`24 slotBits` bytes), `sumcheck`'s peak for degree `3` (the slot's buffer in
it), and the two kernels' peaks (`2^(|point| - pack_bits)` and `2^slotBits` `E`s); each phase's blocks in use are a
sub-sum of these. -/
def openP (regs : Reg → Word) (m : MachineState) : Nat :=
  alignSize (24 * (shapeOf regs).slotBits) + scP 3 (shapeOf regs).slotBits +
    ekP (pointLenAt regs m - ((regs .x12).toNat - 4)) + ekP (shapeOf regs).slotBits

/-- **`open`'s drift**: the slot's buffer, `slotBits` `E`s, allocated by `sumcheck` while the equalities
(`24 slotBits` bytes) are in use, so it ends at most that far above the entry's top. -/
def openD (regs : Reg → Word) (_m : MachineState) : Nat :=
  alignSize (24 * (shapeOf regs).slotBits) + scD (shapeOf regs).slotBits

/-- **The total contract of `keccak::open`**, with `need` bytes of stack, in T's exact-stop shape: from `OpenPre`,
`OpenPost` at drift `openD`, writing its stack, `OpenOut`, the allocator's static and the heap outside the blocks
in use; it stops (`a0 = 2`) only without `Room` for `openP` or at `sumcheck`'s panic (`openFail`). -/
def OpenC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t bs c bsc v, ContractXTH env p i need (OpenPre env t bs c bsc v) (OpenPost env t bs c v) OpenOut openP openD
    fun _ _ _ regs _ => openFail t v regs

end Rv64mc.ProofF.Keccak.Open
