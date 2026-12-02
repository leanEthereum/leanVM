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

  **What `Pre` excludes** (no `Fail`: the only stop left is `HeapStop`, the allocation at label 52 or a callee's):
  * `depth ≤ 24`: the prologue computes `slot_bits` by comparisons of `depth` that give `5` above `12`, where the Model
    gives `log2_ceil(25 · 0) = 0` above `24`;
  * `4 ≤ log_steps ≤ |point| + 4`: `claim.point[pack_bits..]` (`slice_index_fail` otherwise, `pack_bits` wrapping
    below `4`);
  * `|point| - pack_bits < 59`: `eq_kernel`'s own bound (`Pending.EqKernelC`);
  * `count ≤ 2^(|point| - pack_bits)` and `25 (first + count) ≤ 2^slotBits`: the two `panic_bounds_check`s, the
    segment kernel's and the slot kernel's indices (every index the loops reach is below these);
  * `|weights| ≤ 1600`: at most 25 lanes, so the slot index `25 (first + segment) + lane` stays below the bound above.
  At `verify_keccak`'s two sites (`first, count` = `1, segments - 1` and `0, segments`) all hold at the shape `walk`
  passes (`keccak_shape`: `depth = 12`), with the claims `KeccakSized`: `wk2-defence.md` traces each.

  Peak `openP`: the equalities, `sumcheck`'s peak (`Pending.scP 3 slotBits`, the slot's buffer in it) and the two
  kernels' peaks (`Pending.ekP`); drift: the slot's buffer (`Pending.scD slotBits`) above the equalities it was
  allocated beside.

  ## Main definitions

  * `shapeOf`, `packBitsOf`, `OpenPre`, `OpenPost`, `OpenOut`, `openP`, `openD`, `OpenC`
-/

import Rv64mcFaithful.ProofF.Keccak.Pending
import Rv64mcFaithful.ProofF.Shared.Repr.Keccak

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk)

/-- The shape `open` is called with: `log_steps` in `a2`, `depth` in `a3`. -/
def shapeOf (regs : Reg → Word) : Model.KeccakShape := ⟨(regs .x12).toNat, (regs .x13).toNat⟩

/-- The claim's `point` coordinates the segment kernel takes: `|point| - pack_bits`. -/
def tailOf (c : KeccakClaim) (logSteps : Nat) : Nat := c.point.length - (logSteps - 4)

/-- **`open`'s precondition**, owning nothing: the transcript `t` at `a1` (writable, its proof's blocks in use and
not owned); the result slot at `a0` (8-aligned, writable, apart from the transcript); the claim `c` at `a4` owning
`bsc` (in use; its 88 bytes readable, apart from the slot and the transcript); the value `v`'s limbs in `a7`, `t3`;
and the bounds that rule out every panic. -/
def OpenPre (env : EnvH) (t : Model.TState) (c : KeccakClaim) (bsc : List Hole) (v : E) (live own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧ TrArg env (regs .x2) (regs .x11) t m ∧ TrLiveH env live own m (regs .x11) t ∧
    TrHomeH live (regs .x2) (regs .x11) m ∧
    SlotArg env (regs .x2) (regs .x10) (regs .x11) GenF.Layouts.ResultLayerOut.byteSize ∧
    KeccakClaimAtH m (regs .x14) c bsc ∧ (∀ b ∈ bsc, b ∈ live) ∧
    (regs .x14).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x14) GenF.Layouts.KeccakClaim.byteSize ∧
    Spec.Transcript.Apart (regs .x14) GenF.Layouts.KeccakClaim.byteSize (regs .x10)
      GenF.Layouts.ResultLayerOut.byteSize ∧
    Spec.Transcript.Apart (regs .x14) GenF.Layouts.KeccakClaim.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
    regs .x17 = (Model.limbs v).1 ∧ regs .x28 = (Model.limbs v).2 ∧
    (regs .x13).toNat ≤ 24 ∧ 4 ≤ (regs .x12).toNat ∧ (regs .x12).toNat - 4 ≤ c.point.length ∧
    tailOf c (regs .x12).toNat < 59 ∧ (regs .x16).toNat ≤ 2 ^ tailOf c (regs .x12).toNat ∧
    25 * ((regs .x15).toNat + (regs .x16).toNat) ≤ 2 ^ (shapeOf regs).slotBits ∧ c.weights.length ≤ 1600

/-- **`open`'s result, two-sided**: where `Model.openRust` has a value, the slot is `Ok` with a fresh `Vec<E>` of the
slot's challenges, the row's 64 `E`s at `+ 0x18`, the value at `+ 0x418`, and the transcript at its next state; where
it fails, the slot's first word is the niche and nothing is left allocated. -/
def OpenPost (env : EnvH) (t : Model.TState) (c : KeccakClaim) (v : E) (live _own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.openRust (shapeOf regs) c (regs .x15).toNat (regs .x16).toNat v).run t with
  | some ((slot, row, v'), t') =>
    m'.getMem (regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag ∧
      (∃ bufs, FreshH live live' bufs ∧ EVecAtH m' (regs .x10) (slot.map Model.limbs) bufs) ∧
      EListAtH m' (regs .x10 + 0x18#64) (row.map Model.limbs) ∧ EAtH m' (regs .x10 + 0x418#64) (Model.limbs v') ∧
      TranscriptAtH env m' (regs .x11) t' ∧ TrLiveH env live' [] m' (regs .x11) t'
  | none => m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag ∧ live' = live

/-- What it writes besides its stack and the heap's free and fresh blocks: the result slot, the transcript's sponge
and offsets (`TrOut`). -/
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

/-- **The total contract of `keccak::open`**, with `need` bytes of stack: from `OpenPre`, `OpenPost` at drift
`openD`, writing its stack, `OpenOut`, the allocator's static and the heap outside the blocks in use; it stops only
with `HeapStop` at `openP` (no `Room`). -/
def OpenC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c bsc v, ContractTH env p i need (OpenPre env t c bsc v) (OpenPost env t c v) OpenOut openP openD

end Rv64mc.ProofF.Keccak.Open
