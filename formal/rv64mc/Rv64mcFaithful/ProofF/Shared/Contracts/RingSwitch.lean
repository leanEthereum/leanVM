/-
  Rv64mcFaithful.ProofF.Shared.Contracts.RingSwitch

  **`ring_switch`'s contract** (`waves.md` 3.1 wave T5, `RingSwitchC`, owned by track T; consumed by `walk`).

  `verifier::ring_switch::ring_switch(point: Vec<E>, s: &[E], transcript: &mut Transcript) -> Result<(E, RingWeight),
  VerifierError>` takes the result's slot (`sret`, 64 bytes, `GenF.Layouts.ResultERingWeight`) in `a0`, the point's
  `Vec` header (moved in, passed by reference to the caller's copy) in `a1`, `s`'s pointer and length in `a2`, `a3`
  and the transcript in `a4`. It is `Model.ringSwitchRust` (`ring_coefficients`, `ring_target`, `ring_psi` and
  `samples` inlined; `frobenius_8`, `poly_eval` and three `clmul`s called from the target's loop): `grind_check(13)`,
  sixteen samples split at eight (`f`, `g`), the coefficients and the target. It is `alloc`: the challenges (16 `E`s),
  the coefficients (`Vec::with_capacity(64)`), the powers (`g.to_vec()`) and the images (`|s|` `E`s, none for an empty
  `s`) are allocated; the coefficients' buffer is new and live on return (inside the `RingWeight`), the others are
  freed. The point is consumed: on `Ok` its buffer moves into the `RingWeight`, on `Err` it is freed (`own` is the
  point's blocks).

  **Its panics.** `grind_check`'s `absorb` assertion (`grindFail 13`), its only transcript call that can panic
  (`Transcript::sample` cannot); there, and only there, the Model is `none` and the call stops with `a0 = 2`. Where
  the Model is `none` otherwise (the stream exhausted, the nonce's proof of work short), the call returns an `Err`.
  An allocation fails only without `Room` for `ringSwitchP`. The coefficients' `extend` never grows (eight elements
  per row into a capacity of 64), so `do_reserve` is never reached.

  ## Main definitions

  * `ringSwitchP`, `ringSwitchD`, `RingSwitchPre`, `RingSwitchPost`, `RingSwitchOut`, `RingSwitchC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Merkle
import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime
import Rv64mc.Model.RingSwitch

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters (E)

/-- **`ring_switch`'s peak** for `n` elements of `s`: the challenges (16 `E`s), the coefficients (64), the powers (8)
and the images (`n`, none for `n = 0`); every block it allocates, `alignSize`-charged. -/
def ringSwitchP (n : Nat) : Nat :=
  alignSize (GenF.Layouts.E.byteSize * 16) + alignSize (GenF.Layouts.E.byteSize * 64) +
    alignSize (GenF.Layouts.E.byteSize * 8) + allocP (GenF.Layouts.E.byteSize * n)

/-- **`ring_switch`'s drift**: the coefficients' buffer, allocated while the challenges' is in use, so it ends at
most that far above the entry's top. -/
def ringSwitchD : Nat := alignSize (GenF.Layouts.E.byteSize * 16) + alignSize (GenF.Layouts.E.byteSize * 64)

/-- **`ring_switch`'s precondition**, for the transcript `t` owning `bs` through its proof, the point `point` whose
`Vec` owns `bp`, and `s`; each conjunct's reason (the capture's one call site is `walk`'s, which passes the slot,
the point's header and the transcript on its stack, the point's buffer and `s` in heap blocks):
* `own = bp`, `bp.Nodup`, `bp` in use: the point is moved in, its buffer freed on `Err` (`deallocate` needs it in
  use) and kept on `Ok`.
* `TranscSlotPre`: the transcript and its proof read and written by `grind_check` and the sixteen samples, across
  the challenges' allocation; the slot (64 bytes) written on `Err` before the header is read again, and on `Ok` last.
* the point's header at `a1` (`EVecAtH`): 8-aligned and readable (`ReadOk`; three doubleword loads, on `Err` at
  labels 27 and 32, on `Ok` at 2433 after every allocation and free, hence `OffFree`), apart from the slot (the
  `Err` path stores the slot's tag before it reads the header's pointer) and from the transcript (written before).
* the point's buffer `bp`: not a proof block (it is freed on `Err`, the proof keeps its blocks), apart from the slot
  and the transcript, both written while the post restates the point's elements.
* `a3 = |s|`, `InputOk` and alignment of `s`: its elements are read by doubleword loads in the images' loop, after
  the transcript's writes and four allocations; an empty `s` asks nothing of its pointer. -/
def RingSwitchPre (env : EnvH) (t : Model.TState) (bs : List Hole) (point s : List E) (bp : List Hole)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = bp ∧ bp.Nodup ∧ (∀ b ∈ bp, b ∈ live) ∧
    TranscSlotPre env live bs (regs .x2) (regs .x14) (regs .x10) GenF.Layouts.ResultERingWeight.byteSize t m ∧
    EVecAtH m (regs .x11) (point.map Model.limbs) bp ∧ (regs .x11).toNat % 8 = 0 ∧
    ReadOk env (regs .x2) (regs .x11) GenF.Layouts.Vec.byteSize ∧
    OffFree env live (regs .x11) GenF.Layouts.Vec.byteSize ∧
    Apart (regs .x11) GenF.Layouts.Vec.byteSize (regs .x10) GenF.Layouts.ResultERingWeight.byteSize ∧
    Apart (regs .x11) GenF.Layouts.Vec.byteSize (regs .x14) GenF.Layouts.Transcript.byteSize ∧
    (∀ b ∈ bp, b ∉ bs ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultERingWeight.byteSize ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (regs .x14) GenF.Layouts.Transcript.byteSize) ∧
    regs .x13 = BitVec.ofNat 64 s.length ∧
    InputOk env live (regs .x2) (regs .x14) (regs .x12) (GenF.Layouts.E.byteSize * s.length) ∧
    (s = [] ∨ (regs .x12).toNat % 8 = 0) ∧ EListAtH m (regs .x12) (s.map Model.limbs)

/-- The result's `RingWeight` field, at `slot + 16`. -/
abbrev rwOff : Nat := GenF.Layouts.ResultERingWeight.Ok.f0 + GenF.Layouts.ERingWeight.f1

/-- **`ring_switch`'s result, two-sided**: where `Model.ringSwitchRust point s` gives `((target, w), t')`, the slot is
`Ok` (its tag word not the niche) with the target's limbs at `0` and the `RingWeight` at `16` (`RingWeightAtH`): the
point's `Vec` owning the entry's `bp` and the coefficients' `Vec` (capacity `64`) owning `bc`, new and in use (the
live set a permutation of `bc` and the entry's); the transcript at `t'` owning the same `bs`, its proof where it was.
Where it fails without a panic: the niche, its payload naming a `VerifierError` variant (`ErrWordOk`), the point's
blocks freed (the live set the entry's without them), and no panic. -/
def RingSwitchPost (env : EnvH) (t : Model.TState) (bs : List Hole) (point s : List E) (bp : List Hole)
    (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.ringSwitchRust point s).run t with
  | some ((target, w), t') =>
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.tagOffset) ≠
        BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.Err.tag ∧
      EAtH m' (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.ResultERingWeight.Ok.f0 + GenF.Layouts.ERingWeight.f0))
        (Model.limbs target) ∧
      (∃ bc, live'.Perm (bc ++ live) ∧ (∀ b ∈ bc, b ∉ live) ∧
        RingWeightAtH m' (regs .x10 + BitVec.ofNat 64 rwOff) (w.point.map Model.limbs)
          (w.coefficients.map Model.limbs) bp bc ∧
        m'.getMem (regs .x10 + BitVec.ofNat 64 (rwOff + GenF.Layouts.RingWeight.coefficients + GenF.Layouts.Vec.cap))
          = BitVec.ofNat 64 64) ∧
      TranscriptAtH env m' (regs .x14) t' bs ∧ proofAddr m' (regs .x14) = proofAddr m (regs .x14)
  | none =>
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.tagOffset) =
        BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.Err.tag ∧
      ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.Err.f0) ∧
      live'.Perm (live.diff bp) ∧ (∀ b ∈ bp, b ∉ live') ∧ ¬ grindFail 13 t

/-- What it writes besides its stack, the allocator's static and the heap outside the blocks in use it does not own:
the result's slot and the transcript. -/
def RingSwitchOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultERingWeight.byteSize) ∨
    ((regs .x14).toNat ≤ a.toNat ∧ a.toNat < (regs .x14).toNat + GenF.Layouts.Transcript.byteSize)

/-- **The total contract of `ring_switch`** (`Model.ringSwitchRust`; legacy `Spec/Whir/RingSwitch.lean`,
`RingSwitchR.lean` and the pilot's `RsSpec`, re-stated over `EnvH`, T's transcript and the heap), with `need` bytes
of stack, in T's exact-stop shape: from `RingSwitchPre`, `RingSwitchPost` at drift `ringSwitchD`, writing its stack,
`RingSwitchOut`, the allocator's static and the heap outside the blocks in use it does not own; it stops (`a0 = 2`)
only without `Room` for `ringSwitchP |s|` or at `grind_check`'s panic (`grindFail 13`). The owner's theorem:
`RingSwitch2.total_image : RingSwitchC env (liftProg GenF.fns) GenF.Idx.Verifier.RingSwitch.RingSwitch need` for
every `need` at least `GenF.Needs.Verifier.RingSwitch.RingSwitch`. -/
def RingSwitchC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (point s : List E) (bp : List Hole), ContractXTH env p i need
    (RingSwitchPre env t bs point s bp) (RingSwitchPost env t bs point s bp) RingSwitchOut
    (fun regs _ => ringSwitchP (regs .x13).toNat) (fun _ _ => ringSwitchD)
    (fun _ _ _ _ _ => grindFail 13 t)

end Rv64mc.ProofF.Shared
