/-
  Rv64mcFaithful.ProofF.RingSwitch.Defs

  The total contract of `verifier::ring_switch::ring_switch` on the faithful image
  (`Rv64mc.GenF.Verifier.RingSwitch.RingSwitch`, with `samples`, `ring_coefficients` and `ring_target` inlined), over
  `EnvH`, and the contracts of its callees it takes as hypotheses.

  **The arguments** (`ring_switch(point: Vec<E>, s: &[E], transcript: &mut Transcript)`): `a0` the result's slot
  (64 bytes, `Err` the niche `-1` at `16`), `a1` the point's header (`cap`, `ptr`, `len`), `a2`, `a3` the slice `s`,
  `a4` the transcript. At the only call site (`verifier::walk`) the slot, the header and the transcript are words of
  the caller's frame, so the contract asks that they lie on the stack at or above the entry `sp`.

  **The transcript** is abstract: a predicate `Tr T m` that the transcript at `T` is well formed, which reads only its
  own words past the first three (the pending challenge, which `ring_switch`'s inlined `next_scalar` reads and writes)
  and the input below the heap: `TrLocal`. `grind_check` and `duplex` keep it.

  **The heap** is in `ContractTH`'s shape (`CoreH/Contract.lean`) with the precondition reading `own`: the point's
  buffer is owned (moved in; freed on `Err`), the drift is `rsD` (the challenges' 256 bytes and the coefficients' 1024
  bytes: both may be live together when the coefficients are allocated), and the stop is any abort (`a0 = 2`):
  `grind_check` may abort, and an allocation failure halts.

  ## Main definitions

  * `trSize`, `TrLocal`, `TrPlaced`, `TrOut`, `VecBlk`, `RsPre`, `RsPost`, `RsOut`, `rsD`, `RsSpec`
  * callee hypotheses: `GrindH`, `DuplexH`, `DeallocH`, `HaltH`

  ## Main results

  * `deallocH_of_specTC`: `DeallocH` from `deallocate`'s corrected contract `DeallocSpecTC`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.GenF.Link.Verifier.RingSwitch

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- The transcript's bytes: the pending challenge, the sponge, the proof's address and the stream's offset. -/
def trSize : Nat := 344

/-- **The transcript's representation is local**: it reads only its own words past the pending challenge (its
first 24 bytes) and the words below the heap outside the allocator's static (the input, where the proof is). -/
def TrLocal (env : EnvH) (Tr : Word → MachineState → Prop) : Prop :=
  ∀ T m m', Tr T m →
    (∀ a : Word, (T.toNat + 24 ≤ a.toNat ∧ a.toNat < T.toNat + trSize) ∨ (a.toNat < env.alloc.bottom ∧
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize)) → m'.getMem a = m.getMem a) →
    Tr T m'

/-- The transcript at `T` on the stack at or above `sp`, 8-aligned. -/
def TrPlaced (T sp : Word) : Prop :=
  sp.toNat ≤ T.toNat ∧ T.toNat + trSize ≤ 0xc0000000 ∧ T.toNat % 8 = 0

/-- The transcript's bytes. -/
def TrOut (T : Word) (a : Word) : Prop := T.toNat ≤ a.toNat ∧ a.toNat < T.toNat + trSize

/-- Two byte ranges apart. -/
def Apart (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a

/-! ## Callees -/

/-- **`grind_check`**: from a transcript, it keeps it, writing its stack and the transcript, or aborts. -/
def GrindH (env : EnvH) (Tr : Word → MachineState → Prop) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun r m => Tr (r .x10) m ∧ TrPlaced (r .x10) (r .x2)) (fun r _ _ m' => Tr (r .x10) m')
    (fun r _ => StackW env (r .x2) (TrOut (r .x10))) (Stop := fun _ _ r' _ => r' .x10 = 2)

/-- **`Sponge::duplex`**: from a transcript (its sponge at its address), it keeps it, writing its stack and the
transcript. -/
def DuplexH (env : EnvH) (Tr : Word → MachineState → Prop) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun r m => Tr (r .x10) m ∧ TrPlaced (r .x10) (r .x2)) (fun r _ _ m' => Tr (r .x10) m')
    (fun r _ => StackW env (r .x2) (TrOut (r .x10)))

/-- `deallocate`'s precondition over the ghost hole list `l` and the blocks `keep`: `self` the allocator's
`HoleList`, the layout's alignment dividing 8, and the allocator in memory with `l` its hole list and the freed
block in use, `keep` the other blocks in use. -/
def DeallocPre (env : EnvH) (l : HoleList) (keep : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat = env.alloc.heap + 8 ∧ (regs .x12).toNat ∣ 8 ∧
    ∃ h live, h.list = l ∧ AllocAt env.alloc m h live ∧ Alloc.Hyps.freed regs ∈ live ∧
      keep = live.erase (Alloc.Hyps.freed regs)

/-- `deallocate`'s postcondition: the model's result's headers in memory, `a1` the aligned size. -/
def DeallocPost (l : HoleList) (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ∃ l', l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = some l' ∧
    HolesAt (memNat m') 0 8 ((regs .x10).toNat + 8) l'.holes ∧ (r' .x11).toNat = alignSize (regs .x13).toNat

/-- `deallocate`'s write set: its stack, `self`'s `first.next` word, and the heap's words outside the blocks `keep`
(the blocks in use other than the one freed). -/
def DeallocW (env : EnvH) (keep : List Hole) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  StackW env (regs .x2) (fun a => a.toNat = (regs .x10).toNat + 8) a ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ keep, ¬ b.Mem a.toNat)

/-- **`HoleList::deallocate`**, over the ghost hole list `l` and the blocks `keep` it must not touch: the model's
step, or a panic (`a0 = 2`) only where the model fails. It follows from `deallocate`'s contract on the image's
allocator (`deallocH_of_specTC`). -/
def DeallocH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l keep, HoldsTH env p i need (DeallocPre env l keep) (DeallocPost l) (DeallocW env keep)
    (Stop := fun regs _ r' _ => r' .x10 = 2 ∧ l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = none)

/-- **`DeallocH` from `deallocate`'s corrected contract** on the image's allocator: `AllocAt` with the freed block in
use gives `DeallocPreC` (`deallocPreC_of_allocAt`), and every heap word the contract writes is in a hole of the
model's result, apart from the other blocks in use (`deallocate_canon`, `deallocate_free`). -/
theorem deallocH_of_specTC {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (hae : env.alloc = AllocEnv.image)
    (hD : Alloc.Deallocate.DeallocSpecTC env p i need) : DeallocH env p i need := by
  intro l keep
  refine Alloc.Hyps.HoldsTH.of_forall (X := Unit) (fun _ => hD l) fun _ regs m _ hP => ?_
  obtain ⟨h10, h12, h, live, rfl, hat, hb, rfl⟩ := hP
  have hc := hat.1.2.2.1
  obtain ⟨l', hd, hc', hbot, htop⟩ := deallocate_canon h.list live _ hc hb
  have hfr := deallocate_free h.list l' live _ hc hb hd
  simp only [Alloc.Hyps.freed] at hd
  have hpre := Alloc.Deallocate.deallocPreC_of_allocAt hae hat hb h10 rfl rfl h12
  have key : ∀ x, Free l'.holes x → env.alloc.bottom ≤ x ∧ x < env.alloc.top ∧
      ∀ c ∈ live.erase (Alloc.Hyps.freed regs), ¬ c.Mem x := fun x ⟨g, hg, hm⟩ => by
    have hk := hc'.hole g hg
    have := hat.1.1
    have := hat.1.2.1
    simp only [Hole.Mem, Hole.stop] at hm hk
    exact ⟨by omega, by omega, fun c hcm => (hc'.hole_live hg hcm).not_mem (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  refine ⟨(), hpre, fun r' m' hq => ?_, fun a ha => ?_, fun r' m' hs => hs⟩
  · simp only [Alloc.Hyps.DeallocPost, hd] at hq
    exact ⟨l', hd, hq.1, hq.2.2⟩
  · obtain ⟨-, -, -, -, -, -, -, h32, -⟩ := hpre.1
    have hsl := env.stat_le_stack
    have hlt := env.stackLimit.isLt
    simp only [Alloc.Hyps.DeallocW, hd, Option.some.injEq, exists_eq_left'] at ha
    rcases ha with ha | ha | ⟨g, hg, hm⟩ | hm | ⟨g, hg, hm⟩
    · exact .inl (.inl ha)
    · subst ha
      exact .inl (.inr (show (regs .x10 + 8).toNat = _ by
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega))
    · exact .inr (key _ ((hfr _).2 (.inl ⟨g, hg, hm⟩)))
    · exact .inr (key _ ((hfr _).2 (.inr hm)))
    · exact .inr (key _ ⟨g, hg, hm⟩)

/-- info: 'Rv64mc.ProofF.RingSwitch.deallocH_of_specTC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deallocH_of_specTC

/-- **`halt`**: it never returns, and ends the run with `a0 = 2`. -/
def HaltH (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  HoldsTH env p i 0 (fun _ _ => True) (fun _ _ _ _ => False) (fun _ _ _ => False)
    (Stop := fun _ _ r' _ => r' .x10 = 2)

/-! ## The contract -/

/-- A vector's buffer of `cap` elements of 16 bytes at `ptr`: none, or a block of `bs`. -/
def VecBlk (bs : List Hole) (cap ptr : Nat) : Prop := cap = 0 ∨ (⟨ptr, alignSize (16 * cap)⟩ : Hole) ∈ bs

/-- **The precondition**, over the owned blocks `own`: the slot, the point's header and the transcript on the stack
at or above `sp`, 8-aligned and pairwise apart; the transcript well formed; the point's buffer owned, below `2^63`
bytes; `s` none, or in the input and heap window or on the stack, 8-aligned. -/
def RsPre (env : EnvH) (Tr : Word → MachineState → Prop) (own : List Hole) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 64 ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 ∧
    (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 24 ≤ 0xc0000000 ∧ (regs .x11).toNat % 8 = 0 ∧
    Apart (regs .x10).toNat 64 (regs .x14).toNat trSize ∧ Apart (regs .x11).toNat 24 (regs .x14).toNat trSize ∧
    Apart (regs .x10).toNat 64 (regs .x11).toNat 24 ∧
    TrPlaced (regs .x14) (regs .x2) ∧ Tr (regs .x14) m ∧
    VecBlk own (memNat m (regs .x11).toNat) (memNat m ((regs .x11).toNat + 8)) ∧
    16 * memNat m (regs .x11).toNat < 2 ^ 63 ∧
    ((regs .x13).toNat = 0 ∨ (regs .x12).toNat % 8 = 0 ∧ 16 * (regs .x13).toNat < 2 ^ 63 ∧
      ((0x10000000 ≤ (regs .x12).toNat ∧ (regs .x12).toNat + 16 * (regs .x13).toNat ≤ env.alloc.top) ∨
        (env.stackLimit.toNat ≤ (regs .x12).toNat ∧ (regs .x12).toNat + 16 * (regs .x13).toNat ≤ 0xc0000000)))

/-- **The postcondition**, of the live set `live'` on return: the transcript well formed, and on `Ok` the result's
two vectors' buffers (at `16` and `40`) in use and each fresh or owned. -/
def RsPost (Tr : Word → MachineState → Prop) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  Tr (regs .x14) m' ∧
    (memNat m' ((regs .x10).toNat + 16) ≠ 2 ^ 64 - 1 →
      ∀ o ∈ [16, 40], VecBlk live' (memNat m' ((regs .x10).toNat + o)) (memNat m' ((regs .x10).toNat + o + 8)) ∧
        ∀ b : Hole, b = ⟨memNat m' ((regs .x10).toNat + o + 8), alignSize (16 * memNat m' ((regs .x10).toNat + o))⟩ →
          memNat m' ((regs .x10).toNat + o) ≠ 0 → b ∈ own ∨ b ∉ live)

/-- What it writes besides its stack, the allocator and the heap: the slot and the transcript. -/
def RsOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64) ∨ TrOut (regs .x14) a

/-- The drift: the challenges' 256 bytes and the coefficients' 1024. -/
def rsD : Nat := 1280

/-- **The total contract of `ring_switch`**: `ContractTH`'s shape, the precondition reading `own`, stopping only with
`a0 = 2`. -/
def RsSpec (env : EnvH) (Tr : Word → MachineState → Prop) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => RsPre env Tr own regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m r' m' => HeapPost env.alloc live own τ rsD (RsPost Tr live own τ regs m r' m') m')
    (HeapW env live own RsOut) (Stop := fun _ _ r' _ => r' .x10 = 2)

end Rv64mc.ProofF.RingSwitch
