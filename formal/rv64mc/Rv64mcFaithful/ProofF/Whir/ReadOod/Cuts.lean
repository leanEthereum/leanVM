/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.Cuts

  **The cut predicates of `read_ood`** (the map `campaign/faithful/maps/read_ood.md`, section 5), at the program
  counters where its parts (`Parts.lean`, R0 to R2) meet: the entry R0 (label 0), the samples loop's head R1 (72)
  and the samples done R2 (85). The executor's pc is twice the label. The returns (the grind's `Err` at 20, the `Ok`
  at 122, `next_scalar`'s `Err` at 127 and 139, all through the epilogue 21 to 31) and the stops have no cut: each
  part runs to `ReadOodC`'s return or stop.

  Each cut names the frame's words and the registers the next part reads (the map's section 4 lists the liveness
  pass), the ghost allocator with the samples' buffer (the function's one block, fresh) and the top's bound
  `τ + readOodP vars`, the transcript at the cut's Model state `t'`, the samples so far `zs`, and the rest of the
  Model's run from `t'` (`Rest`: `Model.readOodRust`'s run from the entry's state equals `restK`'s from `t'`) and of
  its panic (`PRest`: `readOodFail` at the entry iff `restFail` from `t'`).

  `fuzz_ro.py` (`contracts/readood_cuts.py`) checks the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `roOut`, `restK`, `restFail`, `Rest`, `PRest`, `Fr`, `Kp`, `BodyE`, `Buf`, `Hp`, `Tr`
  * `R0At`, `R1At`, `R2At`

  ## Main results

  * `grindCheck_nPending`, `sample_nPending`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Whir
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `read_ood`**: the entry's registers and memory and the contract's ghosts (the transcript's state
and its proof's blocks, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  t : Model.TState
  bs : List Hole
  live : List Hole
  τ : Nat

/-- **What `read_ood` may write besides its stack** (`ReadOodC`'s `Out`): the result slot and the transcript. -/
def roOut (regs : Reg → Word) (_ : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x60`. -/
def sp : Word := X.regs .x2 + 0xffffffffffffffa0#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- `vars`, the samples' count. -/
def vars : Nat := (X.regs .x12).toNat

/-- The entry's write set (`ReadOodC`'s). -/
def Wr : Word → Prop := HeapW X.env X.live [] roOut X.regs X.m

/-- The function's Model run from the entry's state. -/
def run : Option ((List E × E) × Model.TState) := (Model.readOodRust X.vars readOodBits).run X.t

end Ctx

/-! ## The Model -/

/-- **The run after the grind and `vars - n` samples `zs`**: the `n` samples left, the value, the pair. -/
def restK (n : Nat) (zs : List E) : Model.TM (List E × E) := do
  let ys ← Model.TM.samples n
  let v ← Model.TM.nextScalar
  pure (zs ++ ys, v)

/-- **`restK`'s panic**: the value's `next_scalar` at `absorb`'s assertion after the `n` samples left (which never
fail). -/
def restFail (n : Nat) (t' : Model.TState) : Prop :=
  ∃ z t₂, (Model.TM.samples n).run t' = some (z, t₂) ∧ nextScalarFail t₂

/-- **The rest of the run from `t'` is `k`**: the function's Model run from the entry's state is `k`'s from `t'`. -/
def Rest (X : Ctx) (k : Model.TM (List E × E)) (t' : Model.TState) : Prop := X.run = k.run t'

/-- **The panic from `t'` is `P`** (`BoolVerdict`'s side, WFcommon rule 18, kept apart from the `Ok` path): the call
panics (`readOodFail`) exactly where `P` holds of `t'`. -/
def PRest (X : Ctx) (P : Model.TState → Prop) (t' : Model.TState) : Prop := readOodFail X.vars X.t ↔ P t'

/-! ## The frame, the buffer, the heap, the transcript -/

/-- **The frame** after the prologue: `sp`, the nine saved registers, the four callee-saved registers the function
never saves (`s8` to `s11`, which no instruction writes and every callee keeps); the memory outside the entry's write
set kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x58) = X.regs .x1 ∧ M.getMem (X.at_ 0x50) = X.regs .x8 ∧
    M.getMem (X.at_ 0x48) = X.regs .x9 ∧ M.getMem (X.at_ 0x40) = X.regs .x18 ∧
    M.getMem (X.at_ 0x38) = X.regs .x19 ∧ M.getMem (X.at_ 0x30) = X.regs .x20 ∧
    M.getMem (X.at_ 0x28) = X.regs .x21 ∧ M.getMem (X.at_ 0x20) = X.regs .x22 ∧
    M.getMem (X.at_ 0x18) = X.regs .x23 ∧
    r .x24 = X.regs .x24 ∧ r .x25 = X.regs .x25 ∧ r .x26 = X.regs .x26 ∧ r .x27 = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The arguments' registers** (labels 10 to 12): the slot in `x8`, `vars` in `x9`, the transcript in `x18`. -/
def Kp (X : Ctx) (r : Reg → Word) : Prop :=
  r .x8 = X.regs .x10 ∧ r .x9 = X.regs .x12 ∧ r .x18 = X.regs .x11

/-- **A buffer of `cap` `E`s at `ptr`** owning `bs`, holding `zs` from its start. -/
def BodyE (M : MachineState) (cap : Nat) (ptr : Word) (zs : List E) (bs : List Hole) : Prop :=
  zs.length ≤ cap ∧ ptr.toNat + GenF.Layouts.E.byteSize * cap < 2 ^ 64 ∧
    BufH ptr (GenF.Layouts.E.byteSize * cap) bs ∧ EListAtH M ptr (zs.map Model.limbs)

/-- **The samples' buffer** (labels 42 to 61): capacity `vars` in `x20`, the pointer in `x19` (`8` for `vars = 0`),
owning `bP`, holding `zs`. -/
def Buf (X : Ctx) (r : Reg → Word) (M : MachineState) (bP : List Hole) (zs : List E) : Prop :=
  r .x20 = X.regs .x12 ∧ BodyE M X.vars (r .x19) zs bP

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The transcript at `t'`**, owning the entry's proof blocks, its proof where it was. -/
def Tr (X : Ctx) (M : MachineState) (t' : Model.TState) : Prop :=
  TranscriptAtH X.env M (X.regs .x11) t' X.bs ∧ proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)

/-! ## The queue at R1 and R2

`R1At` and `R2At` say the sponge's queue is empty: the grind's `some` state (`GrindCheckC`'s post) has it empty,
and each sample keeps it so. Their parts then close `absorb`'s full-queue arm (labels 101 to 104, 149) at 100. -/

/-- **A good grind leaves the queue empty.** -/
theorem grindCheck_nPending {t t₁ : Model.TState} (h : (Model.TM.grindCheck 15).run t = some ((), t₁)) :
    t₁.sponge.nPending = 0 := by
  simp only [Model.TM.grindCheck, StateT.run] at h
  simp only [show (15 : Nat) ≠ 0 by decide, ite_false] at h
  split at h
  · split at h
    · rename_i pow s hs
      split at h
      · cases h
        simp only [Model.SpongeRust.absorbNonce] at hs
        generalize t.sponge.absorb _ Model.dsPowNonceR = o at hs
        cases o with
        | none => cases hs
        | some r =>
          simp only [Option.bind_eq_bind, Option.bind_some] at hs
          injection hs with hs
          show s.nPending = 0
          rw [← (Prod.mk.inj hs).2]
          simp only [Model.SpongeRust.duplex]
      · cases h
    · cases h
  · cases h

/-- **A sample keeps an empty queue empty.** -/
theorem sample_nPending {r : Model.SpongeRust} (h : r.nPending = 0) : r.sample.2.nPending = 0 := by
  unfold Model.SpongeRust.sample
  split <;> simp [Model.SpongeRust.duplex, h]

/-! ## The cuts -/

/-- **R0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory. -/
def R0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧
    TranscSlotPre X.env X.live X.bs (X.regs .x2) (X.regs .x11) (X.regs .x10) GenF.Layouts.ResultVecEE.byteSize X.t
      X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **R1, the samples loop's head** (label 72) with `k < vars` samples `zs` drawn: the cursor `x21` past the next
sample's first limb (`ptr + 16 k + 8`), the samples left `x22 = vars - k`, the sponge's ground tag word in `x10`;
the buffer, the heap with it, the transcript at `t'` with its queue empty (`grindCheck_nPending`,
`sample_nPending`), the rest `restK (vars - k) zs` from `t'`. -/
def R1At (X : Ctx) (k : Nat) (zs : List E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ k < X.vars ∧ zs.length = k ∧
    r .x21 = r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧ r .x22 = BitVec.ofNat 64 (X.vars - k) ∧
    r .x10 = M.getMem (X.regs .x11) ∧
    ∃ bP, Buf X r M bP zs ∧ Hp X M bP (readOodP X.vars) ∧ Tr X M t' ∧ t'.sponge.nPending = 0 ∧
      Rest X (restK (X.vars - k) zs) t' ∧ PRest X (restFail (X.vars - k)) t'

/-- **R2, the samples done** (label 85, from the loop's exit at 71 or from `vars = 0` at 62): all `vars` samples
`zs` in the buffer, the heap with it, the transcript at `t'` with its queue empty, the rest `restK 0 zs` (the value)
from `t'`. -/
def R2At (X : Ctx) (zs : List E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ zs.length = X.vars ∧
    ∃ bP, Buf X r M bP zs ∧ Hp X M bP (readOodP X.vars) ∧ Tr X M t' ∧ t'.sponge.nPending = 0 ∧
      Rest X (restK 0 zs) t' ∧ PRest X (restFail 0) t'

end Rv64mc.ProofF.Whir.ReadOod
