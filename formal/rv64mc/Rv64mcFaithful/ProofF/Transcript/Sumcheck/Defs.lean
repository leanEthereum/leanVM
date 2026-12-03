/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Defs

  **The cut predicates of `sumcheck` on the faithful image** (`GenF.Idx.Verifier.Transcript.Sumcheck`, template
  `Rv64mc/GenF/Tmpl/Verifier/Transcript/Sumcheck.lean`, 542 instructions, 6 back-edges, entry `0x80012b44`), for
  track T: the frame every cut keeps and the predicates at the labels where the parts meet. The contract is
  `Shared/Contracts/Sumcheck.lean`'s `SumcheckC` (`sumcheckC_iff` restates it over `Pre`, `Spec`, `Out` by name); the
  map is `campaign/faithful/maps/sumcheck.md`. Label `N` is the template's `Llabel N`, the executor's pc `2 N`, the
  image's address `0x80012b44 + 4 N`.

  ## Arguments and frame

  `a0` the result's slot (40 bytes, `ResultVecEE`), `a1` the transcript, `a2`, `a3` the claim's limbs, `a4` `count`,
  `a5`, `a6` the equalities' pointer and length `n` (24 bytes each, `OptionE`). The frame is `0x150` bytes; `ra`,
  `s0`, `s1`, `s2` to `s11` are saved at `0x148` down to `0xe8`. Its words (labels where written): `0x0` the slot
  (16); `0x8`, `0x10`, `0x18`, `0x20` the 32-bit popcount masks `0x01010101`, `0x0f0f0f0f`, `0x33333333`,
  `0x55555555` of `grinding_bits`' leading-zero count (55 to 64); `0x28` `count - 2` (49); `0x30`, `0x38` the hole
  list's and the allocator's addresses (65, 66); `0x40` the head's buffer (99, `Some` only); `0x48`, `0x50` `s11`,
  `s10` spilled (75, 77, `Some` only); `0x58` the equalities' end (46); `0x60`, `0x90` the point's buffer (42, 43;
  465 after a grow); `0x68` `count - 1` (67); `0x70` the round's tag (73); `0x78`, `0x80` the claim (15, 14, then
  443, 444); `0x88` the point's capacity `n` (41), `0x98` its length (44, 438); `0xa0 .. 0xb0` the round polynomial
  (`concat`'s slot, 182, 307); `0xb8 .. 0xe0` the slot of `allocate_first_fit` and of `next_scalars`, then
  `concat`'s two headers (173 to 178, 298 to 303).

  ## Cuts and parts

  The cuts, each a predicate of the registers `r` and memory `M` at its label:

  * `Rd k` (label 72, `k < n`): round `k`'s head; the first `k` rounds done (`Acc`), the claim at `0x78`;
  * `Gd k` (label 333): round `k`'s polynomial built (`Msg`), at `0xa0`, the head and the tail freed, the grind's
    numerator `count - 1 + [eq]` in `a4`;
  * `Gd0 k` (label 212): as `Gd k`, the numerator below `2` (no grind);
  * `Smp k` (label 415): the grind passed, `Model.TM.sumcheckRoundPoly` done, the polynomial at `0xa0`;
  * `Er` (label 497): the Model failed (not at a panic), the round's buffers freed, the exact code in `s7`;
  * `Ret` (label 513, the epilogue): the slot written, `SumcheckC`'s heap post in memory and, on `Err`, the niche
    and the exact code (`code`: `StreamExhausted` or `GrindingNonce`) (both the `Ok` and every `Err` exit meet here,
    so the epilogue is proved once).

  The parts (from, to; the labels; the calls):

  1. `entry`: the entry to `Rd 0` or `Ret` (no round); 0 to 68, 467 to 482, 535, 536; `allocate_first_fit`,
     `halt`.
  2. `some`: `Rd k` (`eqs[k]` a `Some`) to `Gd k`, `Er` or the stop; 72 to 211, 535, 536; `next_scalars`,
     `allocate_first_fit`, three `clmul`, `concat`, two `deallocate`, `halt`.
  3. `none`: `Rd k` (`eqs[k]` a `None`) to `Gd k`, `Gd0 k`, `Er` or the stop; 72 to 74, 218 to 332, 496, 528 to 541;
     `duplex`, `next_scalars`, `allocate_first_fit`, `concat`, two `deallocate`, `panic_fmt`, `halt`,
     `panic_bounds_check`.
  4. `grind`: `Gd k` or `Gd0 k` to `Smp k`, `Er` or the stop; 212 to 217, 333 to 414, 483 to 495; `grind_check`
     (at 215 or 413), `deallocate`.
  5. `push`: `Smp k` to `Rd (k + 1)` or `Ret`; 415 to 466, 69 to 71, 471 to 482; `duplex`, `poly_eval`,
     `deallocate`, `grow_one` (never reached: the capacity is `n`).
  6. `err`: `Er` to `Ret`; 497 to 512; `deallocate`.
  7. `exit`: `Ret` to the return (the contract's post); 513 to 527; none.

  ## Dead on purpose (WFcommon rule 17)

  `campaign/faithful/contract-fuzz/liveness.py` over the template at every cut label, with `--exact-args`, an
  `--arity` per callee, the saves `0xe8 .. 0x150` and the result slots of `allocate_first_fit`, `next_scalars` and
  `concat` (`contract-fuzz/liveness_sumcheck.log`, `liveness_sumcheck.dead`), reports, beyond what each cut names,
  only these:

  * `s9` at 72, 212, 333 and 497: stored at `sret + 16` on an `Err` exit (502), the `VerifierError`'s payload word,
    which no variant the code stores here (`StreamExhausted`, `GrindingNonce`) has; `SumcheckC` and `Ret` state the
    niche and the code only.
  * `a0`, `a1` at 513: the return's conservative result registers; `sumcheck` returns through the slot.

  Read through pointers and stated by `Fr`'s `Pre` and `FrameW`, `Eqs` and `Tr`: the equalities, the transcript and
  its proof's blocks; by `Pt` and `Poly`: the point's and the polynomial's elements.

  ## Main definitions

  * `Out`, `Pre`, `Spec`, `Ctx`, `Ctx.Ok`, `LinkOk`
  * `grindCode`, `roundCode`, `sumcheckCode`
  * `Fr`, `Eqs`, `Fx`, `Rg`, `Acc`, `Pt`, `Tr`, `Hp`, `HpP`, `Msg`, `Poly`, `Loop`, `Post`, `ErrSlot`
  * `Rd`, `Gd`, `Gd0`, `Smp`, `Er`, `Ret`

  ## Main results

  * `sumcheckC_iff`, `offsets`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mc.GenF.Needs
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Sumcheck

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters (E)

/-! ## `SumcheckC` by name -/

/-- `SumcheckC`'s write set beyond the heap's: the slot's 40 bytes and the transcript's 360. -/
abbrev Out : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a =>
    ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

/-- `SumcheckC`'s precondition. -/
abbrev Pre (env : EnvH) (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E)) :
    List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop :=
  fun live own _ regs m => own = [] ∧
    TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize t m ∧
    regs .x12 = (Model.limbs claim).1 ∧ regs .x13 = (Model.limbs claim).2 ∧ 2 ≤ (regs .x14).toNat ∧
    regs .x16 = BitVec.ofNat 64 eqs.length ∧
    InputOk env live (regs .x2) (regs .x11) (regs .x15) (GenF.Layouts.OptionE.byteSize * eqs.length) ∧
    (eqs = [] ∨ (regs .x15).toNat % 8 = 0) ∧
    ∀ k (h : k < eqs.length),
      OptEAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k)) (eqs[k].map Model.limbs)

/-- `SumcheckC`'s postcondition on the live set `live'` (its unused arguments dropped). -/
abbrev Spec (env : EnvH) (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E))
    (live : List Hole) (regs : Reg → Word) (m m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.TM.sumcheck claim (regs .x14).toNat eqs).run t with
  | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
      EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
      TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧ ¬ sumcheckFail (regs .x14).toNat eqs ([], claim) t

/-- **`SumcheckC` is `ContractXTH` over `Pre`, `Spec` and `Out`**, by definition. -/
theorem sumcheckC_iff {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} :
    SumcheckC env p i need ↔ ∀ (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E)),
      ContractXTH env p i need (Pre env t bs claim eqs)
        (fun live _ _ regs m _ m' live' => Spec env t bs claim eqs live regs m m' live') Out
        (fun regs _ => sumcheckP (regs .x14).toNat (regs .x16).toNat)
        (fun regs _ => allocP (GenF.Layouts.E.byteSize * (regs .x16).toNat))
        (fun _ _ _ regs _ => sumcheckFail (regs .x14).toNat eqs ([], claim) t) :=
  Iff.rfl

/-- **The literals the cuts use, against `GenF.Layouts`**: the frame's size (`0xfffffffffffffeb0` is `-0x150`), an
`Option<E>`'s size and its value's offset, an `E`'s size, the slot's tag offset, its error's offset and its claim's
offset, the transcript's sponge, proof and stream offset, the sponge's ground, pending slots and their count, the
proof's stream, the two codes the code stores, `grind_check`'s `Ok` tag. -/
theorem offsets :
    0xfffffffffffffeb0#64 = -(0x150#64) ∧ 24 = GenF.Layouts.OptionE.byteSize ∧
      8 = GenF.Layouts.OptionE.Some.f0 ∧ 16 = GenF.Layouts.E.byteSize ∧
      0 = GenF.Layouts.ResultVecEE.tagOffset ∧ 8 = GenF.Layouts.ResultVecEE.Err.f0 ∧
      0 = GenF.Layouts.VecEE.f0 ∧ 24 = GenF.Layouts.VecEE.f1 ∧ 0 = GenF.Layouts.Transcript.sponge ∧
      328 = GenF.Layouts.Transcript.proof ∧ 336 = GenF.Layouts.Transcript.stream_offset ∧
      0 = GenF.Layouts.Sponge.ground ∧ 224 = GenF.Layouts.Sponge.pending ∧ 320 = GenF.Layouts.Sponge.n_pending ∧
      0 = GenF.Layouts.Proof.stream ∧ [2, 3] = [GenF.Layouts.VerifierError.StreamExhausted.tag,
        GenF.Layouts.VerifierError.GrindingNonce.tag] ∧
      0xffffffffffffffff = GenF.Layouts.ResultUnit.Ok.tag ∧ 0xffffffffffffffff = GenF.Layouts.ResultVecEE.Err.tag ∧
      0xffffffffffffffff = GenF.Layouts.ResultVecE.Err.tag := by
  decide

/-! ## The error the code stores -/

/-- **`grind_check`'s error where it fails without a panic**: `StreamExhausted` (`self.next()?`, no nonce left), else
`GrindingNonce` (the proof of work short). -/
def grindCode (t : Model.TState) : Nat :=
  if (t.proof.stream[t.streamOffset]?).isSome then GenF.Layouts.VerifierError.GrindingNonce.tag
  else GenF.Layouts.VerifierError.StreamExhausted.tag

/-- **A round's error where it fails without a panic** (`Model.TM.sumcheckRoundPoly`'s steps in order):
`next_scalar` (no equality) and `next_scalars` fail only with `StreamExhausted`, the grind with `grindCode`. -/
def roundCode (count : Nat) : Option E → Model.TState → Nat
  | none, t => match Model.TM.nextScalar.run t with
    | some (_, t₁) => match (Model.TM.nextScalars (Model.usizeSub count 2)).run t₁ with
      | some (_, t₂) => grindCode t₂
      | none => GenF.Layouts.VerifierError.StreamExhausted.tag
    | none => GenF.Layouts.VerifierError.StreamExhausted.tag
  | some _, t => match (Model.TM.nextScalars (Model.usizeSub count 1)).run t with
    | some (_, t₁) => grindCode t₁
    | none => GenF.Layouts.VerifierError.StreamExhausted.tag

/-- **`sumcheck`'s error where it fails without a panic**: the first failing round's (`roundCode`), every round
before it succeeding (`Model.TM.sumcheck`'s fold, from the accumulator `acc`). -/
def sumcheckCode (count : Nat) : List (Option E) → List E × E → Model.TState → Nat
  | [], _, _ => GenF.Layouts.VerifierError.StreamExhausted.tag
  | e :: es, acc, t => match (Model.TM.sumcheckRound count acc e).run t with
    | some (acc', t') => sumcheckCode count es acc' t'
    | none => roundCode count e t

/-! ## One call -/

/-- **One call of `sumcheck`**: the entry's registers and memory, its stack top, and the contract's ghosts (the
transcript's state and its proof's blocks, the claim, the equalities, the blocks in use, the top bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  top : Word
  t : Model.TState
  bs : List Hole
  claim : E
  eqs : List (Option E)
  live : List Hole
  τ : Nat

/-- The allocator's static (`d_ALLOCATOR`), held in `s6` and at `0x38`; its hole list is at `allocA + 8`. -/
def allocA : Word := 0xa0002008#64

namespace Ctx

variable (X : Ctx)

/-- The frame's base: `top - 0x150`. -/
def sp : Word := X.top + 0xfffffffffffffeb0#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The entry's write set (the contract's `HeapW`, owning nothing). -/
def Wr : Word → Prop := HeapW X.env X.live [] Out X.regs X.m

/-- `count`. -/
def count : Nat := (X.regs .x14).toNat

/-- The number of rounds, the equalities' length. -/
def n : Nat := X.eqs.length

/-- Equality `k` (`None` past the end). -/
def e (k : Nat) : Option E := X.eqs.getD k none

/-- Equality `k`'s address. -/
def eqAt (k : Nat) : Word := X.regs .x15 + BitVec.ofNat 64 (24 * k)

/-- Round `k`'s tag: `1` for a `Some`, `0` for a `None`. -/
def tag (k : Nat) : Nat := if (X.e k).isSome then 1 else 0

/-- Round `k`'s grind numerator, `count - 1 + [eq]` in `usize` (labels 208, 209 and 329, 330). -/
def numer (k : Nat) : Nat := Model.usizeAdd (Model.usizeSub X.count 1) (X.tag k)

/-- The point's buffer at `Q`: `n` elements. -/
def pb (Q : Word) : Hole := ⟨Q.toNat, alignSize (GenF.Layouts.E.byteSize * X.n)⟩

/-- `SumcheckC`'s drift: the point's buffer. -/
def D : Nat := allocP (GenF.Layouts.E.byteSize * X.n)

/-- The `Proof`'s address. -/
def q : Word := proofAddr X.m (X.regs .x11)

/-- **The call's constants every part takes**, with `need` bytes of stack; none depends on the state at a cut:
* `need_ge`, `room`, `align`: the generated need, `HoldsTH`'s entry room and the stack top's alignment (the frame's
  `0x150` bytes and the callees' needs below `X.sp`).
* `win`: the windows at the entry (at a cut's state by `WindowsH.after` from `Fr`'s `M.code = X.m.code`).
* `alloc`: the image's allocator (the allocator's sites, `allocA`). -/
structure Ok (need : Nat) : Prop where
  need_ge : GenF.Needs.Verifier.Transcript.Sumcheck ≤ need
  room : X.env.stackLimit.toNat + need ≤ X.top.toNat
  align : X.top.toNat % 16 = 0
  win : WindowsH X.env X.top X.m
  alloc : X.env.alloc = AllocEnv.image

end Ctx

/-- **The template's Link fact the parts take**: the allocator's static. `rfl` at the image's link. -/
def LinkOk (L : GenF.Verifier.Transcript.Sumcheck.Link) : Prop :=
  L.d_ALLOCATOR.addr = 0xa0002008#64

/-! ## What every cut keeps -/

/-- **The entry and the frame**: the contract's precondition at the entry (every input's window, constant over the
call), `sp`, the thirteen saved registers; the memory outside the entry's write set kept, the static data, the
code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Pre X.env X.t X.bs X.claim X.eqs X.live [] X.τ X.regs X.m ∧ X.regs .x2 = X.top ∧ r .x2 = X.sp ∧
    M.getMem (X.at_ 0x148) = X.regs .x1 ∧ M.getMem (X.at_ 0x140) = X.regs .x8 ∧
    M.getMem (X.at_ 0x138) = X.regs .x9 ∧ M.getMem (X.at_ 0x130) = X.regs .x18 ∧
    M.getMem (X.at_ 0x128) = X.regs .x19 ∧ M.getMem (X.at_ 0x120) = X.regs .x20 ∧
    M.getMem (X.at_ 0x118) = X.regs .x21 ∧ M.getMem (X.at_ 0x110) = X.regs .x22 ∧
    M.getMem (X.at_ 0x108) = X.regs .x23 ∧ M.getMem (X.at_ 0x100) = X.regs .x24 ∧
    M.getMem (X.at_ 0xf8) = X.regs .x25 ∧ M.getMem (X.at_ 0xf0) = X.regs .x26 ∧
    M.getMem (X.at_ 0xe8) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The equalities, as at entry** (read at each round's head, labels 72, 76, 78; `FrameW` alone does not keep them
where they meet the slot, which `Pre` allows and the code writes only at the end). -/
def Eqs (X : Ctx) (M : MachineState) : Prop :=
  ∀ j (h : j < X.n), OptEAtH M (X.eqAt j) (X.eqs[j].map Model.limbs)

/-- **The frame's fixed words** (labels 16, 46 to 67): the slot, the four popcount masks, `count - 2`, the hole list's
and the allocator's addresses, the equalities' end, `count - 1`. -/
def Fx (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x0) = X.regs .x10 ∧ M.getMem (X.at_ 0x8) = 0x01010101#64 ∧
    M.getMem (X.at_ 0x10) = 0x0f0f0f0f#64 ∧ M.getMem (X.at_ 0x18) = 0x33333333#64 ∧
    M.getMem (X.at_ 0x20) = 0x55555555#64 ∧ M.getMem (X.at_ 0x28) = X.regs .x14 + 0xfffffffffffffffe#64 ∧
    M.getMem (X.at_ 0x30) = allocA + 8#64 ∧ M.getMem (X.at_ 0x38) = allocA ∧ M.getMem (X.at_ 0x58) = X.eqAt X.n ∧
    M.getMem (X.at_ 0x68) = X.regs .x14 + 0xffffffffffffffff#64

/-- **The loop's registers** at round `k`: `-1` (`Err`'s niche, `grind_check`'s `Ok`) in `s2`, the transcript in `s3`,
`1` (`Some`'s tag, `observe`'s domain tag) in `s4`, `count - 1` in `s5`, the allocator and its hole list in `s6`,
`s8`, equality `k`'s address in `s10`, `k` (the point's length) in `s11`. -/
def Rg (X : Ctx) (k : Nat) (r : Reg → Word) : Prop :=
  r .x18 = 0xffffffffffffffff#64 ∧ r .x19 = X.regs .x11 ∧ r .x20 = 1#64 ∧
    r .x21 = X.regs .x14 + 0xffffffffffffffff#64 ∧ r .x22 = allocA ∧ r .x24 = allocA + 8#64 ∧
    r .x26 = X.eqAt k ∧ r .x27 = BitVec.ofNat 64 k

/-- **The first `k` rounds** (`Model.TM.sumcheck`'s fold over `eqs.take k`): the point `pt`, the claim `c`, the
transcript `tk`. -/
def Acc (X : Ctx) (k : Nat) (pt : List E) (c : E) (tk : Model.TState) : Prop :=
  (Model.TM.sumcheck X.claim X.count (X.eqs.take k)).run X.t = some ((pt, c), tk)

/-- **The point's buffer at `Q`** with the first `k` challenges `pt`: `Q` at `0x60` and `0x90`, the capacity `n` at
`0x88`; the challenges' limbs from `Q`; the block 8-aligned inside the heap, not one of the entry's. -/
def Pt (X : Ctx) (k : Nat) (pt : List E) (Q : Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x60) = Q ∧ M.getMem (X.at_ 0x90) = Q ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.n ∧
    pt.length = k ∧ (∀ i (h : i < pt.length), EAtH M (Q + BitVec.ofNat 64 (16 * i)) (Model.limbs pt[i])) ∧
    InHeapB X.env (X.pb Q) ∧ X.pb Q ∉ X.live

/-- **The transcript** at `t'`, owning the entry's proof blocks, its proof where it was. -/
def Tr (X : Ctx) (t' : Model.TState) (M : MachineState) : Prop :=
  TranscriptAtH X.env M (X.regs .x11) t' X.bs ∧ proofAddr M (X.regs .x11) = X.q

/-- **The heap between rounds**: the ghost allocator in memory with the point's buffer and the entry's blocks in use,
the top at most `τ + D` (every round's buffers freed before the next cut; a looser top, `τ` plus a round's charges,
would let the point's buffer end above `τ + D`, past `SumcheckC`'s drift). -/
def Hp (X : Ctx) (Q : Word) (M : MachineState) : Prop :=
  ∃ h, AllocAt X.env.alloc M h (X.pb Q :: X.live) ∧ h.list.hi ≤ X.τ + X.D

/-- **The heap with the round's polynomial `bp` in use**: fresh blocks besides the point's and the entry's, which all
end at most `τ + D` (so that `bp`'s free restores `Hp`, by `Canon.hi_le`). -/
def HpP (X : Ctx) (Q : Word) (bp : List Hole) (M : MachineState) : Prop :=
  ∃ h, AllocAt X.env.alloc M h (bp ++ X.pb Q :: X.live) ∧ (∀ b ∈ bp, b ∉ X.pb Q :: X.live) ∧
    ∀ b ∈ X.pb Q :: X.live, b.stop ≤ X.τ + X.D

/-- **Round `k`'s polynomial before the grind** (`Model.TM.sumcheckRoundPoly`'s steps but the grind, from the claim
`c` and the transcript `tk`, to the transcript `t2`): `next_scalar`, `next_scalars (count - 2)` and
`[constant, claim + Σ tail] ++ tail` for a `None`; `next_scalars (count - 1)` and `[claim + eq Σ tail] ++ tail` for a
`Some eq`. -/
def Msg (X : Ctx) (k : Nat) (c : E) (tk : Model.TState) (poly : List E) (t2 : Model.TState) : Prop :=
  match X.e k with
  | none => ∃ c0 t1 tail, Model.TM.nextScalar.run tk = some (c0, t1) ∧
      (Model.TM.nextScalars (Model.usizeSub X.count 2)).run t1 = some (tail, t2) ∧
      poly = [c0, c + Model.sumRust tail] ++ tail
  | some f => ∃ tail, (Model.TM.nextScalars (Model.usizeSub X.count 1)).run tk = some (tail, t2) ∧
      poly = [c + f * Model.sumRust tail] ++ tail

/-- **The round's polynomial** at `0xa0` (`concat`'s result), owning `bp`. -/
def Poly (X : Ctx) (poly : List E) (bp : List Hole) (M : MachineState) : Prop :=
  EVecAtH M (X.at_ 0xa0) (poly.map Model.limbs) bp

/-- **What every round's cut shares**: the frame, the equalities, the fixed words, the loop's registers, `k < n`, the
first `k` rounds, the point's buffer. -/
def Loop (X : Ctx) (k : Nat) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Fr X r M ∧ Eqs X M ∧ Fx X M ∧ Rg X k r ∧ k < X.n ∧ Acc X k pt c tk ∧ Pt X k pt Q M

/-- **`SumcheckC`'s heap post** at `M`, over the entry's live set and top. -/
def Post (X : Ctx) (M : MachineState) : Prop :=
  HeapPost X.env.alloc X.live [] X.τ X.D (Spec X.env X.t X.bs X.claim X.eqs X.live X.regs X.m M) M

/-- **The slot's error, exactly** where the Model fails: the niche at `sret + 0`, `sumcheckCode` at `sret + 8`
(`SumcheckC`'s `Err` post pins only the niche). -/
def ErrSlot (X : Ctx) (M : MachineState) : Prop :=
  (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = none →
    M.getMem (X.regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
      M.getMem (X.regs .x10 + 8#64) = BitVec.ofNat 64 (sumcheckCode X.count X.eqs ([], X.claim) X.t)

/-! ## The cuts -/

/-- **Round `k`'s head** (label 72, `k < n`): the first `k` rounds done, the claim `c` at `0x78`, `0x80`, the
transcript at `tk`, the heap between rounds. -/
def Rd (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q, Loop X k pt c tk Q r M ∧ Hp X Q M ∧ Tr X tk M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2

/-- **Round `k`'s polynomial built** (label 333): `Msg`, the polynomial at `0xa0` in use, the transcript at `t2`,
the grind's numerator in `a4`. -/
def Gd (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q poly t2 bp, Loop X k pt c tk Q r M ∧ HpP X Q bp M ∧ Msg X k c tk poly t2 ∧ Tr X t2 M ∧
    Poly X poly bp M ∧ r .x14 = BitVec.ofNat 64 (X.numer k)

/-- **Round `k`'s polynomial built, no grind** (label 212): as `Gd` with the numerator below `2` (`count = 2`, no
equality). -/
def Gd0 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q poly t2 bp, Loop X k pt c tk Q r M ∧ HpP X Q bp M ∧ Msg X k c tk poly t2 ∧ Tr X t2 M ∧
    Poly X poly bp M ∧ X.numer k < 2

/-- **Round `k`'s grind passed** (label 415): `Model.TM.sumcheckRoundPoly` gives the polynomial and `t3`, the
polynomial at `0xa0` in use, the transcript at `t3`. -/
def Smp (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q poly t3 bp, Loop X k pt c tk Q r M ∧ HpP X Q bp M ∧
    (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = some (poly, t3) ∧ Tr X t3 M ∧ Poly X poly bp M

/-- **The Model failed** (label 497), not at a panic: the slot at `0x0`, the point's buffer (capacity `n` at `0x88`,
pointer at `0x90`) the only block in use besides the entry's, the allocator and its hole list in `s6`, `s8`, the
exact code in `s7` (each source, 496, 87 and 259, 483, its own lemma from `Acc k` and `roundCode`, rule 18). -/
def Er (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ (∃ Q, Hp X Q M ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.n ∧ M.getMem (X.at_ 0x90) = Q ∧
      InHeapB X.env (X.pb Q) ∧ X.pb Q ∉ X.live) ∧
    M.getMem (X.at_ 0x0) = X.regs .x10 ∧ r .x22 = allocA ∧ r .x24 = allocA + 8#64 ∧
    (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = none ∧ ¬ sumcheckFail X.count X.eqs ([], X.claim) X.t ∧
    r .x23 = BitVec.ofNat 64 (sumcheckCode X.count X.eqs ([], X.claim) X.t)

/-- **The epilogue** (label 513): the frame, `SumcheckC`'s heap post in memory, and on `Err` the exact code. -/
def Ret (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Post X M ∧ ErrSlot X M

end Rv64mc.ProofF.Transcript.Sumcheck
