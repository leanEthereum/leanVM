/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.Defs

  **What the proof of `Transcript::next_scalars` cuts at** (template
  `GenF/Tmpl/Verifier/Transcript/Transcript/NextScalars`, 195 instructions, a frame of 160 bytes, wave T3).
  `NextScalarsC`'s postcondition and write set by name (`Spec`, `Out`); the entry's facts as numbers (`Cx`); the
  thirteen saves (`Saves`); the frame every point keeps (`Frame`: every word outside the entry's write set, the slot
  and the transcript); the buffer of the first `j` scalars (`Buf`). The cuts, at template labels:

  * `Fst` (label 50): the first scalar `v` read and pushed, before the allocation;
  * `Hd` (label 77, the loop's head): `j` scalars read into the buffer, `1 ≤ j < count`;
  * `Pu` (label 108): the `j + 1`-th scalar read and pushed, before the capacity check;
  * `Er` (label 150): the stream exhausted after `j` scalars, before the buffer's free;
  * `Ret` (label 135, the epilogue): the slot written and the contract's heap post in memory.

  The stack frame (entry `sp` is `top`): the saves of `ra`, `s0`, `s1`, `s2` .. `s11` at `top - 8` down to
  `top - 104`; the `RawVec`'s capacity at `top - 152` (`sp + 8`), its pointer at `top - 144` (`sp + 16`), the length
  at `top - 136` (`sp + 24`, stored, never read before a store); the allocation's result slot at `top - 128`.

  ## Main definitions

  * `Out`, `Spec`, `Post`, `Cx`, `Saves`, `Frame`, `Buf`, `Fst`, `Hd`, `Pu`, `Er`, `Ret`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Defs
import Rv64mcFaithful.ProofF.Auto.SiteGrow
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Transcript.NextScalars
import Rv64mc.Model.Extra.NextScalars
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Runtime.FromElemOpt (Unwritten)

/-- `NextScalarsC`'s write set beyond the heap's: the slot's 24 bytes and the transcript's 360. -/
abbrev Out : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

/-- `NextScalarsC`'s postcondition on the live set `live'` (its unused result registers dropped). -/
abbrev Spec (env : EnvH) (t : Model.TState) (bs live : List Hole) (regs : Reg → Word) (m m' : MachineState)
    (live' : List Hole) : Prop :=
  match (Model.TM.nextScalars (regs .x12).toNat).run t with
  | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap (regs .x12).toNat) ∧
      TranscriptAtH env m' (regs .x11) t' bs ∧
      proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
        BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
      ¬ nextScalarsFail (regs .x12).toNat t

/-- `NextScalarsC`'s heap post, over the entry's live set `live` and top `τ`. -/
abbrev Post (env : EnvH) (t : Model.TState) (bs live : List Hole) (τ : Nat) (regs : Reg → Word)
    (m m' : MachineState) : Prop :=
  HeapPost env.alloc live [] τ (collectP (regs .x12).toNat) (Spec env t bs live regs m m') m'

/-- **The entry's facts, as numbers** (`top` the entry `sp`): the windows and the frame's room; the transcript at
`a1` and the slot at `a0`, each 8-aligned, on the caller's stack or in the heap, off the callee's stack, apart; the
`Proof` at the transcript's reference likewise, apart from both; the proof's blocks in use, apart from the transcript
and the slot; the transcript, the `Proof` and the slot outside the entry's write set (`Unwritten`). -/
structure Cx (env : EnvH) (live bs : List Hole) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  win : WindowsH env top m
  room : env.stackLimit.toNat + 160 ≤ top.toNat
  al : top.toNat % 16 = 0
  a8 : (regs .x11).toNat % 8 = 0
  aw : (top.toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 360 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 360 ≤ env.alloc.top)
  ast : (regs .x11).toNat + 360 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x11).toNat
  s8 : (regs .x10).toNat % 8 = 0
  sw : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top)
  sst : (regs .x10).toNat + 24 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x10).toNat
  sa : (regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 360 ≤ (regs .x10).toNat
  q8 : (m.getMem (regs .x11 + 328#64)).toNat % 8 = 0
  qw : (0x10000000 ≤ (m.getMem (regs .x11 + 328#64)).toNat ∧
      (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ 0x78000000) ∨
    (0xa0000000 ≤ (m.getMem (regs .x11 + 328#64)).toNat ∧ (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ 0xc0000000)
  qs : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ env.stackLimit.toNat ∨
    top.toNat ≤ (m.getMem (regs .x11 + 328#64)).toNat
  qsa : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ (regs .x10).toNat ∨
    (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 328#64)).toNat
  qa : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ (regs .x11).toNat ∨
    (regs .x11).toNat + 360 ≤ (m.getMem (regs .x11 + 328#64)).toNat
  bsa : ∀ b ∈ bs, (b.addr + b.size ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 360 ≤ b.addr) ∧
    (b.addr + b.size ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.addr)
  bl : ∀ b ∈ bs, b ∈ live
  uT : Unwritten env live regs m (regs .x11) 360
  uQ : Unwritten env live regs m (m.getMem (regs .x11 + 328#64)) 48
  uS : Unwritten env live regs m (regs .x10) 24

/-- **The thirteen saves** below `top`: `ra`, `s0`, `s1`, `s2` .. `s11`. -/
def Saves (ret top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
    M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
    M.getMem (top + 18446744073709551512#64) = regs .x27

/-- **What every point keeps**: every word outside the entry's write set (the callee's stack, the allocator's static,
the free heap, the slot and the transcript), the static data, the windows and the code. -/
def Frame (env : EnvH) (live : List Hole) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  (∀ y, ¬ HeapW env live [] Out regs m y → M.getMem y = m.getMem y) ∧ env.Static M ∧ WindowsH env top M ∧
    M.code = m.code

/-- **The buffer of the first `j` scalars `xs`** at `Q`: the allocator `g'` in memory with the buffer's block (of
`collectCap j` elements) in use besides `live`, fresh, its top at most `τ + collectP j`; the block 8-aligned inside the
heap; the scalars' limbs from `Q`. -/
def Buf (env : EnvH) (live : List Hole) (τ j : Nat) (g' : LHeap) (Q : Word) (xs : List E) (M : MachineState) :
    Prop :=
  AllocAt env.alloc M g' (⟨Q.toNat, alignSize (16 * collectCap j)⟩ :: live) ∧ g'.list.hi ≤ τ + collectP j ∧
    (⟨Q.toNat, alignSize (16 * collectCap j)⟩ : Hole) ∉ live ∧ Q.toNat % 8 = 0 ∧ env.alloc.bottom ≤ Q.toNat ∧
    Q.toNat + alignSize (16 * collectCap j) ≤ env.alloc.top ∧ xs.length = j ∧
    ∀ k (h : k < xs.length), EAtH M (Q + BitVec.ofNat 64 (16 * k)) (Model.limbs xs[k])

/-- **The cut at label 50**: the first scalar `v` read (its limbs in `s4`, `s7`) and pushed, the transcript at `t1`
(`Model.TM.nextScalar`'s), `1` in `s8`; the slot, the count and the transcript in `s0`, `s1`, `s2`; the allocator
`g` as at entry; the saves; the frame. -/
def Fst (env : EnvH) (live bs : List Hole) (g : LHeap) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ v t1, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧ R .x18 = regs .x11 ∧
      R .x20 = (Model.limbs v).1 ∧ R .x23 = (Model.limbs v).2 ∧ R .x24 = 1#64) ∧
    Saves ret top regs M ∧ 1 ≤ (regs .x12).toNat ∧ Model.TM.nextScalar.run t = some (v, t1) ∧
    TranscriptAtH env M (regs .x11) t1 bs ∧ M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    AllocAt env.alloc M g live ∧ Frame env live top regs m M

/-- **The loop's head** (label 77), `j` scalars `xs` read (`1 ≤ j < count`), the transcript at `tj`: the slot, the
count, the transcript in `s0`, `s1`, `s2`; `used`'s address `A` and the allocator's `A + 8` in `s5`, `s3`; `j` in `s4`;
the buffer's pointer `Q` in `s6` and at `sp + 16`, its capacity `collectCap j` at `sp + 8`; `16 (j - 1)` in `s7`;
`1`, `4` in `s8`, `s9`; the buffer (`Buf`); the saves; the frame. -/
def Hd (env : EnvH) (live bs : List Hole) (τ : Nat) (A ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ xs tj g' Q, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧ R .x22 = Q ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64) ∧
    Saves ret top regs M ∧ M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j) ∧
    M.getMem (top + 18446744073709551472#64) = Q ∧ 1 ≤ j ∧ j < (regs .x12).toNat ∧
    (Model.TM.nextScalars j).run t = some (xs, tj) ∧ TranscriptAtH env M (regs .x11) tj bs ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧ Buf env live τ j g' Q xs M ∧
    Frame env live top regs m M

/-- **The cut at label 108**: `Hd` at `j` but with the `j + 1`-th scalar `v` read (its limbs in `s10`, `s11`) and
pushed, the transcript at `tj'`, the capacity `collectCap j` also in `a2`; the buffer still of the first `j`. -/
def Pu (env : EnvH) (live bs : List Hole) (τ : Nat) (A ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ xs v tj' g' Q, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧ R .x22 = Q ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64 ∧ R .x26 = (Model.limbs v).1 ∧
      R .x27 = (Model.limbs v).2 ∧ R .x12 = BitVec.ofNat 64 (collectCap j)) ∧
    Saves ret top regs M ∧ M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j) ∧
    M.getMem (top + 18446744073709551472#64) = Q ∧ 1 ≤ j ∧ j < (regs .x12).toNat ∧
    (Model.TM.nextScalars (j + 1)).run t = some (xs ++ [v], tj') ∧ TranscriptAtH env M (regs .x11) tj' bs ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧ Buf env live τ j g' Q xs M ∧
    Frame env live top regs m M

/-- **The cut at label 150**: the stream exhausted after `j` scalars (`Model.TM.nextScalars count` fails, not at
`absorb`'s assertion); the slot in `s0`, `A + 8` and `A` in `s3`, `s5`; the buffer's capacity and pointer at `sp + 8`,
`sp + 16`, its block in use; the saves; the frame. -/
def Er (env : EnvH) (live : List Hole) (τ : Nat) (A ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ j xs g' Q, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x19 = A + 8#64 ∧ R .x21 = A) ∧
    Saves ret top regs M ∧ M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j) ∧
    M.getMem (top + 18446744073709551472#64) = Q ∧ 1 ≤ j ∧ j < (regs .x12).toNat ∧
    (Model.TM.nextScalars (regs .x12).toNat).run t = none ∧ ¬ nextScalarsFail (regs .x12).toNat t ∧
    Buf env live τ j g' Q xs M ∧ Frame env live top regs m M

/-- **The epilogue** (label 135): the saves, `NextScalarsC`'s heap post in memory, the frame. -/
def Ret (env : EnvH) (live bs : List Hole) (τ : Nat) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ Saves ret top regs M ∧ Post env t bs live τ regs m M ∧
    Frame env live top regs m M

end Rv64mc.ProofF.Transcript.NextScalars
