/-
  Rv64mc.Proof.MainT.Cuts

  The cuts of `main`'s total proof and the statements of its parts. Template label `k` is program counter `2 k`;
  the stack pointer is `sp top = top - 416`, the frame word `sp + o` written `top + (2^64 - 416 + o)`. The reader
  `Input` lies at `sp + 0x48` (pointer, words left), `Bytecode::new` (215) writes its result at `sp + 0xe8`.

  Frame words (offsets from `sp`): `0x08` the outer vector's capacity, `0x10`, `0x18`, `0x20` the stream's pointer,
  capacity and length, `0x28` the number of phases `ph`, `0x30` the outer buffer `P` (24-byte phase headers), `0x38` the
  current phase's paths' capacity, `0x40` the phase index `k`, `0x48`, `0x50` the reader, `0x58` to `0x98` the
  `Bytecode` (moved there from the result slot), `0x98` the public input, `0xb8` the `Proof`, `0xe8` the callees'
  result slot.

  The cuts (template label, pc `2 label`):

  * `I14` (14): the prologue done, `a0` the input's length.
  * `I28` (28): after `Bytecode::new`: the reader `ReaderB`, past the bytecode's words; the result the error niche or a
    vector of blocks (`BlocksT`).
  * `I64` (64): the bytecode moved (`M0` the memory then, `Fr`), the public input read, the stream's buffer allocated.
  * `ICp` (74): the stream's copy loop's head; `I93` (93): the stream read, the reader in registers.
  * `IPh k` (131): the phase loop's head, phases `< k` built (`Done`).
  * `IPa k i` (168): the path loop's head, paths `< i` of phase `k` built (`DoneP`, `Ph`, `PA`).
  * `ILf k i` (193): the leaf's copy loop's head; `ILe k i` (198): the leaf copied, the reader in registers.
  * `ISb k i j` (219): the siblings loop's head, `j` siblings left; `ISbA k i` some `j`.
  * `IPs k i` (154): path `i`'s leaf and siblings read, before its header's stores.
  * `IPe k` (117): phase `k`'s paths built, before its header's stores.
  * `I237` (237): every phase built (`Done … ph ph`), before the `Proof`'s stores and `verify_execution`.
  * `X254` (254): the epilogue, `a0` the verdict `0` or `1`.

  The parts (`MPart`, first cut to end cuts): `S14`, `S28`, `S64`, `SCp`, `S93`, `SPh`, `SPa`, `SLf`, `SLe`, `SSb`,
  `SPs`, `SPe`, `SFin`; `Total.lean` composes them. Each loop's measure: `ph - k` (`IPh`), `n - i` (`IPa`), `j`
  (`ISb`); the two copy loops are inside their parts (`SCp`, `SLf`).

  ## Main definitions

  * `MCtx`, `MPart`, `NewPreE`, `Fr`, `PL`, `Ph`, `PA`, `RdR`
  * the cuts `I14`, `I28`, `I64`, `ICp`, `I93`, `IPh`, `IPa`, `ILf`, `ILe`, `ISb`, `ISbA`, `IPs`, `IPe`, `I237`,
    `X254`
  * the parts `S14`, `S28`, `S64`, `SCp`, `S93`, `SPh`, `SPa`, `SLf`, `SLe`, `SSb`, `SPs`, `SPe`, `SFin`

  ## Main results

  * `newEx`
-/

import Rv64mc.Proof.MainT.Base
import Rv64mc.Proof.WalkT.Cuts
import Rv64mc.Proof.Bytecode.BytecodeNewPartsT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Final.MainSpecT
import Rv64mc.Gen.Tmpl.Main

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots BcT)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- `main`'s saved slots: `SavedT.MemOk` writing nothing of the caller's, the thirteen slots below `top`. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (fun _ => False) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

/-- The stack pointer in the body: `top - 416`. -/
abbrev sp (top : Word) : Word := top + 18446744073709551200#64

/-- **The entry's facts**: `MainPre` on some input words, the heap's end the guest's. -/
def MCtx (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ words : List Word, MainPre env words regs m ∧ env.heapEnd = 0x78000000#64

/-- **A part of `main`**: from `I` at `pc`, given the entry's facts and that the run is total from each end cut. -/
def MPart (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : Inv) (outs : List (Nat × Inv)) :
    Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    MCtx env regs m → (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 o.2) →
    Goes env p i Q ret top rest regs m pc I

/-- Label 14 (pc 28), the prologue done: the length in `a0`. -/
def I14 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x10 = regs .x10 ∧ Mem env ret top regs m M

/-- Label 28 (pc 56), after `Bytecode::new`: the reader `ReaderB` at `sp + 0x48`; the result at `sp + 0xe8` the error
    niche, or a vector of blocks. -/
def I28 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M ∧
    (M.getMem (top + 18446744073709551432#64) = 18446744073709551615#64 ∨
      (VecT env M (top + 18446744073709551432#64) 24 ∧
        BlocksT env M (vecPtr M (top + 18446744073709551432#64)) (vecLen M (top + 18446744073709551432#64)).toNat))

/-- `Bytecode::new`'s precondition for some words. -/
def NewPreE (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ ws, Bytecode.BytecodeNewT.PreT env ws regs m

/-- **`Bytecode::new`'s contract for some words.** -/
theorem newEx {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Bytecode.BytecodeNewT.SpecT env p j need) :
    HoldsT env p j need (NewPreE env) (Bytecode.BytecodeNewT.PostT env) (Spec.Whir.SretOut 64) AbortStop := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨h1, h2, h3, h4, ⟨ws, h5⟩, h6⟩, h7⟩ := hpre
  exact h ws Q ret top rest regs m ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ hstop hk

/-! ## What the later cuts share -/

/-- **What every cut from label 64 on keeps**, `M0` the memory once the bytecode was moved: the stack pointer, the
    saved slots, the reader at `sp + 0x48` `ReaderB`, the bytecode at `sp + 0x58` `BcT` in `M0` and its `64` bytes kept
    since, every word below `M0`'s `NEXT` kept since (`Grow`), `M0`'s `NEXT` at or above the heap's start. -/
def Fr (env : Env) (ret top : Word) (regs : Reg → Word) (m M0 : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M ∧
    BcT env M0 (sp top) (top + 18446744073709551288#64) ∧ Grow env M0 M ∧
    (∀ b : Word, (top + 18446744073709551288#64).toNat ≤ b.toNat →
      b.toNat < (top + 18446744073709551288#64).toNat + 64 → M.getMem b = M0.getMem b) ∧
    0x20000000 ≤ (env.next M0).toNat

/-- **The phase loop's frame words**: the stream's buffer (pointer `sp + 0x10`, length `sp + 0x20`, 16-byte elements)
    and the outer buffer `P` (`sp + 0x30`, `ph` 24-byte headers, `ph` at `sp + 0x28`) allocated after `M0`. -/
def PL (env : Env) (top : Word) (M0 M : MachineState) : Prop :=
  MBuf env M0 M (M.getMem (top + 18446744073709551216#64)) (16 * (M.getMem (top + 18446744073709551232#64)).toNat) ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551248#64)) (24 * (M.getMem (top + 18446744073709551240#64)).toNat)

/-- **Phase `k`'s state while its paths are built**: the phases `< k` built in `Mh` (`Done`), every word below `Mh`'s
    `NEXT` kept since, `P`'s `ph` headers below it, `M0`'s `NEXT` not above it; the first `i` of the `n` paths at `Q`
    built in `Mp` (`DoneP`), every word below `Mp`'s `NEXT` kept since; unless `n = 0`, `Q` allocated after `Mh`, its
    `56 n` bytes below `Mp`'s `NEXT`, 8-byte aligned. -/
def Ph (env : Env) (M0 Mh Mp M : MachineState) (P Q : Word) (ph k n i : Nat) : Prop :=
  Done env Mh P ph k ∧ Grow env Mh M ∧ (env.next M0).toNat ≤ (env.next Mh).toNat ∧
    P.toNat + 24 * ph ≤ (env.next Mh).toNat ∧ DoneP env Mp Q i ∧ Grow env Mp M ∧
    (n = 0 ∨ ((env.next Mh).toNat ≤ Q.toNat ∧ Q.toNat + 56 * n ≤ (env.next Mp).toNat ∧ Q.toNat % 8 = 0))

/-- **Inside the path loop** at path `i` of phase `k`: `PL`, `k` at `sp + 0x40` below `ph`, `i` in `s1` below the
    paths' count `n` in `s4`, `Ph` with `Q` in `s0`. -/
def PA (env : Env) (top : Word) (M0 Mh Mp : MachineState) (k i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  PL env top M0 M ∧ (M.getMem (top + 18446744073709551264#64)).toNat = k ∧
    k < (M.getMem (top + 18446744073709551240#64)).toNat ∧ (R .x9).toNat = i ∧ i < (R .x20).toNat ∧
    Ph env M0 Mh Mp M (M.getMem (top + 18446744073709551248#64)) (R .x8)
      (M.getMem (top + 18446744073709551240#64)).toNat k (R .x20).toNat i

/-- **The reader in registers** after a path's leaf was read: from `s8` (8-byte aligned, in the input), `s9` words
    left, at least the leaf's length `s6`; `a0` is `8 s6`. -/
def RdR (R : Reg → Word) : Prop :=
  0x10000000 ≤ (R .x24).toNat ∧ (R .x24).toNat % 8 = 0 ∧ (R .x24).toNat + 8 * (R .x25).toNat ≤ 0x20000000 ∧
    (R .x22).toNat ≤ (R .x25).toNat ∧ (R .x10).toNat = 8 * (R .x22).toNat

/-! ## The cuts from label 64 on -/

/-- Label 64 (pc 128), the stream's buffer allocated: `Fr`; the reader's pointer and words left (at least one) in `s1`
    and `s0`; the buffer's pointer at `sp + 0xf8`, of `s2` 16-byte elements, allocated after `M0`. -/
def I64 : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ R .x8 ≠ 0 ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551448#64)) (16 * (R .x18).toNat)

/-- Label 74 (pc 148), the stream's copy loop's head: as `I64`, the buffer at `s4`; `a5` elements left (not none, at
    most `s2`), the source `a1` and the words left `a2` as the reader's, the destination `a3` past the elements copied;
    `a0` the words left after the loop (`a2 = a0 + 2 a5`), `a4 = 1`. -/
def ICp : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    R .x14 = 1#64 ∧ R .x12 = R .x10 + R .x15 + R .x15 ∧ R .x15 ≠ 0 ∧ (R .x15).toNat ≤ (R .x18).toNat ∧
    (R .x11).toNat + 8 * (R .x12).toNat = (R .x9).toNat + 8 * (R .x8).toNat ∧ (R .x9).toNat ≤ (R .x11).toNat ∧
    (R .x11).toNat % 8 = 0 ∧ (R .x13).toNat + 16 * (R .x15).toNat = (R .x20).toNat + 8 + 16 * (R .x18).toNat

/-- Label 93 (pc 186), the stream read: `Fr`, the buffer (`s4`, `s2` elements) allocated after `M0`; the reader in
    registers, from `a1` (in the input, 8-byte aligned), `a0` words left, not none. -/
def I93 : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧ R .x10 ≠ 0 ∧
    0x10000000 ≤ (R .x11).toNat ∧ (R .x11).toNat % 8 = 0 ∧ (R .x11).toNat + 8 * (R .x10).toNat ≤ 0x20000000

/-- Label 131 (pc 262), the phase loop's head at phase `k`: `Fr`, `PL`, `k` in `s0` below `ph`, the phases `< k`
    built. -/
def IPh (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧ (R .x8).toNat = k ∧
    k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k

/-- Label 168 (pc 336), the path loop's head at path `i` of phase `k`: `Fr`, `PA`. -/
def IPa (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M

/-- Label 198 (pc 396), path `i`'s leaf copied: as `IPa`, the leaf's buffer (`s5`, `s6` words) allocated after `Mp`,
    the reader in registers (`RdR`). -/
def ILe (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R

/-- Label 193 (pc 386), the leaf's copy loop's head: as `ILe`, the leaf not empty, its end in `a1`, `w` of its words
    copied from `s8` (source `a2`) to `s5` (destination `a3`). -/
def ILf (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R ∧ R .x22 ≠ 0 ∧
    (R .x11).toNat = (R .x21).toNat + 8 * (R .x22).toNat ∧
    ∃ w, w < (R .x22).toNat ∧ (R .x12).toNat = (R .x24).toNat + 8 * w ∧ (R .x13).toNat = (R .x21).toNat + 8 * w

/-- Label 219 (pc 438), the siblings loop's head with `j` (not none) of the `s3` siblings left: as `IPa`, the leaf's
    buffer and the siblings' (`s11`, `s3` digests of 32 bytes) allocated after `Mp`, the destination `s10` past the
    siblings read. -/
def ISb (k i j : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat) ∧
    (R .x24).toNat = j ∧ R .x24 ≠ 0 ∧ j ≤ (R .x19).toNat ∧
    (R .x26).toNat + 32 * j = (R .x27).toNat + 32 * (R .x19).toNat

/-- The siblings loop's head with any number of siblings left. -/
def ISbA (k i : Nat) : Inv := fun env ret top regs m R M => ∃ j, ISb k i j env ret top regs m R M

/-- Label 154 (pc 308), path `i` read: as `IPa`, its leaf's buffer and its siblings' allocated after `Mp`. -/
def IPs (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat)

/-- Label 117 (pc 234), phase `k`'s paths built: `Fr`, `PL`, `k` at `sp + 0x40` below `ph`, `Ph` with `Q` in `s0` and
    all `n` (`s4`) paths built. -/
def IPe (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧
    (M.getMem (top + 18446744073709551264#64)).toNat = k ∧ k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Ph env M0 Mh Mp M (M.getMem (top + 18446744073709551248#64)) (R .x8)
      (M.getMem (top + 18446744073709551240#64)).toNat k (R .x20).toNat (R .x20).toNat

/-- Label 237 (pc 474), every phase built: `Fr`, the reader's words left in `s0`, the stream's buffer (`s4`, `s2`
    elements) and the outer one (`sp + 0x30`, `s1` headers) allocated after `M0`, all `s1` phases built. -/
def I237 : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ R .x8 = M.getMem (top + 18446744073709551280#64) ∧
    MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551248#64)) (24 * (R .x9).toNat) ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (R .x9).toNat (R .x9).toNat

/-- Label 254 (pc 508), the epilogue: the stack pointer, the saved slots, `a0` the verdict `0` or `1`. -/
def X254 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ (R .x10 = 0 ∨ R .x10 = 1)

/-! ## The parts -/

section Parts

variable (env) (p : Lprog (Op Reg) Reg) (i need : Nat)

/-- `S14`: the bytecode's words, `Bytecode::new` (215). -/
def S14 : Prop := MPart env p i need 28 I14 [(56, I28)]

/-- `S28`: `Bytecode::new`'s error (`a0 = 1`), or the bytecode moved, `Input::digest` (5) of the public input, the
    stream's `try_allocate_in` (its error to `handle_error`). -/
def S28 : Prop := MPart env p i need 56 I28 [(128, I64), (508, X254)]

/-- `S64`: the stream's copy loop's setup, or no elements. -/
def S64 : Prop := MPart env p i need 128 I64 [(148, ICp), (186, I93)]

/-- `SCp`: the stream's copy loop (labels 74 to 92). -/
def SCp : Prop := MPart env p i need 148 ICp [(186, I93)]

/-- `S93`: the number of phases, the outer `try_allocate_in`, the frame words' stores. -/
def S93 : Prop := MPart env p i need 186 I93 [(262, IPh 0), (474, I237)]

/-- `SPh`: phase `k`'s number of paths, their `try_allocate_in`. -/
def SPh : Prop := ∀ k, MPart env p i need 262 (IPh k) [(336, IPa k 0), (234, IPe k)]

/-- `SPa`: path `i`'s index and leaf length, the leaf's `try_allocate_in`, the copy's setup. -/
def SPa : Prop := ∀ k i', MPart env p i need 336 (IPa k i') [(386, ILf k i'), (396, ILe k i')]

/-- `SLf`: the leaf's copy loop (labels 193 to 197). -/
def SLf : Prop := ∀ k i', MPart env p i need 386 (ILf k i') [(396, ILe k i')]

/-- `SLe`: the number of siblings, their `try_allocate_in`. -/
def SLe : Prop := ∀ k i', MPart env p i need 396 (ILe k i') [(438, ISbA k i'), (308, IPs k i')]

/-- `SSb`: one sibling, `Input::digest` (5) into the result slot and `memcpy` into the siblings' buffer. -/
def SSb : Prop := ∀ k i' j, MPart env p i need 438 (ISb k i' (j + 1)) [(438, ISb k i' j), (308, IPs k i')]

/-- `SPs`: path `i`'s header stored at `Q + 56 i`. -/
def SPs : Prop := ∀ k i', MPart env p i need 308 (IPs k i') [(336, IPa k (i' + 1)), (234, IPe k)]

/-- `SPe`: phase `k`'s header stored at `P + 24 k`; the frame words reloaded after the last phase. -/
def SPe : Prop := ∀ k, MPart env p i need 234 (IPe k) [(262, IPh (k + 1)), (474, I237)]

/-- `SFin`: the input exhausted, the `Proof` stored, `verify_execution` (214), the verdict. -/
def SFin : Prop := MPart env p i need 474 I237 [(508, X254)]

end Parts

end Rv64mc.Proof.MainT
