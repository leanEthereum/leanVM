/-
  Rv64mc.Proof.MainB.Cuts

  The cuts of `main`'s proof with no abort on an input that decodes, and the statements of its parts. They are
  `MainT`'s (`Proof/MainT/Cuts.lean`, same labels, registers and frame words), each with two more facts:

  * the decoder (`DB`): `main`'s reader (in memory at `sp + 0x48`, `sp + 0x50`, or in registers) is at word `pos`
    of the input in the decoder's state `s` (`DecodeAt`), with `s`'s counts tied to `main`'s loop counters, and the
    heap so far paid for: `NEXT + 64 (words left) ≤ Tb + owe s` (`Budget.lean`);
  * from label 64 on, `BcW` at the memory `M0` of `Fr` (the bytecode moved to `sp + 0x58`): the bytecode a Model
    bytecode (`Spec.Walk.BytecodeAt`, `Bytecode::new`'s functional post) with its blocks' positions below
    `min(len, 2^14)` (`BPos`, `Bytecode::new`'s no-abort post), which `walk`'s `CtxB` reads at the call.

  A part (`MPartB`) is proved for a fixed input `words` that decodes (`MCtxB`): every abort of `main` is then refuted
  (`DecodeAt.abort` against `decodeInput words ≠ none`) and every reservation fits (`Tracks.owe_le`), so no part has
  a stopping set. `Final/MainSpecBProof.lean` handles the inputs that do not decode by `MainSpecT`.

  ## Main definitions

  * `MCtxB`, `MPartB`, `DB`, `BcW`
  * the cuts `I14B`, `I28B`, `I64B`, `ICpB`, `I93B`, `IPhB`, `IPaB`, `ILfB`, `ILeB`, `ISbB`, `ISbAB`, `IPsB`, `IPeB`,
    `I237B` (`X254` is `MainT`'s)
  * the parts `S14B`, `S28B`, `S64B`, `SCpB`, `S93B`, `SPhB`, `SPaB`, `SLfB`, `SLeB`, `SSbB`, `SPsB`, `SPeB`, `SFinB`

  ## Main results

  * `MCtxB.mctx`, `input_kept`
-/

import Rv64mc.Proof.MainB.Budget
import Rv64mc.Proof.MainT.Cuts

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.WalkT (Inv Goes BcT)
open Rv64mc.Proof.MainT (Mem sp MCtx Fr PL Ph PA RdR MBuf Done X254)

variable {env : Env}

/-- **The entry's facts on an input that decodes**: `MainPre` on `words`, fewer than `maxInputWords` of them,
    `decodeInput words` not `none`, the heap's end the guest's. -/
def MCtxB (env : Env) (words : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  MainPre env words regs m ∧ words.length < maxInputWords ∧ decodeInput words ≠ none ∧
    env.heapEnd = 0x78000000#64

theorem MCtxB.mctx {words : List Word} {regs : Reg → Word} {m : MachineState} (h : MCtxB env words regs m) :
    MCtx env regs m :=
  ⟨words, h.1, h.2.2.2⟩

/-- **A part of `main` with no abort**: from `I` at `pc`, on an input `words` that decodes, given that the run is
    total from each end cut. No stopping set: every abort is refuted. -/
def MPartB (env : Env) (words : List Word) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : Inv)
    (outs : List (Nat × Inv)) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    MCtxB env words regs m → (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 o.2) →
    Goes env p i Q ret top rest regs m pc I

/-- **The input's words kept** by `main`'s memory: below `heapStart`, off the stack and `NEXT`'s address. -/
theorem input_kept {words : List Word} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hpre : MainPre env words regs m) (hM : Mem env ret top regs m M) :
    ∀ i (h : i < words.length), M.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = words[i] := by
  intro i h
  have hl := hpre.2.1
  unfold inputCapacity at hl
  have hlay := env.layout
  have hn : (env.next m).toNat = 0x20000000 := by rw [hpre.2.2.2]; rfl
  have h1 := hM.1.1
  have h2 := hM.1.2.1
  have e : (inputBase + BitVec.ofNat 64 (8 * i)).toNat = 0x10000000 + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show inputBase.toNat = 0x10000000 from rfl]; omega
  rw [hM.1.2.2 _ fun hw => ?_]
  · exact hpre.2.2.1 i h
  · rcases hw with hw | hw | hw | hw
    · rw [e] at hw; omega
    · rw [e] at hw; omega
    · have := congrArg BitVec.toNat hw; rw [e] at this; omega
    · exact hw

/-- **The decoder at the reader `(ptr, len)`**: in state `s` at word `pos`, the heap paid for. -/
def DB (env : Env) (words : List Word) (s : St) (ptr len : Word) (M : MachineState) : Prop :=
  ∃ pos, DecodeAt words s pos ptr len ∧ (env.next M).toNat + 64 * (words.length - pos) ≤ Tb + owe s

/-- **The bytecode `walk` reads** at `a` in `M`: a Model bytecode, its blocks' positions below `min(len, 2^14)`
    (`Bytecode::new`'s `BPos`, from `heapStart`). -/
def BcW (env : Env) (M : MachineState) (a : Word) : Prop :=
  (∃ bc, Spec.Walk.BytecodeAt env M a bc) ∧
    Bytecode.BytecodeNewB.BPos env 0x20000000 (min (M.getMem (a + 24#64)).toNat (2 ^ 14)) M (vecPtr M a)
      (vecLen M a).toNat

/-! ## The cuts -/

/-- Label 14 (pc 28): `MainT.I14`, `NEXT` as at the entry. -/
def I14B (_words : List Word) : Inv := fun env ret top regs m R M =>
  MainT.I14 env ret top regs m R M ∧ env.next M = env.next m

/-- Label 28 (pc 56), after `Bytecode::new`: `MainT.I28`; the decoder at the public input at the reader in memory;
    unless the result is the error niche, `BcW` at the result slot `sp + 0xe8`. -/
def I28B (words : List Word) : Inv := fun env ret top regs m R M =>
  MainT.I28 env ret top regs m R M ∧
    (∃ bc, DB env words (.pub bc) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) M) ∧
    (M.getMem (top + 18446744073709551432#64) = 18446744073709551615#64 ∨ BcW env M (top + 18446744073709551432#64))

/-- Label 64 (pc 128): `MainT.I64`'s facts with `BcW` at `M0`; the decoder in the stream's loop with all `s2`
    scalars left, at the word after the count (`s1 + 8`, `s0 - 1`). -/
def I64B (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ R .x8 ≠ 0 ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551448#64)) (16 * (R .x18).toNat)) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ bc pi, DB env words (.stream bc pi (R .x18).toNat []) (R .x9 + 8#64) (R .x8 - 1#64) M

/-- Label 74 (pc 148): `MainT.ICp`'s facts with `BcW` at `M0`; the decoder in the stream's loop with `a5` scalars
    left, at the reader `(a1, a2)`. -/
def ICpB (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    R .x14 = 1#64 ∧ R .x12 = R .x10 + R .x15 + R .x15 ∧ R .x15 ≠ 0 ∧ (R .x15).toNat ≤ (R .x18).toNat ∧
    (R .x11).toNat + 8 * (R .x12).toNat = (R .x9).toNat + 8 * (R .x8).toNat ∧ (R .x9).toNat ≤ (R .x11).toNat ∧
    (R .x11).toNat % 8 = 0 ∧ (R .x13).toNat + 16 * (R .x15).toNat = (R .x20).toNat + 8 + 16 * (R .x18).toNat) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ bc pi acc, DB env words (.stream bc pi (R .x15).toNat acc) (R .x11) (R .x12) M

/-- Label 93 (pc 186): `MainT.I93`'s facts with `BcW` at `M0`; the decoder at the phases' count, at the reader
    `(a1, a0)`. -/
def I93B (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧ R .x10 ≠ 0 ∧
    0x10000000 ≤ (R .x11).toNat ∧ (R .x11).toNat % 8 = 0 ∧ (R .x11).toNat + 8 * (R .x10).toNat ≤ 0x20000000) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ h, DB env words (.phaseCount h) (R .x11) (R .x10) M

/-- Label 131 (pc 262), phase `k`: `MainT.IPh`'s facts with `BcW` at `M0`; the decoder in the phases' loop with
    `ph - k` phases left, at the reader in memory. -/
def IPhB (words : List Word) (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧ (R .x8).toNat = k ∧
    k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ h n acc, DB env words (.phase h n acc) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) M ∧ n + k = (M.getMem (top + 18446744073709551240#64)).toNat

/-- Label 168 (pc 336), path `i` of phase `k`: `MainT.IPa`'s facts with `BcW` at `M0`; the decoder in the paths'
    loop, `ph - 1 - k` phases and `n - i` paths left (`n` in `s4`), at the reader in memory. -/
def IPaB (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ q, DB env words (.path q) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) M ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + i = (R .x20).toNat

/-- Label 198 (pc 396), path `i`'s leaf copied: `MainT.ILe`'s facts with `BcW` at `M0`; the decoder at the leaf's
    `s6` words, `n - 1 - i` paths left, at the reader in registers `(s8, s9)`. -/
def ILeB (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ q idx, DB env words (.leaf q idx (R .x22).toNat) (R .x24) (R .x25) M ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat

/-- Label 193 (pc 386), the leaf's copy loop: `MainT.ILf`'s facts with `BcW` at `M0`; the decoder as at `ILeB`. -/
def ILfB (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R ∧ R .x22 ≠ 0 ∧
    (R .x11).toNat = (R .x21).toNat + 8 * (R .x22).toNat ∧
    ∃ w, w < (R .x22).toNat ∧ (R .x12).toNat = (R .x24).toNat + 8 * w ∧ (R .x13).toNat = (R .x21).toNat + 8 * w) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ q idx, DB env words (.leaf q idx (R .x22).toNat) (R .x24) (R .x25) M ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat

/-- Label 219 (pc 438), `j` siblings left: `MainT.ISb`'s facts with `BcW` at `M0`; the decoder in the siblings'
    loop with `j` left, `n - 1 - i` paths left, at the reader in memory. -/
def ISbB (words : List Word) (k i j : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat) ∧
    (R .x24).toNat = j ∧ R .x24 ≠ 0 ∧ j ≤ (R .x19).toNat ∧
    (R .x26).toNat + 32 * j = (R .x27).toNat + 32 * (R .x19).toNat) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ q idx leaf sacc, DB env words (.sib q idx leaf j sacc) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) M ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat

/-- The siblings loop's head with any number of siblings left. -/
def ISbAB (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ j, ISbB words k i j env ret top regs m R M

/-- Label 154 (pc 308), path `i` read: `MainT.IPs`'s facts with `BcW` at `M0`; the decoder back in the paths'
    loop with `n - 1 - i` paths left, at the reader in memory. -/
def IPsB (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat)) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ q, DB env words (.path q) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) M ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat

/-- Label 117 (pc 234), phase `k`'s paths built: `MainT.IPe`'s facts with `BcW` at `M0`; the decoder in the paths'
    loop with none left, `ph - 1 - k` phases left, at the reader in memory. -/
def IPeB (words : List Word) (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧
    (M.getMem (top + 18446744073709551264#64)).toNat = k ∧ k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Ph env M0 Mh Mp M (M.getMem (top + 18446744073709551248#64)) (R .x8)
      (M.getMem (top + 18446744073709551240#64)).toNat k (R .x20).toNat (R .x20).toNat) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ q, DB env words (.path q) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) M ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths = 0

/-- Label 237 (pc 474), every phase built: `MainT.I237`'s facts with `BcW` at `M0`; the decoder at the leftover
    check, at the reader `(sp + 0x48, s0)`. -/
def I237B (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ R .x8 = M.getMem (top + 18446744073709551280#64) ∧
    MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551248#64)) (24 * (R .x9).toNat) ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (R .x9).toNat (R .x9).toNat) ∧
    BcW env M0 (top + 18446744073709551288#64) ∧
    ∃ v, DB env words (.done v) (M.getMem (top + 18446744073709551272#64)) (R .x8) M

/-! ## The parts -/

section Parts

variable (env) (words : List Word) (p : Lprog (Op Reg) Reg) (i need : Nat)

/-- `S14B`: the bytecode's words, `Bytecode::new` (215). -/
def S14B : Prop := MPartB env words p i need 28 (I14B words) [(56, I28B words)]

/-- `S28B`: `Bytecode::new`'s error (`a0 = 1`), or the bytecode moved, `Input::digest` (5) of the public input, the
    stream's `try_allocate_in`. -/
def S28B : Prop := MPartB env words p i need 56 (I28B words) [(128, I64B words), (508, X254)]

/-- `S64B`: the stream's copy loop's setup, or no elements. -/
def S64B : Prop := MPartB env words p i need 128 (I64B words) [(148, ICpB words), (186, I93B words)]

/-- `SCpB`: the stream's copy loop (labels 74 to 92). -/
def SCpB : Prop := MPartB env words p i need 148 (ICpB words) [(186, I93B words)]

/-- `S93B`: the number of phases, the outer `try_allocate_in`, the frame words' stores. -/
def S93B : Prop := MPartB env words p i need 186 (I93B words) [(262, IPhB words 0), (474, I237B words)]

/-- `SPhB`: phase `k`'s number of paths, their `try_allocate_in`. -/
def SPhB : Prop := ∀ k, MPartB env words p i need 262 (IPhB words k) [(336, IPaB words k 0), (234, IPeB words k)]

/-- `SPaB`: path `i`'s index and leaf length, the leaf's `try_allocate_in`, the copy's setup. -/
def SPaB : Prop :=
  ∀ k i', MPartB env words p i need 336 (IPaB words k i') [(386, ILfB words k i'), (396, ILeB words k i')]

/-- `SLfB`: the leaf's copy loop (labels 193 to 197). -/
def SLfB : Prop := ∀ k i', MPartB env words p i need 386 (ILfB words k i') [(396, ILeB words k i')]

/-- `SLeB`: the number of siblings, their `try_allocate_in`. -/
def SLeB : Prop :=
  ∀ k i', MPartB env words p i need 396 (ILeB words k i') [(438, ISbAB words k i'), (308, IPsB words k i')]

/-- `SSbB`: one sibling, `Input::digest` (5) into the result slot and `memcpy` into the siblings' buffer. -/
def SSbB : Prop :=
  ∀ k i' j, MPartB env words p i need 438 (ISbB words k i' (j + 1)) [(438, ISbB words k i' j), (308, IPsB words k i')]

/-- `SPsB`: path `i`'s header stored at `Q + 56 i`. -/
def SPsB : Prop :=
  ∀ k i', MPartB env words p i need 308 (IPsB words k i') [(336, IPaB words k (i' + 1)), (234, IPeB words k)]

/-- `SPeB`: phase `k`'s header stored at `P + 24 k`; the frame words reloaded after the last phase. -/
def SPeB : Prop := ∀ k, MPartB env words p i need 234 (IPeB words k) [(262, IPhB words (k + 1)), (474, I237B words)]

/-- `SFinB`: the input exhausted, the `Proof` stored, `verify_execution` (214), the verdict. -/
def SFinB : Prop := MPartB env words p i need 474 (I237B words) [(508, X254)]

end Parts

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.input_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.input_kept
