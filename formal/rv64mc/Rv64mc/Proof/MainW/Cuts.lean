/-
  Rv64mc.Proof.MainW.Cuts

  The cuts of `main`'s functional proof (`MainSpecW`) and the statements of its parts. They are `MainT`'s
  (`Proof/MainT/Cuts.lean`, same labels, registers and frame words, the guest's aborts allowed as `AbortStop`), each
  with the decoder and what has been read so far in memory:

  * the decoder (`DW`): `main`'s reader (in memory at `sp + 0x48`, `sp + 0x50`, or in registers) is at word `pos` of
    the input in the decoder's state `s` (`DecodeAt`, `Proof/MainB/DecodeAt.lean`), with `s`'s counts tied to `main`'s
    loop counters as in `MainB`. No budget and no decodability: the cuts hold on every input, and a part takes every
    abort as `MainT` does.
  * from label 28 on, `Bytecode::new`'s result on the decoded bytecode (`ResultBytecodeAt` of `Model.newRust`), and
    from label 64 on (`HdW`) the bytecode at `sp + 0x58` in the memory `M0` of `Fr` (`BcF`) and the public input's
    bytes at `sp + 0x98` (`DigestAt` of `digestBits`) in the current memory.
  * the stream read so far (`StW`: `EListAt` of the decoder's scalars, the length, the capacity, `Live`), the phases
    built (`PhW`: `PhaseAt` and `PhaseAl` of each of the decoder's phases at `P + 24 j`), the paths of the current phase
    built (`PaW`: `PathAt` and `LeafAl` at `Q + 56 j`), the current leaf's words and the siblings read.

  At the call of `verify_execution` (label 237 on) these give `PreAl` of the decoded proof, the bytecode `Bytecode::new`
  made of the decoded words and the decoded public input; at the leftover check `Tracks.done_nil` gives
  `decodeInput words = some v`. `X254W` adds to `MainT.X254` that `a0 = 0` exactly where `MainAcc words`.

  ## Main definitions

  * `MainAcc`, `MainPostW`, `MCtxW`, `MPartW`, `DW`, `BcF`, `HdW`, `StW`, `PhW`, `PaW`
  * the cuts `I28W`, `I64W`, `ICpW`, `I93W`, `IPhW`, `IPaW`, `ILfW`, `ILeW`, `ISbW`, `ISbAW`, `IPsW`, `IPeW`, `I237W`,
    `X254W` (label 14 is `MainT.I14`)
  * the parts `S14W`, `S28W`, `S64W`, `SCpW`, `S93W`, `SPhW`, `SPaW`, `SLfW`, `SLeW`, `SSbW`, `SPsW`, `SPeW`, `SFinW`

  ## Main results

  * `MCtxW.mctx`, `verdict_of_mainAcc`
-/

import Rv64mc.Proof.MainB.DecodeAt
import Rv64mc.Proof.MainT.Cuts
import Rv64mc.Proof.Walk.Verdict
import Rv64mc.Spec.Bytecode.New
import Rv64mc.Spec.Walk.ExecutionC

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainB (DecodeAt)
open Rv64mc.Proof.WalkT (Inv Goes)
open Rv64mc.Proof.MainT (Mem sp MCtx Fr PL Ph PA RdR MBuf Done X254)

variable {env : Env}

/-! ## The verdict -/

/-- **What `main` accepts**: the input decodes, `Bytecode::new` prepares its bytecode and `verify_execution` accepts
    its proof (`Model.mainVerdictRust`). -/
def MainAcc (words : List Word) : Prop :=
  ∃ bc pi pf, decodeInput words = some (bc, pi, pf) ∧
    Model.mainVerdictRust (bc.map BF64.toBitVec) (Model.digestBits pi) pf = true

/-- **`main`'s functional postcondition**: it returns `0` or `1`, and `0` exactly where it accepts. -/
def MainPostW (words : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  MainPostT regs m r' m' ∧ (r' .x10 = 0 ↔ MainAcc words)

/-- What `main` accepts is a `Verdict`. -/
theorem verdict_of_mainAcc {words : List Word} (h : MainAcc words) : Verdict words := by
  obtain ⟨bc, pi, pf, hd, hv⟩ := h
  exact Walk.verdict_of_accept hd hv

/-! ## Context and parts -/

/-- **The entry's facts**: `MainPre` on `words`, the heap's end the guest's. -/
def MCtxW (env : Env) (words : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  MainPre env words regs m ∧ env.heapEnd = 0x78000000#64

theorem MCtxW.mctx {words : List Word} {regs : Reg → Word} {m : MachineState} (h : MCtxW env words regs m) :
    MCtx env regs m :=
  ⟨words, h.1, h.2⟩

/-- **A part of `main`, functionally**: from `I` at `pc`, on the input `words`, given that the run is total from each
    end cut or ends at the guest's abort (`AbortStop`), as `MainT.MPart`. -/
def MPartW (env : Env) (words : List Word) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : Inv)
    (outs : List (Nat × Inv)) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    MCtxW env words regs m → (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 o.2) →
    Goes env p i Q ret top rest regs m pc I

/-! ## What the cuts carry -/

/-- **The decoder at the reader `(ptr, len)`**, in state `s`. -/
def DW (words : List Word) (s : St) (ptr len : Word) : Prop :=
  ∃ pos, DecodeAt words s pos ptr len

/-- **The bytecode at `a` in `M` is what `Bytecode::new` makes of `bc`'s words.** -/
def BcF (env : Env) (M : MachineState) (a : Word) (bc : List K) : Prop :=
  ∃ bm, Model.newRust (bc.map BF64.toBitVec) = some bm ∧ Spec.Walk.BytecodeAt env M a bm

/-- **The bytecode and the public input `main` read**, from label 64 on: the bytecode at `sp + 0x58` in `M0` (`Fr`
    keeps its `64` bytes and the heap below `M0`'s `NEXT`), the public input's bytes at `sp + 0x98` in `M`. -/
def HdW (env : Env) (top : Word) (M0 M : MachineState) (bc : List K) (pi : Digest) : Prop :=
  BcF env M0 (top + 18446744073709551288#64) bc ∧ DigestAt M (top + 18446744073709551352#64) (Model.digestBits pi)

/-- **The stream's buffer** at `ptr`, capacity `cap`, length `len`, holds the scalars `st`, allocated. -/
def StW (env : Env) (M : MachineState) (ptr cap len : Word) (st : List E) : Prop :=
  EListAt M ptr (st.map Model.limbs) ∧ st.length = len.toNat ∧ len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
    env.Live M ptr (16 * len.toNat)

/-- **The `MerklePath` at `a`'s buffers lie at or above `lo`**, 8-byte aligned, unless empty. -/
def PathLo (M : MachineState) (a : Word) (lo : Nat) (o : Opening) : Prop :=
  (o.leaf = [] ∨ (lo ≤ (vecPtr M (a + BitVec.ofNat 64 Layouts.MerklePath.leaf)).toNat ∧
      (vecPtr M (a + BitVec.ofNat 64 Layouts.MerklePath.leaf)).toNat % 8 = 0)) ∧
    (o.path = [] ∨ (lo ≤ (vecPtr M (a + BitVec.ofNat 64 Layouts.MerklePath.siblings)).toNat ∧
      (vecPtr M (a + BitVec.ofNat 64 Layouts.MerklePath.siblings)).toNat % 8 = 0))

/-- **The phase at `a`'s paths' buffer and their buffers lie at or above `lo`**, unless empty. -/
def PhaseLo (M : MachineState) (a : Word) (lo : Nat) (phase : List Opening) : Prop :=
  (phase = [] ∨ (lo ≤ (vecPtr M a).toNat ∧ (vecPtr M a).toNat % 8 = 0)) ∧
    ArrayAt Layouts.MerklePath.byteSize (fun M a o => PathLo M a lo o) M (vecPtr M a) phase

/-- **The phases built**: phase `j` of `accs` at `P + 24 j`, its paths' leaves aligned, everything it points to at
    or above `lo`. -/
def PhW (env : Env) (M : MachineState) (P : Word) (lo : Nat) (accs : List (List Opening)) : Prop :=
  ∀ j (h : j < accs.length), PhaseAt env M (P + BitVec.ofNat 64 (24 * j)) accs[j] ∧
    PhaseAl M (P + BitVec.ofNat 64 (24 * j)) accs[j] ∧ PhaseLo M (P + BitVec.ofNat 64 (24 * j)) lo accs[j]

/-- **The paths of the current phase built**: path `j` of `ps` at `Q + 56 j`, its leaf aligned, its buffers at or
    above `lo`. -/
def PaW (env : Env) (M : MachineState) (Q : Word) (lo : Nat) (ps : List Opening) : Prop :=
  ∀ j (h : j < ps.length), PathAt env M (Q + BitVec.ofNat 64 (56 * j)) ps[j] ∧
    LeafAl M (Q + BitVec.ofNat 64 (56 * j)) ps[j] ∧ PathLo M (Q + BitVec.ofNat 64 (56 * j)) lo ps[j]

/-- **A buffer of `len` words at `ptr`** holding `ws`, capacity `cap`, allocated, empty or 8-byte aligned. -/
def WBufW (env : Env) (M : MachineState) (ptr cap len : Word) (ws : List Word) : Prop :=
  WordsAt M ptr ws ∧ ws.length = len.toNat ∧ len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
    env.Live M ptr (8 * len.toNat) ∧ (len.toNat = 0 ∨ ptr.toNat % 8 = 0)

/-- **A buffer of `len` digests at `ptr`** holding `ds`, capacity `cap`, allocated. -/
def DBufW (env : Env) (M : MachineState) (ptr cap len : Word) (ds : List Digest) : Prop :=
  ArrayAt Layouts.Digest.byteSize DigestAt M ptr (ds.map Model.digestBits) ∧ ds.length = len.toNat ∧
    len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧ env.Live M ptr (32 * len.toNat)

/-- The stream in the frame words of `M` (`sp + 0x10` pointer, `sp + 0x18` capacity, `sp + 0x20` length), its
    elements in `Ms` (`M` itself, or a snapshot `M` grew from), below the phases' buffer `P` (`sp + 0x30`), which was
    allocated after it. -/
def StF (env : Env) (top : Word) (Ms M : MachineState) (st : List E) : Prop :=
  StW env Ms (M.getMem (top + 18446744073709551216#64)) (M.getMem (top + 18446744073709551224#64))
    (M.getMem (top + 18446744073709551232#64)) st ∧
    (M.getMem (top + 18446744073709551216#64)).toNat + 16 * (M.getMem (top + 18446744073709551232#64)).toNat ≤
      (M.getMem (top + 18446744073709551248#64)).toNat

/-- The bound of the phases' objects: past the `ph` headers at `P`. -/
abbrev loP (top : Word) (M : MachineState) : Nat :=
  (M.getMem (top + 18446744073709551248#64)).toNat + 24 * (M.getMem (top + 18446744073709551240#64)).toNat

/-- The bound of the current phase's paths' objects: past the `n` (`s4`) headers at `Q` (`s0`). -/
abbrev loQ (R : Reg → Word) : Nat := (R .x8).toNat + 56 * (R .x20).toNat

/-- The phases' buffer's capacity at `sp + 0x08` and length `ph` at `sp + 0x28`, allocated. -/
def OutW (env : Env) (top : Word) (M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709551240#64)).toNat ≤ (M.getMem (top + 18446744073709551208#64)).toNat ∧
    (M.getMem (top + 18446744073709551208#64)).toNat < 2 ^ 63 ∧
    env.Live M (M.getMem (top + 18446744073709551248#64)) (24 * (M.getMem (top + 18446744073709551240#64)).toNat)

/-- The current phase's paths' buffer `Q` (`s0`), `n` paths (`s4`), capacity at `sp + 0x38`, allocated. -/
def QW (env : Env) (top : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x20).toNat ≤ (M.getMem (top + 18446744073709551256#64)).toNat ∧
    (M.getMem (top + 18446744073709551256#64)).toNat < 2 ^ 63 ∧ env.Live M (R .x8) (56 * (R .x20).toNat)

/-! ## The cuts -/

/-- Label 28 (pc 56), after `Bytecode::new`: `MainT.I28`; the decoder at the public input at the reader in memory;
    the result slot `sp + 0xe8` holds `Bytecode::new`'s result on the decoded bytecode. -/
def I28W (words : List Word) : Inv := fun env ret top regs m R M =>
  MainT.I28 env ret top regs m R M ∧
    ∃ bc, DW words (.pub bc) (M.getMem (top + 18446744073709551272#64)) (M.getMem (top + 18446744073709551280#64)) ∧
      Spec.Bytecode.New.ResultBytecodeAt env M (top + 18446744073709551432#64) (Model.newRust (bc.map BF64.toBitVec))

/-- Label 64 (pc 128): `MainT.I64`'s facts; the bytecode and public input (`HdW`); the decoder in the stream's loop
    with all `s2` scalars left, at the word after the count (`s1 + 8`, `s0 - 1`); the buffer's capacity in `s3`. -/
def I64W (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ R .x8 ≠ 0 ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551448#64)) (16 * (R .x18).toNat)) ∧
    ∃ bc pi, HdW env top M0 M bc pi ∧ DW words (.stream bc pi (R .x18).toNat []) (R .x9 + 8#64) (R .x8 - 1#64) ∧
      (R .x18).toNat ≤ (R .x19).toNat ∧ (R .x19).toNat < 2 ^ 63 ∧
      env.Live M (M.getMem (top + 18446744073709551448#64)) (16 * (R .x18).toNat)

/-- Label 74 (pc 148): `MainT.ICp`'s facts; `HdW`; the decoder in the stream's loop with `a5` scalars left, `acc`
    read and copied to the buffer `s4`, at the reader `(a1, a2)`. -/
def ICpW (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    R .x14 = 1#64 ∧ R .x12 = R .x10 + R .x15 + R .x15 ∧ R .x15 ≠ 0 ∧ (R .x15).toNat ≤ (R .x18).toNat ∧
    (R .x11).toNat + 8 * (R .x12).toNat = (R .x9).toNat + 8 * (R .x8).toNat ∧ (R .x9).toNat ≤ (R .x11).toNat ∧
    (R .x11).toNat % 8 = 0 ∧ (R .x13).toNat + 16 * (R .x15).toNat = (R .x20).toNat + 8 + 16 * (R .x18).toNat) ∧
    ∃ bc pi acc, HdW env top M0 M bc pi ∧ DW words (.stream bc pi (R .x15).toNat acc) (R .x11) (R .x12) ∧
      EListAt M (R .x20) (acc.map Model.limbs) ∧ acc.length + (R .x15).toNat = (R .x18).toNat ∧
      (R .x18).toNat ≤ (R .x19).toNat ∧ (R .x19).toNat < 2 ^ 63 ∧ env.Live M (R .x20) (16 * (R .x18).toNat)

/-- Label 93 (pc 186): `MainT.I93`'s facts; `HdW`; the stream read into its buffer (`s4`, capacity `s3`, length
    `s2`); the decoder at the phases' count, at the reader `(a1, a0)`. -/
def I93W (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧ R .x10 ≠ 0 ∧
    0x10000000 ≤ (R .x11).toNat ∧ (R .x11).toNat % 8 = 0 ∧ (R .x11).toNat + 8 * (R .x10).toNat ≤ 0x20000000) ∧
    ∃ h : Head, HdW env top M0 M h.bytecode h.publicInput ∧ DW words (.phaseCount h) (R .x11) (R .x10) ∧
      StW env M (R .x20) (R .x19) (R .x18) h.stream

/-- Label 131 (pc 262), phase `k`: `MainT.IPh`'s facts; `HdW`; the stream in the frame; the decoder in the phases'
    loop with `ph - k` phases left, the `k` built (`PhW` at `P`), at the reader in memory; the outer capacity at
    `sp + 0x08`. -/
def IPhW (words : List Word) (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧ (R .x8).toNat = k ∧
    k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k) ∧
    ∃ h n acc, HdW env top M0 M h.bytecode h.publicInput ∧
      DW words (.phase h n acc) (M.getMem (top + 18446744073709551272#64)) (M.getMem (top + 18446744073709551280#64)) ∧
      n + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ acc.length = k ∧ StF env top M M h.stream ∧
      PhW env M (M.getMem (top + 18446744073709551248#64)) (loP top M) acc ∧ OutW env top M

/-- Label 168 (pc 336), path `i` of phase `k`: `MainT.IPa`'s facts; `HdW`; the stream; the decoder in the paths'
    loop, `q.acc` the `k` phases built (`PhW`), `q.pacc` the `i` paths built at `Q` (`PaW`), the paths' buffer `Q`
    allocated with capacity at `sp + 0x38`. -/
def IPaW (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M) ∧
    ∃ q, HdW env top M0 M q.head.bytecode q.head.publicInput ∧
      DW words (.path q) (M.getMem (top + 18446744073709551272#64)) (M.getMem (top + 18446744073709551280#64)) ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + i = (R .x20).toNat ∧
      q.acc.length = k ∧ q.pacc.length = i ∧ StF env top Mh M q.head.stream ∧
      PhW env Mh (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc ∧ OutW env top M ∧
      PaW env Mp (R .x8) (loQ R) q.pacc ∧
      QW env top R M

/-- Label 198 (pc 396), path `i`'s leaf copied: `MainT.ILe`'s facts; as `IPaW`, the decoder at the leaf's `s6` words
    at the reader `(s8, s9)`, the leaf index in `s2`, the leaf's buffer (`s5`, capacity `s7`) holding those words. -/
def ILeW (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R) ∧
    ∃ q idx pos, HdW env top M0 M q.head.bytecode q.head.publicInput ∧
      DecodeAt words (.leaf q idx (R .x22).toNat) pos (R .x24) (R .x25) ∧ R .x18 = BitVec.ofNat 64 idx ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat ∧
      q.acc.length = k ∧ q.pacc.length = i ∧ StF env top Mh M q.head.stream ∧
      PhW env Mh (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc ∧ OutW env top M ∧
      PaW env Mp (R .x8) (loQ R) q.pacc ∧
      QW env top R M ∧ WBufW env M (R .x21) (R .x23) (R .x22) ((words.drop pos).take (R .x22).toNat)

/-- Label 193 (pc 386), the leaf's copy loop: `MainT.ILf`'s facts; as `ILeW`, the first `w` words copied, `w` from
    the source `a2`. -/
def ILfW (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R ∧ R .x22 ≠ 0 ∧
    (R .x11).toNat = (R .x21).toNat + 8 * (R .x22).toNat ∧
    ∃ w, w < (R .x22).toNat ∧ (R .x12).toNat = (R .x24).toNat + 8 * w ∧ (R .x13).toNat = (R .x21).toNat + 8 * w) ∧
    ∃ q idx pos w, HdW env top M0 M q.head.bytecode q.head.publicInput ∧
      DecodeAt words (.leaf q idx (R .x22).toNat) pos (R .x24) (R .x25) ∧ R .x18 = BitVec.ofNat 64 idx ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat ∧
      q.acc.length = k ∧ q.pacc.length = i ∧ StF env top Mh M q.head.stream ∧
      PhW env Mh (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc ∧ OutW env top M ∧
      PaW env Mp (R .x8) (loQ R) q.pacc ∧
      QW env top R M ∧ (R .x12).toNat = (R .x24).toNat + 8 * w ∧ w ≤ (R .x22).toNat ∧
      WordsAt M (R .x21) ((words.drop pos).take w) ∧ (R .x22).toNat ≤ (R .x23).toNat ∧ (R .x23).toNat < 2 ^ 63 ∧
      env.Live M (R .x21) (8 * (R .x22).toNat) ∧ (R .x21).toNat % 8 = 0

/-- Label 219 (pc 438), `j` siblings left: `MainT.ISb`'s facts; as `IPaW`, the decoder in the siblings' loop with
    `j` left, `sacc` read into the siblings' buffer (`s11`, capacity `s9`, `s3` of them), at the reader in memory;
    the leaf (`s5`, capacity `s7`, `s6` words) and its index (`s2`); the leaf's buffer below the siblings'. -/
def ISbW (words : List Word) (k i j : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat) ∧
    (R .x24).toNat = j ∧ R .x24 ≠ 0 ∧ j ≤ (R .x19).toNat ∧
    (R .x26).toNat + 32 * j = (R .x27).toNat + 32 * (R .x19).toNat) ∧
    ∃ q idx leaf sacc, HdW env top M0 M q.head.bytecode q.head.publicInput ∧
      DW words (.sib q idx leaf j sacc) (M.getMem (top + 18446744073709551272#64))
        (M.getMem (top + 18446744073709551280#64)) ∧ R .x18 = BitVec.ofNat 64 idx ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat ∧
      q.acc.length = k ∧ q.pacc.length = i ∧ StF env top Mh M q.head.stream ∧
      PhW env Mh (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc ∧ OutW env top M ∧
      PaW env Mp (R .x8) (loQ R) q.pacc ∧
      QW env top R M ∧ WBufW env M (R .x21) (R .x23) (R .x22) (leaf.map BF64.toBitVec) ∧
      ArrayAt Layouts.Digest.byteSize DigestAt M (R .x27) (sacc.map Model.digestBits) ∧
      sacc.length + j = (R .x19).toNat ∧ (R .x19).toNat ≤ (R .x25).toNat ∧ (R .x25).toNat < 2 ^ 63 ∧
      env.Live M (R .x27) (32 * (R .x19).toNat) ∧
      ((R .x22).toNat = 0 ∨ (R .x19).toNat = 0 ∨ (R .x21).toNat + 8 * (R .x22).toNat ≤ (R .x27).toNat)

/-- The siblings loop's head with any number of siblings left. -/
def ISbAW (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ j, ISbW words k i j env ret top regs m R M

/-- Label 154 (pc 308), path `i` read: `MainT.IPs`'s facts; as `IPaW`, the decoder back in the paths' loop with the
    path pushed (`q.pacc`'s last, index `i`), its leaf (`s5`, capacity `s7`, `s6` words), siblings (`s11`, capacity
    `s9`, `s3` digests) and index (`s2`) in registers. -/
def IPsW (words : List Word) (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat)) ∧
    ∃ q o, HdW env top M0 M q.head.bytecode q.head.publicInput ∧
      DW words (.path q) (M.getMem (top + 18446744073709551272#64)) (M.getMem (top + 18446744073709551280#64)) ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths + 1 + i = (R .x20).toNat ∧
      q.acc.length = k ∧ StF env top Mh M q.head.stream ∧
      PhW env Mh (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc ∧ OutW env top M ∧ QW env top R M ∧
      (∃ ps, q.pacc = ps ++ [o] ∧ ps.length = i ∧ PaW env Mp (R .x8) (loQ R) ps) ∧
      R .x18 = BitVec.ofNat 64 o.leafIndex ∧ WBufW env M (R .x21) (R .x23) (R .x22) (o.leaf.map BF64.toBitVec) ∧
      DBufW env M (R .x27) (R .x25) (R .x19) o.path

/-- Label 117 (pc 234), phase `k`'s paths built: `MainT.IPe`'s facts; as `IPaW` with no path left and all `n` built
    (`PaW` at `Q = s0`). -/
def IPeW (words : List Word) (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, (Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧
    (M.getMem (top + 18446744073709551264#64)).toNat = k ∧ k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Ph env M0 Mh Mp M (M.getMem (top + 18446744073709551248#64)) (R .x8)
      (M.getMem (top + 18446744073709551240#64)).toNat k (R .x20).toNat (R .x20).toNat) ∧
    ∃ q, HdW env top M0 M q.head.bytecode q.head.publicInput ∧
      DW words (.path q) (M.getMem (top + 18446744073709551272#64)) (M.getMem (top + 18446744073709551280#64)) ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.paths = 0 ∧
      q.acc.length = k ∧ q.pacc.length = (R .x20).toNat ∧ StF env top Mh M q.head.stream ∧
      PhW env Mh (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc ∧ OutW env top M ∧
      PaW env Mp (R .x8) (loQ R) q.pacc ∧
      QW env top R M

/-- Label 237 (pc 474), every phase built: `MainT.I237`'s facts; `HdW`; the stream in registers (`s4`, capacity
    `s3`, length `s2`), the `ph` phases (`s1`) at `P`, capacity `a1`; the decoder at the leftover check, at the reader
    `(sp + 0x48, s0)`. -/
def I237W (words : List Word) : Inv := fun env ret top regs m R M =>
  ∃ M0, (Fr env ret top regs m M0 R M ∧ R .x8 = M.getMem (top + 18446744073709551280#64) ∧
    MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551248#64)) (24 * (R .x9).toNat) ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (R .x9).toNat (R .x9).toNat) ∧
    ∃ v : Decoded, HdW env top M0 M v.1 v.2.1 ∧ DW words (.done v) (M.getMem (top + 18446744073709551272#64)) (R .x8) ∧
      StW env M (R .x20) (R .x19) (R .x18) v.2.2.stream ∧ v.2.2.openings.length = (R .x9).toNat ∧
      PhW env M (M.getMem (top + 18446744073709551248#64)) 0 v.2.2.openings ∧ (R .x9).toNat ≤ (R .x11).toNat ∧
      (R .x11).toNat < 2 ^ 63 ∧ env.Live M (M.getMem (top + 18446744073709551248#64)) (24 * (R .x9).toNat)

/-- Label 254 (pc 508), the epilogue: `MainT.X254`, and `a0 = 0` exactly where `main` accepts. -/
def X254W (words : List Word) : Inv := fun env ret top regs m R M =>
  X254 env ret top regs m R M ∧ (R .x10 = 0 ↔ MainAcc words)

/-! ## The parts -/

section Parts

variable (env) (words : List Word) (p : Lprog (Op Reg) Reg) (i need : Nat)

/-- `S14W`: the bytecode's words, `Bytecode::new` (215). -/
def S14W : Prop := MPartW env words p i need 28 MainT.I14 [(56, I28W words)]

/-- `S28W`: `Bytecode::new`'s error (`a0 = 1`), or the bytecode moved, `Input::digest` (5) of the public input, the
    stream's `try_allocate_in`. -/
def S28W : Prop := MPartW env words p i need 56 (I28W words) [(128, I64W words), (508, X254W words)]

/-- `S64W`: the stream's copy loop's setup, or no elements. -/
def S64W : Prop := MPartW env words p i need 128 (I64W words) [(148, ICpW words), (186, I93W words)]

/-- `SCpW`: the stream's copy loop (labels 74 to 92). -/
def SCpW : Prop := MPartW env words p i need 148 (ICpW words) [(186, I93W words)]

/-- `S93W`: the number of phases, the outer `try_allocate_in`, the frame words' stores. -/
def S93W : Prop := MPartW env words p i need 186 (I93W words) [(262, IPhW words 0), (474, I237W words)]

/-- `SPhW`: phase `k`'s number of paths, their `try_allocate_in`. -/
def SPhW : Prop := ∀ k, MPartW env words p i need 262 (IPhW words k) [(336, IPaW words k 0), (234, IPeW words k)]

/-- `SPaW`: path `i`'s index and leaf length, the leaf's `try_allocate_in`, the copy's setup. -/
def SPaW : Prop :=
  ∀ k i', MPartW env words p i need 336 (IPaW words k i') [(386, ILfW words k i'), (396, ILeW words k i')]

/-- `SLfW`: the leaf's copy loop (labels 193 to 197). -/
def SLfW : Prop := ∀ k i', MPartW env words p i need 386 (ILfW words k i') [(396, ILeW words k i')]

/-- `SLeW`: the number of siblings, their `try_allocate_in`. -/
def SLeW : Prop :=
  ∀ k i', MPartW env words p i need 396 (ILeW words k i') [(438, ISbAW words k i'), (308, IPsW words k i')]

/-- `SSbW`: one sibling, `Input::digest` (5) into the result slot and `memcpy` into the siblings' buffer. -/
def SSbW : Prop :=
  ∀ k i' j, MPartW env words p i need 438 (ISbW words k i' (j + 1)) [(438, ISbW words k i' j), (308, IPsW words k i')]

/-- `SPsW`: path `i`'s header stored at `Q + 56 i`. -/
def SPsW : Prop :=
  ∀ k i', MPartW env words p i need 308 (IPsW words k i') [(336, IPaW words k (i' + 1)), (234, IPeW words k)]

/-- `SPeW`: phase `k`'s header stored at `P + 24 k`; the frame words reloaded after the last phase. -/
def SPeW : Prop := ∀ k, MPartW env words p i need 234 (IPeW words k) [(262, IPhW words (k + 1)), (474, I237W words)]

/-- `SFinW`: the leftover check, the `Proof` stored, `verify_execution` (214), the verdict. -/
def SFinW : Prop := MPartW env words p i need 474 (I237W words) [(508, X254W words)]

end Parts

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.verdict_of_mainAcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.verdict_of_mainAcc
