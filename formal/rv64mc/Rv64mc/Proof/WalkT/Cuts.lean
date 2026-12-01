/-
  Rv64mc.Proof.WalkT.Cuts

  The states at which `walk`'s proof is cut, and the statement of each part between two cuts, so that the parts
  are proved independently against fixed interfaces. Template label `k` is program counter `2 k`; the stack pointer
  is `sp top = top - 1264`, so the frame word `sp + o` is `top + (2^64 - 1264 + o)`, written as that literal.

  Frame objects: the transcript at `sp + 0x98` (`tr`), the `Layout` at `sp + 0x200` (`lay`, 192 bytes), the
  callees' result slot at `sp + 0x2c0` (`slot`), the root at `sp + 0x380`, the column claims' header at
  `sp + 0x3c8`, the stack claims' header at `sp + 0x458` (`scl`).

  Every state after `Transcript::new` keeps `K`: the stack pointer, the result's address in `s0`, `BaseM` and the
  proof's openings (`OpeningsT`, for `verify_stacked_opening` (66)). A part (`Part`) is total from its first cut,
  given that the run is total from each of its end cuts; `Goes` is "total from every state of an invariant at a
  program counter". The parts, in program order (first cut, end cuts):

  * `S0`: `I14` (28, the prologue done) to `I23` (46, after `Transcript::new`)
  * `S1`: `I23` to `I73` (146, before `build_layout`), `X201`
  * `P45` (around `build_layout` (45)): `I73` to `I85` (170, its `Layout` at `slot`), `X201`
  * `S2`: `I85` to `I129` (258, before `verify_bus_balance`), `X236`
  * `P48` (around `verify_bus_balance` (48)): `I129` to `I138` (276, its result at `slot`), `X236`
  * `S3`: `I138` to `I252` (504, after `powers`), `X192`
  * `S4` (around `table_sumcheck` (54)): `I252` to `I285` (570, its rows at `slot` unless `Err`), `X192`
  * `S5`: `I285` to `I524` (1048, before `verify_keccak`), `X192`
  * `S6` (around `verify_keccak` (60)): `I524` to `I541` (1082, its result at `slot`), `X192`
  * `S7`: `I541` to `I661` (1322, before `extend_desugared`), `X192`
  * `S8` (around `extend_desugared` (64)): `I661` to `I665` (1330, the stack claims extended), `X192`
  * `S9`: `I665` to `I691` (1382, the stack claims' slice, before `verify_stacked_opening`), `X192`
  * `P66` (around `verify_stacked_opening` (66)): `I691` to `I702` (1404, `Ok`), `X712`
  * `S10`: `I702` to `X712` (1424: `finish`, the `Summary` stored or an error)
  * exits: `X712` to `X192` (384, the stack claims dropped), `X192` to `X236` (472, the bus forms dropped),
    `X236` to `X201` (402, the `Layout` dropped), `X201` to the return (`ret_ok`, `Exit.lean`).

  `LayW`, `BlkW` and `ClaimsW`, `BusResW` are word for word `build_layout`'s `LayT`, `BlkV` and
  `verify_bus_balance`'s `ClaimsT`, `ResOk` body (`Proof/Layout/BuildLayoutT/Base.lean`,
  `Proof/Bus/BusBalT/Base.lean`, on their tracks' branches, not yet merged), so that their posts plug in by `rfl`.

  ## Main definitions

  * `Inv`, `Goes`, `Part`, `K`, `G`, `Hdr`, `LayW`, `BlkW`, `ClaimsW`, `BusResW`, `ClaimsV`, `RowsV`, `Scl`
  * the cuts `I14`, `I23`, `I73`, `I85`, `I129`, `I138`, `I252`, `I285`, `I524`, `I541`, `I661`, `I665`, `I691`,
    `I702` and the exits `X712`, `X192`, `X236`, `X201`
  * the part statements `S0` to `S10`, `P45`, `P48`, `P66`, `E712`, `E192`, `E236`
-/

import Rv64mc.Proof.WalkT.Base
import Rv64mc.Proof.Layout.TablesBaseT
import Rv64mc.Proof.Bus.TableSumcheckT.Base
import Rv64mc.Proof.Bus.GkrT.Base
import Rv64mc.Proof.Keccak.VerifyKeccakT.Base
import Rv64mc.Proof.Whir.EvaluateBasisT
import Rv64mc.Proof.Runtime.ExtendDesugaredT.Parts

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.FormReprT (FormsT)
open Rv64mc.Proof.Layout.TablesBaseT (TabT)
open Rv64mc.Proof.Bus.TableSumcheckT (BusFormsT RowsT)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)

/-! ## Cuts and parts -/

/-- A cut's state predicate, of the entry's `env`, `ret`, `top`, registers and memory and the state's `R`, `M`. -/
abbrev Inv := Env → Word → Word → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop

/-- **The run is total from every state of `I` at program counter `pc`** of function `i`, below `rest`. -/
def Goes (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (pc : Nat) (I : Inv) : Prop :=
  ∀ R M, I env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

/-- **A part of `walk`**, function `i` of `p` with `need` bytes of stack: from `I` at `pc`, given the entry's facts
    and that the run is total from each end cut `(pc', I')` of `outs` or ends at the guest's abort. -/
def Part (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : Inv) (outs : List (Nat × Inv)) :
    Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Ctx env top regs m → (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 o.2) →
    Goes env p i Q ret top rest regs m pc I

/-! ## The objects the cuts name -/

/-- `build_layout`'s `BlkV`: a vector of `BusBlock`s at `v` (48 bytes each), each one's coordinates a `Vec<Form>`. -/
def BlkW (env : Env) (m : MachineState) (v : Word) : Prop :=
  VecT env m v 48 ∧ ∀ j, j < (vecLen m v).toNat → VecFormT env m (vecPtr m v + BitVec.ofNat 64 (48 * j))

/-- `build_layout`'s `LayT`: the `Layout` at `a`, its six tables `TabT`, its bus blocks `BlkW`, its placements and log
    heights vectors, its bytecode pointer `bc` and `log_memory` `lm`. -/
def LayW (env : Env) (m : MachineState) (a bc lm : Word) (nh : Nat) : Prop :=
  (VecT env m a 80 ∧ vecCap m a = 6#64 ∧ vecLen m a = 6#64 ∧ ∀ i, i < 6 → TabT env m (vecPtr m a) i) ∧
    BlkW env m (a + 24#64) ∧ BlkW env m (a + 48#64) ∧ BlkW env m (a + 72#64) ∧ VecT env m (a + 96#64) 24 ∧
    (VecT env m (a + 120#64) 8 ∧ (vecLen m (a + 120#64)).toNat = nh) ∧ m.getMem (a + 144#64) = bc ∧
    m.getMem (a + 152#64) = lm

/-- `verify_bus_balance`'s `ClaimsT`: a vector of 48-byte `ColumnClaim`s at `a`, each one's point a `Vec<E>`. -/
def ClaimsW (env : Env) (m : MachineState) (a : Word) : Prop :=
  VecT env m a 48 ∧ ∀ j, j < (vecLen m a).toNat → VecT env m (vecPtr m a + BitVec.ofNat 64 (48 * j)) 16

/-- `verify_bus_balance`'s `ResOk` but the niche: the claims, the bytecode point, the point, the forms, the totals. -/
def BusResW (env : Env) (m : MachineState) (a : Word) : Prop :=
  ClaimsW env m a ∧ VecT env m (a + 24#64) 16 ∧ VecT env m (a + 48#64) 16 ∧
    (VecT env m (a + 72#64) 24 ∧ BusFormsT env m (vecPtr m (a + 72#64)) (vecLen m (a + 72#64)).toNat) ∧
    VecT env m (a + 96#64) 16

/-- **The column claims, a vector held as words**: capacity `c`, pointer `q`, length `l`; its buffer `BufT`, the length
    at most the capacity, each claim's point (`+ 0`) a `Vec<E>`. -/
def ClaimsV (env : Env) (m : MachineState) (c q l : Word) : Prop :=
  BufT env m c q 48 ∧ l.toNat ≤ c.toNat ∧ c.toNat * 48 < 2 ^ 63 ∧
    ∀ j, j < l.toNat → VecT env m (q + BitVec.ofNat 64 (48 * j)) 16

/-- **`table_sumcheck`'s rows, held as words** (pointer `q`, length `n`): each row's point (`+ 0`) and values (`+ 24`)
    a `Vec<E>`. -/
def RowsV (env : Env) (m : MachineState) (q n : Word) : Prop :=
  ∀ j, j < n.toNat → VecT env m (q + BitVec.ofNat 64 (48 * j)) 16 ∧ VecT env m (q + BitVec.ofNat 64 (48 * j + 24)) 16

/-- **The stack claims' slice** (pointer `q`, count `n`) in a buffer of capacity `c` (80-byte `(StackWeight, E)`s):
    the buffer `BufT`, `n` at most `c`, each claim's weight `WeightT` owned at `s`. -/
def Scl (env : Env) (m : MachineState) (s c q n : Word) : Prop :=
  BufT env m c q 80 ∧ n.toNat ≤ c.toNat ∧ c.toNat * 80 < 2 ^ 63 ∧
    ∀ j, j < n.toNat → WeightT env m s (q + BitVec.ofNat 64 (80 * j))

/-- **What every state after `Transcript::new` keeps** (`K`): the stack pointer, the result's address in `s0`,
    `BaseM`, the proof's openings. -/
def K (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ BaseM env ret top regs m M ∧ OpeningsT env M (regs .x13)

/-- The `Layout` at `sp + 0x200` built from the argument's bytecode (some `log_memory`), its `stack_log` (the word at
    `sp + 0x2a8`) from `16` to `30`. -/
def LayS (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  (∃ lm, LayW env M (top + 18446744073709550864#64) (regs .x11) lm 6) ∧
    16 ≤ (M.getMem (top + 18446744073709551032#64)).toNat ∧ (M.getMem (top + 18446744073709551032#64)).toNat ≤ 30

/-- The words later parts read from `sp + 0x40` on, as `S3` stores them: `log_inv_rate` (`sp + 0x68`) from `1` to `4`;
    the out-of-domain point (`sp + 0x50`, `0x58`, `0x60`: capacity, pointer, length) `VecOk`; the bus forms (pointer
    `sp + 0x78`, count `sp + 0x80`) `BusFormsT`, and a buffer for their drop. -/
def W3 (env : Env) (top : Word) (M : MachineState) : Prop :=
  1 ≤ (M.getMem (top + 18446744073709550456#64)).toNat ∧ (M.getMem (top + 18446744073709550456#64)).toNat ≤ 4 ∧
    VecOk env M (M.getMem (top + 18446744073709550432#64)) (M.getMem (top + 18446744073709550440#64))
      (M.getMem (top + 18446744073709550448#64)) ∧
    BusFormsT env M (M.getMem (top + 18446744073709550472#64)) (M.getMem (top + 18446744073709550480#64)).toNat ∧
    BufT env M (M.getMem (top + 18446744073709550480#64)) (M.getMem (top + 18446744073709550472#64)) 24

/-- **The memory part of `K`, `LayS` and `W3`.** -/
def G (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ OpeningsT env M (regs .x13) ∧ LayS env top regs M ∧ W3 env top M

/-- The stack claims' header: the 24 bytes at `sp + 0x458`. -/
def Hdr (top b : Word) : Prop := InRange (top + 18446744073709551464#64) 24 b

/-! ## The cuts -/

/-- Step 14 (pc 28), the prologue done: the stack pointer, the arguments, the saved slots. -/
def I14 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧
    Mem env ret top regs m M

/-- Step 23 (pc 46), after `Transcript::new`: `K`, the bytecode in `s3`, the public input in `s6`, `BcT`. -/
def I23 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x19 = regs .x11 ∧ R .x22 = regs .x12 ∧ BcT env M top (regs .x11)

/-- Step 73 (pc 146), before `build_layout`: as `I23`, the six rows' buffer (`s1`, 48 bytes) in a window and
    8-byte aligned, `log_inv_rate` (`s2`) from `1` to `4`; `log_memory` (`s4`) any. -/
def I73 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x19 = regs .x11 ∧ R .x22 = regs .x12 ∧ BcT env M top (regs .x11) ∧
    InWin env (R .x9) 48 ∧ (R .x9).toNat % 8 = 0 ∧ 1 ≤ (R .x18).toNat ∧ (R .x18).toNat ≤ 4

/-- Step 85 (pc 170), `build_layout` returned `Ok`: the `Layout` at `sp + 0x2c0` (`LayW`, its first three words in
    `s5`, `s4`, `s3`), the public input, `BcT`, `log_inv_rate`. -/
def I85 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ BcT env M top (regs .x11) ∧ 1 ≤ (R .x18).toNat ∧
    (R .x18).toNat ≤ 4 ∧ R .x21 = M.getMem (top + 18446744073709551056#64) ∧
    R .x20 = M.getMem (top + 18446744073709551064#64) ∧ R .x19 = M.getMem (top + 18446744073709551072#64) ∧
    M.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 ∧
    ∃ lm, LayW env M (top + 18446744073709551056#64) (regs .x11) lm 6

/-- Step 129 (pc 258), before `verify_bus_balance`: the public input, `log_inv_rate`, the `Layout` (`LayS`), `BcT`,
    the out-of-domain point (`s8`, `s5`, `s4`: capacity, pointer, length) `VecOk`; its value (`s11`, `s9`) any. -/
def I129 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ 1 ≤ (R .x18).toNat ∧ (R .x18).toNat ≤ 4 ∧ LayS env top regs M ∧
    BcT env M top (regs .x11) ∧ VecOk env M (R .x24) (R .x21) (R .x20)

/-- Step 138 (pc 276), `verify_bus_balance` returned `Ok`: as `I129` but `BcT`, and its result at `sp + 0x2c0`
    (`BusResW`), the claims' capacity, pointer and length in `s7`, `a2`, `a1`. -/
def I138 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ 1 ≤ (R .x18).toNat ∧ (R .x18).toNat ≤ 4 ∧ LayS env top regs M ∧
    VecOk env M (R .x24) (R .x21) (R .x20) ∧ R .x23 = M.getMem (top + 18446744073709551056#64) ∧
    R .x12 = M.getMem (top + 18446744073709551064#64) ∧ R .x11 = M.getMem (top + 18446744073709551072#64) ∧
    M.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 ∧
    BusResW env M (top + 18446744073709551056#64)

/-- Step 252 (pc 504), after `powers`: the public input in `s6`, the transcript in `s5`, the `Layout`, `W3`, the
    claims (capacity `s7`, pointer `sp + 0x90`, length `sp + 0x70`) `ClaimsV`, the bus point (pointer `s2`, length
    `sp + 0x88`) `VecOk`, the totals (`s9`, `s10`) `VecOk`, the powers' vector at `sp + 0x3b0` `VecT`, its length
    `n_constraints + 3`;
    `n_constraints` (`s8`) any. -/
def I252 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ R .x21 = tr top ∧ LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M (R .x23) (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) ∧
    (∃ c, VecOk env M c (R .x18) (M.getMem (top + 18446744073709550488#64))) ∧
    (∃ c, VecOk env M c (R .x25) (R .x26)) ∧ VecT env M (top + 18446744073709551296#64) 16 ∧
    M.getMem (top + 18446744073709551312#64) = R .x24 + 3#64

/-- Step 285 (pc 570), `table_sumcheck` returned: the public input, the `Layout`, `W3`, the claims `ClaimsV` (as in
    `I252`), and unless its result's first word is the niche `-1`, its rows `RowsT` at `sp + 0x2c0`, allocated after
    the claims' buffer. -/
def I285 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M (R .x23) (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) ∧
    (M.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      ∃ M0, BufT env M0 (R .x23) (M.getMem (top + 18446744073709550496#64)) 48 ∧
        RowsT env M0 M (top + 18446744073709551056#64))

/-- Step 524 (pc 1048), before `verify_keccak`: the `Layout`, `W3`, the column claims' vector at `sp + 0x3c8`
    `ClaimsV` with its length in `s6`, two more than the word at `sp + 0x70`, the rows (pointer `sp + 0x30`, count
    `sp + 0x28`) `RowsV`, `a3 = 5`. -/
def I524 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      (M.getMem (top + 18446744073709551336#64)) ∧ R .x22 = M.getMem (top + 18446744073709551336#64) ∧
    RowsV env M (M.getMem (top + 18446744073709550400#64)) (M.getMem (top + 18446744073709550392#64)) ∧
    R .x13 = 5#64 ∧ M.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709550464#64) + 2#64

/-- Step 541 (pc 1082), `verify_keccak` returned: as `I524` but the rows, and its result at `sp + 0x2c0`
    (`VerifyKeccakT.ResOk`); the stream offset before it (`s3`) any. -/
def I541 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      (M.getMem (top + 18446744073709551336#64)) ∧ R .x22 = M.getMem (top + 18446744073709551336#64) ∧
    Keccak.VerifyKeccakT.ResOk env M (top + 18446744073709551056#64) ∧
    M.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709550464#64) + 2#64

/-- Step 661 (pc 1322), before `extend_desugared`: the `Layout`, `W3`; the stack claims' vector at `sp + 0x458`
    (`VecT`, capacity and length `1`, its claim's weight `WeightT`); the iterator at `sp + 0x2c0` over the column
    claims (`ClaimsV` of `n` claims from `q`, `Away` from the stack claims) with the `Layout`; the stream offsets
    (`s3`, `s4`) any. -/
def I661 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ LayS env top regs M ∧ W3 env top M ∧
    (VecT env M (top + 18446744073709551464#64) 80 ∧ vecCap M (top + 18446744073709551464#64) = 1#64 ∧
      vecLen M (top + 18446744073709551464#64) = 1#64 ∧
      WeightT env M (sp top) (vecPtr M (top + 18446744073709551464#64))) ∧
    ∃ c q n : Word, ClaimsV env M c q n ∧ M.getMem (top + 18446744073709551056#64) = q ∧
      M.getMem (top + 18446744073709551064#64) = q + BitVec.ofNat 64 (48 * n.toNat) ∧
      M.getMem (top + 18446744073709551072#64) = top + 18446744073709550864#64 ∧
      Runtime.ExtendDesugaredT.Away M (top + 18446744073709551464#64) q (48 * n.toNat)

/-- Step 665 (pc 1330), `extend_desugared` returned: the `Layout`, `W3`, the stack claims' vector at `sp + 0x458`
    `VecT`, each of its claims' weight `WeightT` (`Scl`); and a memory `M0` where `G` holds that `M` changes only in
    the header (`Hdr`), the stack below `sp`, what was allocated since and `NEXT`, with the buffer allocated since
    `M0` when it has room: what lets `S9`'s store into the buffer keep `K`, `LayS` and `W3`. -/
def I665 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ LayS env top regs M ∧ W3 env top M ∧ VecT env M (top + 18446744073709551464#64) 80 ∧
    Scl env M (sp top) (vecCap M (top + 18446744073709551464#64)) (vecPtr M (top + 18446744073709551464#64))
      (vecLen M (top + 18446744073709551464#64)) ∧
    ∃ M0, G env ret top regs m M0 ∧ env.Frame (sp top) (Hdr top) M0 M ∧
      ((vecLen M (top + 18446744073709551464#64)).toNat < (vecCap M (top + 18446744073709551464#64)).toNat →
        (env.next M0).toNat ≤ (vecPtr M (top + 18446744073709551464#64)).toNat)

/-- Step 691 (pc 1382), before `verify_stacked_opening`: the `Layout`, `W3`, the stack claims' slice (pointer `s5`,
    count `s6`, capacity at `sp + 0x458`) `Scl`, `s7 = -1`; the stream offsets (`s3`, `s4`) any. -/
def I691 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ LayS env top regs M ∧ W3 env top M ∧
    Scl env M (sp top) (vecCap M (top + 18446744073709551464#64)) (R .x21) (R .x22) ∧
    R .x23 = 18446744073709551615#64

/-- Step 702 (pc 1404), `verify_stacked_opening` returned `Ok`: `BaseM` (for `finish`), the `Layout`, `W3`,
    `s7 = -1`. -/
def I702 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ BaseM env ret top regs m M ∧ LayS env top regs M ∧ W3 env top M ∧
    R .x23 = 18446744073709551615#64

/-- The exit at step 201 (pc 402), the epilogue: the stack pointer, `Mem`. -/
def X201 : Inv := fun env ret top regs m R M => R .x2 = sp top ∧ Mem env ret top regs m M

/-- The exit at step 236 (pc 472), the `Layout`'s drop: as `X201`, and the `Layout` at `sp + 0x200`. -/
def X236 : Inv := fun env ret top regs m R M =>
  X201 env ret top regs m R M ∧ ∃ lm, LayW env M (top + 18446744073709550864#64) (regs .x11) lm 6

/-- The exit at step 192 (pc 384), the bus forms' drop: as `X236`, and their buffer (`sp + 0x78`, `sp + 0x80`). -/
def X192 : Inv := fun env ret top regs m R M =>
  X236 env ret top regs m R M ∧
    BufT env M (M.getMem (top + 18446744073709550480#64)) (M.getMem (top + 18446744073709550472#64)) 24

/-- The exit at step 712 (pc 1424), the stack claims' drop: as `X192`. -/
def X712 : Inv := X192

/-! ## The parts -/

/-- `S0`: through `Transcript::new`. -/
def S0 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := Part env p i need 28 I14 [(46, I23)]

/-- `S1`: the announced words, their checks, the rows' copy. -/
def S1 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 46 I23 [(146, I73), (402, X201)]

/-- `P45`: around `build_layout` (45), its result's tag and the `Err` exit. -/
def P45 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 146 I73 [(170, I85), (402, X201)]

/-- `S2`: the `Layout` moved, `stack_log`'s check, the root, `read_ood`. -/
def S2 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 170 I85 [(258, I129), (472, X236)]

/-- `P48`: around `verify_bus_balance` (48), its result's tag and the `Err` exit. -/
def P48 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 258 I129 [(276, I138), (472, X236)]

/-- `S3`: the bus result's words stored, `n_constraints`, the grind, `xi`, `powers`. -/
def S3 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 276 I138 [(504, I252), (384, X192)]

/-- `S4`: the powers' split, `dot`, `table_sumcheck` (54). -/
def S4 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 504 I252 [(570, I285), (384, X192)]

/-- `S5`: the column claims' loop, the public input's binding (two `multilinear_eval::<K>` (59) claims). -/
def S5 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 570 I285 [(1048, I524), (384, X192)]

/-- `S6`: `verify_keccak` (60). -/
def S6 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 1048 I524 [(1082, I541), (384, X192)]

/-- `S7`: the outputs' claim, `ring_switch` (61), the placed ring claim boxed, the iterator. -/
def S7 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 1082 I541 [(1322, I661), (384, X192)]

/-- `S8`: `extend_desugared` (64). -/
def S8 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 1322 I661 [(1330, I665), (384, X192)]

/-- `S9`: the out-of-domain claim pushed. -/
def S9 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 1330 I665 [(1382, I691), (384, X192)]

/-- `P66`: around `verify_stacked_opening` (66), its result and the `Err` exit. -/
def P66 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 1382 I691 [(1404, I702), (1424, X712)]

/-- `S10`: `finish`, the `Summary` stored or an error. -/
def S10 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 1404 I702 [(1424, X712)]

/-- `E712`: the stack claims dropped. -/
def E712 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := Part env p i need 1424 X712 [(384, X192)]

/-- `E192`: the bus forms dropped. -/
def E192 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := Part env p i need 384 X192 [(472, X236)]

/-- `E236`: the `Layout` dropped. -/
def E236 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := Part env p i need 472 X236 [(402, X201)]

end Rv64mc.Proof.WalkT
