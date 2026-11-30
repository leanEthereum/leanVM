/-
  Rv64mc.Proof.MainWR.Defs

  `main`'s functional proof on the headline's inputs (`MainSpecWR`), with `verify_execution` called through the
  combined contract track P11 proves of `walk` (`WalkC.specAlCWB`: `PreAl ∧ PreT ∧ CtxB ∧ CtxF` to
  `Execution.PostC`). Its
  `CtxB` asks `walk`'s heap budget `NEXT + wB ≤ heapEnd` and the bytecode's block positions (`PosW`), which only
  `MainB`'s cuts carry (the decoder's budget `DB`, `BcW`), and only on an input of fewer than `maxInputWords` words
  that decodes. So on such an input the cuts are `MainW`'s and `MainB`'s together (`cj`), the parts are `MainB.MPartB`
  (no stopping set, every abort refuted) over them, and the call (`SFinWR`) takes `PreAl` from the `MainW` half and
  `CtxB` from the `MainB` half. On an input that does not decode, `MainW`'s parts are used as they are, with `SFinW`
  replaced by one that never calls `verify_execution` (`Proof/MainWR/SFinN.lean`).

  ## Main definitions

  * `cj`, the combined cuts `I28WR` to `I237WR`, `ISbAWR`
  * the combined parts `S14WR` to `SFinWR`

  ## Main results

  * `MainB.MCtxB.mctxW`
-/

import Rv64mc.Proof.MainW.Cuts
import Rv64mc.Proof.MainB.Cuts
import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkC.VerifyExecution

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.WalkT (Inv)
open Rv64mc.Proof.MainT (X254)
open Rv64mc.Proof.MainB (MPartB I14B I28B I64B ICpB I93B IPhB IPaB ILfB ILeB ISbB IPsB IPeB I237B)
open Rv64mc.Proof.MainW (I28W I64W ICpW I93W IPhW IPaW ILfW ILeW ISbW IPsW IPeW I237W X254W)

/-- `MainB`'s entry facts give `MainW`'s. -/
theorem _root_.Rv64mc.Proof.MainB.MCtxB.mctxW {env : Env} {words : List Word} {regs : Reg → Word}
    {m : MachineState} (h : MainB.MCtxB env words regs m) : MainW.MCtxW env words regs m :=
  ⟨h.1, h.2.2.2⟩

/-- **Two cuts at once.** -/
abbrev cj (I J : Inv) : Inv := fun env ret top regs m R M =>
  I env ret top regs m R M ∧ J env ret top regs m R M

/-! ## The combined cuts -/

section Cuts

variable (words : List Word)

abbrev I28WR : Inv := cj (I28W words) (I28B words)
abbrev I64WR : Inv := cj (I64W words) (I64B words)
abbrev ICpWR : Inv := cj (ICpW words) (ICpB words)
abbrev I93WR : Inv := cj (I93W words) (I93B words)
abbrev IPhWR (k : Nat) : Inv := cj (IPhW words k) (IPhB words k)
abbrev IPaWR (k i : Nat) : Inv := cj (IPaW words k i) (IPaB words k i)
abbrev ILfWR (k i : Nat) : Inv := cj (ILfW words k i) (ILfB words k i)
abbrev ILeWR (k i : Nat) : Inv := cj (ILeW words k i) (ILeB words k i)
abbrev ISbWR (k i j : Nat) : Inv := cj (ISbW words k i j) (ISbB words k i j)
abbrev IPsWR (k i : Nat) : Inv := cj (IPsW words k i) (IPsB words k i)
abbrev IPeWR (k : Nat) : Inv := cj (IPeW words k) (IPeB words k)
abbrev I237WR : Inv := cj (I237W words) (I237B words)

/-- The siblings loop's head with any number of siblings left, the same number in both halves. -/
def ISbAWR (k i : Nat) : Inv := fun env ret top regs m R M => ∃ j, ISbWR words k i j env ret top regs m R M

end Cuts

/-! ## The combined parts -/

section Parts

variable (env : Env) (words : List Word) (p : Lprog (Op Reg) Reg) (i need : Nat)

/-- `S14WR`: the bytecode's words, `Bytecode::new` (215). -/
def S14WR : Prop := MPartB env words p i need 28 (I14B words) [(56, I28WR words)]

/-- `S28WR`: `Bytecode::new`'s error (`a0 = 1`), or the bytecode moved, `Input::digest` (5), the stream's
    `try_allocate_in`. -/
def S28WR : Prop := MPartB env words p i need 56 (I28WR words) [(128, I64WR words), (508, X254W words)]

/-- `S64WR`: the stream's copy loop's setup, or no elements. -/
def S64WR : Prop := MPartB env words p i need 128 (I64WR words) [(148, ICpWR words), (186, I93WR words)]

/-- `SCpWR`: the stream's copy loop. -/
def SCpWR : Prop := MPartB env words p i need 148 (ICpWR words) [(186, I93WR words)]

/-- `S93WR`: the number of phases, the outer `try_allocate_in`. -/
def S93WR : Prop := MPartB env words p i need 186 (I93WR words) [(262, IPhWR words 0), (474, I237WR words)]

/-- `SPhWR`: phase `k`'s number of paths, their `try_allocate_in`. -/
def SPhWR : Prop :=
  ∀ k, MPartB env words p i need 262 (IPhWR words k) [(336, IPaWR words k 0), (234, IPeWR words k)]

/-- `SPaWR`: path `i`'s index and leaf length, the leaf's `try_allocate_in`, the copy's setup. -/
def SPaWR : Prop :=
  ∀ k i', MPartB env words p i need 336 (IPaWR words k i') [(386, ILfWR words k i'), (396, ILeWR words k i')]

/-- `SLfWR`: the leaf's copy loop. -/
def SLfWR : Prop := ∀ k i', MPartB env words p i need 386 (ILfWR words k i') [(396, ILeWR words k i')]

/-- `SLeWR`: the number of siblings, their `try_allocate_in`. -/
def SLeWR : Prop :=
  ∀ k i', MPartB env words p i need 396 (ILeWR words k i') [(438, ISbAWR words k i'), (308, IPsWR words k i')]

/-- `SSbWR`: one sibling, `Input::digest` (5) and `memcpy`. -/
def SSbWR : Prop :=
  ∀ k i' j, MPartB env words p i need 438 (ISbWR words k i' (j + 1))
    [(438, ISbWR words k i' j), (308, IPsWR words k i')]

/-- `SPsWR`: path `i`'s header stored. -/
def SPsWR : Prop :=
  ∀ k i', MPartB env words p i need 308 (IPsWR words k i') [(336, IPaWR words k (i' + 1)), (234, IPeWR words k)]

/-- `SPeWR`: phase `k`'s header stored; the frame words reloaded after the last phase. -/
def SPeWR : Prop :=
  ∀ k, MPartB env words p i need 234 (IPeWR words k) [(262, IPhWR words (k + 1)), (474, I237WR words)]

/-- `SFinWR`: the leftover check passed, the `Proof` stored, `verify_execution` (214), the verdict. -/
def SFinWR : Prop := MPartB env words p i need 474 (I237WR words) [(508, X254W words)]

end Parts

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainB.MCtxB.mctxW' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.MCtxB.mctxW
