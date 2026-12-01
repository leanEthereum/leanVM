/-
  Rv64mc.Proof.Whir.NovelBasisW.Inv

  `NovelBasisT`'s invariants with values: `what`'s words kept (`Cts`), the basis's words at its pointer, as many as
  its length, and the rest of `Model.novelBasisLoop` from it equal to the whole loop from `[1]`; the products'
  buffer holding the first products (`IInvW`) or all of them (`AInvW`). The words are kept by a callee's frame
  (`words_call`) and by a store outside them (`words_store`).

  ## Main definitions

  * `Cts`, `FinInvW`, `OInvW`, `AInvW`, `IInvW`

  ## Main results

  * `words_call`, `words_store`
-/

import Rv64mc.Proof.Whir.NovelBasisT
import Rv64mc.Proof.Whir.NovelBasisW.Model
import Rv64mc.Proof.Runtime.WBufW

namespace Rv64mc.Proof.Whir.NovelBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.NovelBasisT

/-- Words below `NEXT`, kept by a callee's frame whose `out` misses them. -/
theorem words_call {env : Env} {M X : MachineState} {t a : Word} {out : Word → Prop} {ws : List Word}
    (h : WordsAt M a ws) (hf : env.Frame t out M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hl : a.toNat + 8 * ws.length ≤ (env.next M).toNat) (hout : ∀ b, InRange a (8 * ws.length) b → ¬ out b) :
    WordsAt X a ws :=
  h.keep (hf.keeps_live hnx hl hout)

/-- Words kept by a store outside them. -/
theorem words_store {M : MachineState} {a c v : Word} {ws : List Word} (h : WordsAt M a ws)
    (hc : c.toNat < a.toNat ∨ a.toNat + 8 * ws.length ≤ c.toNat) : WordsAt (M.setMem c v) a ws :=
  h.keep (Keeps.setMem fun hr => by unfold InRange at hr; omega)

/-- The values every part carries, `k` values of `what` left: `what`'s words at `a1`, the basis `bs` at the pointer
    of its header (`top - 128`), as many as its length (`top - 120`), and the loop from `[1]` the loop from `bs` over
    the values left. -/
def Cts (regs : Reg → Word) (top : Word) (what : List K) (k : Nat) (bs : List K) (M : MachineState) : Prop :=
  WordsAt M (regs .x11) (kWords what) ∧ WordsAt M (M.getMem (top + 18446744073709551488#64)) (kWords bs) ∧
    bs.length = (M.getMem (top + 18446744073709551496#64)).toNat ∧
    Model.novelBasisLoop (regs .x13).toNat what [1] =
      Model.novelBasisLoop (regs .x13).toNat (what.drop (what.length - k)) bs

/-- The exit with values: `FinInv`, the basis the whole loop's, at its pointer. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (what : List K) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FinInv env ret top regs m R M ∧ ∃ bs : List K,
    WordsAt M (M.getMem (top + 18446744073709551488#64)) (kWords bs) ∧
    bs.length = (M.getMem (top + 18446744073709551496#64)).toNat ∧
    Model.novelBasisLoop (regs .x13).toNat what [1] = bs

/-- The outer loop's head with values. -/
def OInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (what : List K) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m k R M ∧ ∃ bs : List K, Cts regs top what k bs M

/-- After the products with values: the value `v` in `x20`, the basis short, the products' buffer `x22` holding
    them all. -/
def AInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (what : List K) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  AInv env ret top regs m k R M ∧ ∃ (bs : List K) (v : K), Cts regs top what k bs M ∧
    what[what.length - k]? = some v ∧ ¬ (regs .x13).toNat ≤ bs.length ∧
    WordsAt M (R .x22) (kWords (bs.map (· * v)))

/-- The products' loop head with values, `j` left: the first `n - j` products in the buffer. -/
def IInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (what : List K) (k j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m k j R M ∧ ∃ (bs : List K) (v : K), Cts regs top what k bs M ∧
    what[what.length - k]? = some v ∧ R .x20 = v.toBitVec ∧ ¬ (regs .x13).toNat ≤ bs.length ∧
    WordsAt M (R .x22) (kWords ((bs.take (bs.length - j)).map (· * v)))

end Rv64mc.Proof.Whir.NovelBasisW
