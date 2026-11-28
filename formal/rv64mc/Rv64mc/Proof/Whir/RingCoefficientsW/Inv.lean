/-
  Rv64mc.Proof.Whir.RingCoefficientsW.Inv

  `RingCoefficientsT`'s cut invariants with values. Every cut holds `f`'s and `g`'s limbs (`Ins`, both allocated
  before the entry, so the function's stores into what it allocates and its callees' frames keep them), the
  coefficients' buffer (pointer at `top - 120`) and the powers' block `q` apart unless `g` is empty (`Sep`), and their
  contents: `cacc f g (8 - k)` at the passes' head (`OInvW`), the products appended so far in the products' loop
  (`MInvW`, `f_p`'s limbs in `x20`, `x21`), the powers raised so far in the powers' loop (`FInvW`), the whole
  `Model.ringCoefficientsRust f g` at the exit (`FinInvW`).

  ## Main definitions

  * `cptr`, `Ins`, `Sep`, `OInvW`, `MInvW`, `FInvW`, `FinInvW`

  ## Main results

  * `ins_call`, `ins_store`
-/

import Rv64mc.Proof.Whir.RingCoefficientsW.Model
import Rv64mc.Proof.Whir.RingCoefficientsT
import Rv64mc.Proof.Whir.RingTargetW.Psi

namespace Rv64mc.Proof.Whir.RingCoefficientsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Whir.RingCoefficientsT (OInv MInv FInv FinInv)
open Rv64mc.Proof.Whir.RingTargetW (elist_call elist_store)

/-- The coefficients' buffer pointer, at `top - 120`. -/
abbrev cptr (top : Word) (M : MachineState) : Word := M.getMem (top + 18446744073709551496#64)

/-- `f`'s and `g`'s limbs, at `a1` and `a2`. -/
def Ins (regs : Reg → Word) (f g : List E) (M : MachineState) : Prop :=
  EListAt M (regs .x11) (f.map Model.limbs) ∧ EListAt M (regs .x12) (g.map Model.limbs)

/-- The coefficients' buffer (its capacity at `top - 128`) apart from the powers' block, unless `g` is empty. -/
def Sep (top : Word) (n : Nat) (q : Word) (M : MachineState) : Prop :=
  n = 0 ∨ (cptr top M).toNat + 16 * (M.getMem (top + 18446744073709551488#64)).toNat ≤ q.toNat ∨
    q.toNat + 16 * n ≤ (cptr top M).toNat

/-- The passes' head with values, `k` left: `OInv`, `Ins`, `Sep`, the coefficients and the powers those of
    `cacc f g (8 - k)`. -/
def OInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (f g : List E) (q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m q k R M ∧ Ins regs f g M ∧ Sep top (regs .x13).toNat q M ∧
    EListAt M (cptr top M) ((cacc f g (8 - k)).1.map Model.limbs) ∧
    EListAt M q ((cacc f g (8 - k)).2.map Model.limbs)

/-- The products' loop head with values, `j` left: `MInv`, `Ins`, `Sep`, `f_p`'s limbs in `x20`, `x21`, the first
    `g.len - j` products appended. -/
def MInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (f g : List E) (q : Word) (k j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  MInv env ret top regs m q k j R M ∧ Ins regs f g M ∧ Sep top (regs .x13).toNat q M ∧
    R .x20 = (Model.limbs (f.getD (8 - k) 0)).1 ∧ R .x21 = (Model.limbs (f.getD (8 - k) 0)).2 ∧
    EListAt M (cptr top M) ((prodsPart (cacc f g (8 - k)) (f.getD (8 - k) 0) ((regs .x13).toNat - j)).map
      Model.limbs) ∧
    EListAt M q ((cacc f g (8 - k)).2.map Model.limbs)

/-- The powers' loop head with values, `j` left: `FInv`, `Ins`, `Sep`, the coefficients those of
    `cacc f g (9 - k)`, the first `g.len - j` powers raised. -/
def FInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (f g : List E) (q : Word) (k j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env ret top regs m q k j R M ∧ Ins regs f g M ∧ Sep top (regs .x13).toNat q M ∧
    EListAt M (cptr top M) ((cacc f g (9 - k)).1.map Model.limbs) ∧
    EListAt M q ((frobsPart (cacc f g (8 - k)).2 ((regs .x13).toNat - j)).map Model.limbs)

/-- The exit with values: `FinInv`, the coefficients `Model.ringCoefficientsRust f g`. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (f g : List E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FinInv env ret top regs m R M ∧ EListAt M (cptr top M) ((Model.ringCoefficientsRust f g).map Model.limbs)

variable {env : Env} {regs : Reg → Word} {f g : List E} {m M M' : MachineState}

/-- **`Ins` across a callee writing nothing of the caller's.** -/
theorem ins_call {t : Word} (h : Ins regs f g M) (hf : env.Frame t (fun _ => False) M M')
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hfl : f.length = 8) (hgn : g.length = (regs .x13).toNat)
    (hfm : (regs .x11).toNat + 128 ≤ (env.next M).toNat)
    (hgm : (regs .x12).toNat + 16 * (regs .x13).toNat ≤ (env.next M).toNat) : Ins regs f g M' :=
  ⟨elist_call h.1 hf hnx (by rw [List.length_map, hfl]; omega),
    elist_call h.2 hf hnx (by rw [List.length_map, hgn]; omega)⟩

/-- **`Ins` across a store at or above both.** -/
theorem ins_store {b v : Word} (h : Ins regs f g M) (hfl : f.length = 8) (hgn : g.length = (regs .x13).toNat)
    (hfm : (regs .x11).toNat + 128 ≤ b.toNat) (hgm : (regs .x12).toNat + 16 * (regs .x13).toNat ≤ b.toNat) :
    Ins regs f g (M.setMem b v) :=
  ⟨elist_store h.1 (by rw [List.length_map, hfl]; omega), elist_store h.2 (by rw [List.length_map, hgn]; omega)⟩

end Rv64mc.Proof.Whir.RingCoefficientsW
