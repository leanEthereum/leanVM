/-
  Rv64mc.Proof.MainB.BcWalk

  The bytecode `main` hands `verify_execution`, as `walk`'s `CtxB` reads it (`BcW.walk`): `BcW` at the memory `M0`
  where the bytecode was moved to `a` (`Bytecode::new`'s functional post and `BPos`) is kept by any later memory that
  keeps every word below `M0`'s `NEXT` and the bytecode's 64 bytes (`BcW.keep`), and its `BPos` is `PosW` at any
  stack top (`BytecodeNewB.BPos.posW`). Every position lies in a buffer below `NEXT` (`BPos`, the blocks' `BlocksT`),
  so no word of the stack is needed (`bPos_grow`).

  ## Main results

  * `bPos_grow`, `BcW.keep`, `BcW.walk`
-/

import Rv64mc.Proof.MainB.Cuts
import Rv64mc.Proof.Bytecode.BytecodeNewPartsB
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.Bytecode.BytecodeNewB (BPos EPos)
open Rv64mc.Proof.WalkT (BcT)
open Rv64mc.Proof.MainT (Grow)

variable {env : Env}

/-- **`BPos` kept** by a memory keeping every word below `NEXT`, `NEXT` no lower: the blocks' headers and their
    elements lie below `NEXT`. -/
theorem bPos_grow {lo bound n : Nat} {M X : MachineState} {A : Word} (h : BPos env lo bound M A n)
    (hb : BlocksT env M A n) (hlo : lo % 8 = 0) (hA : n = 0 ∨ A.toNat + 24 * n ≤ (env.next M).toNat)
    (hG : Grow env M X) : BPos env lo bound X A n := by
  intro j hj e he
  have hA' : A.toNat + 24 * n ≤ (env.next M).toNat := hA.resolve_left (by omega)
  have hB := (env.next M).isLt
  have ea : ∀ c, c < 24 → (A + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat = A.toNat + 24 * j + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hp : vecPtr X (A + BitVec.ofNat 64 (24 * j)) = vecPtr M (A + BitVec.ofNat 64 (24 * j)) :=
    hG.2 (A + BitVec.ofNat 64 (24 * j) + 8#64) (by rw [ea 8 (by omega)]; omega)
  have hl : vecLen X (A + BitVec.ofNat 64 (24 * j)) = vecLen M (A + BitVec.ofNat 64 (24 * j)) :=
    hG.2 (A + BitVec.ofNat 64 (24 * j) + 16#64) (by rw [ea 16 (by omega)]; omega)
  rw [hl] at he
  rw [hp]
  obtain ⟨⟨-, ⟨-, -, hBf, -⟩, hcl⟩, -⟩ := hb j hj
  have hcl' : (vecLen M (A + BitVec.ofNat 64 (24 * j))).toNat ≤
      (M.getMem (rvCapAt (A + BitVec.ofNat 64 (24 * j)))).toNat := by
    rw [show rvCapAt (A + BitVec.ofNat 64 (24 * j)) = A + BitVec.ofNat 64 (24 * j) from BitVec.add_zero _,
      ← Runtime.ReserveT.vecCap_eq]; exact hcl
  change BufT env M _ (vecPtr M (A + BitVec.ofNat 64 (24 * j))) 32 at hBf
  obtain ⟨-, hL, -⟩ := hBf.resolve_left (by omega)
  unfold Env.Live at hL
  have eq : ∀ c, c < 32 → (vecPtr M (A + BitVec.ofNat 64 (24 * j)) + BitVec.ofNat 64 (32 * e) +
      BitVec.ofNat 64 c).toNat = (vecPtr M (A + BitVec.ofNat 64 (24 * j))).toNat + 32 * e + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  exact Bytecode.BytecodeNewB.EPos.keep (h j hj e he) hlo (hG.2 _ (by rw [eq 16 (by omega)]; omega))
    (hG.2 _ (by rw [eq 24 (by omega)]; omega)) (fun b _ hb => hG.2 b hb) hG.1

/-- **`BcW` kept** by a memory keeping every word below `M0`'s `NEXT` and the bytecode's 64 bytes. -/
theorem BcW.keep {t a : Word} {M0 M : MachineState} (hB : BcW env M0 a) (hbc : BcT env M0 t a)
    (hG : Grow env M0 M)
    (hby : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 64 → M.getMem b = M0.getMem b) : BcW env M a := by
  obtain ⟨⟨bc, hb⟩, hpos⟩ := hB
  obtain ⟨-, ha8, ho, hv, hbl⟩ := hbc
  have h64 : a.toNat + 64 < 2 ^ 64 := ho.2
  have hw : ∀ c, c < 64 → M.getMem (a + BitVec.ofNat 64 c) = M0.getMem (a + BitVec.ofNat 64 c) := fun c hc =>
    hby _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have ep : vecPtr M a = vecPtr M0 a := hw 8 (by omega)
  have el : vecLen M a = vecLen M0 a := hw 16 (by omega)
  have e24 : M.getMem (a + 24#64) = M0.getMem (a + 24#64) := hw 24 (by omega)
  refine ⟨⟨bc, Layout.BuildLayoutF.bytecodeAt_keep hb ha8 h64 hG.1 fun x hx => ?_⟩, ?_⟩
  · rcases hx with h | h
    · exact hG.2 x h
    · exact hby x h.1 h.2
  rw [ep, el, e24]
  obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf hv
  refine bPos_grow hpos hbl (by decide) ?_ hG
  rcases hbuf with h0 | ⟨-, hL, -⟩
  · exact .inl h0
  · unfold Env.Live at hL; exact .inr (by omega)

/-- **The bytecode as `walk`'s `CtxB` reads it** (`bc`, `pos`), at any stack top `top'`, from `BcW` at `M0`: a Model
    bytecode, its blocks' positions `PosW` below `min(len, 2^14)`. -/
theorem BcW.walk {t a top' : Word} {M0 M : MachineState} (hB : BcW env M0 a) (hbc : BcT env M0 t a)
    (hG : Grow env M0 M)
    (hby : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 64 → M.getMem b = M0.getMem b) :
    (∃ bc, Spec.Walk.BytecodeAt env M a bc) ∧
      Field.ESumBlocksB.PosW env M top' (vecPtr M a) 0 (vecLen M a).toNat
        (min (M.getMem (a + 24#64)).toNat (2 ^ 14)) :=
  have h := hB.keep hbc hG hby
  ⟨h.1, h.2.posW⟩

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.BcW.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.BcW.walk
