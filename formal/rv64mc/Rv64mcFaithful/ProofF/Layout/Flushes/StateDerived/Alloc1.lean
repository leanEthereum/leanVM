/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc1

  **`state_derived`'s prologue and first allocation** (labels 0 to 27, pc 0 to 55): the saves (`base_entry`), the
  push's elements' buffer (72 bytes) allocated (`base_alloc`; its `Err` a stop, `alloc_err`), then `at56`.

  ## Main results

  * `stateDerivedP_eq`, `at0`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc2

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- `stateDerivedP` by its parts. -/
theorem stateDerivedP_eq (lp lq : Nat) : stateDerivedP lp lq = 224 + 2 * colP + pushP lp + pushP lq := by
  unfold stateDerivedP pairP
  rw [show alignSize (GenF.Layouts.Form.byteSize * 3) = 72 by decide,
    show alignSize GenF.Layouts.VecUsizeE.byteSize = 40 by decide]
  omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **At the entry** (label 0): the prologue, the first allocation, then `at56`. -/
theorem at0 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) : At V 0 V.R0 V.m0 := by
  have hp := hO.hp
  have hL := hO.hL
  have hw := hO.win
  have hf := hO.fr
  have hi := hO.img
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hw
  obtain ⟨g, hB⟩ := base_entry hO (r := fun x => if x = Reg.x2 then V.sp else V.R0 x) (by simp)
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = V.env.alloc.heap := by rw [hO.hA, hi.1]; rfl
  have ha := hO.haff.site hO.hae (g := g) (lv := V.live) hB.heap.2.2.2 eA
  have hAS := AllocAtS.intro hB.heap.1
  have hH := hO.hhalt
  have hsp16 : V.sp.toNat % 16 = 0 := by have := hO.al; omega
  have hwin : WindowsH V.env V.sp (memP V) := (hw.callee (by omega)).after hB.code
  have eS : (V.top + 18446744073709551528#64).toNat = V.sp.toNat + 0x18 := by
    rw [toNat_neg (k := 88) rfl (by omega)]; omega
  have e8 : (V.top + 18446744073709551536#64).toNat = (V.top + 18446744073709551528#64).toNat + 8 := by
    rw [toNat_neg (k := 80) rfl (by omega), toNat_neg (k := 88) rfl (by omega)]; omega
  have e16 : (V.top + 18446744073709551544#64).toNat = (V.top + 18446744073709551528#64).toNat + 16 := by
    rw [toNat_neg (k := 72) rfl (by omega), toNat_neg (k := 88) rfl (by omega)]; omega
  have a72 : alignSize 72 = 72 := by decide
  have hP := stateDerivedP_eq f.push.length f.pull.length
  have hR := And.intro hO.hsp hO.hra
  unfold At
  rv_introT hR
  rv_symTH hp stop [56] with [hL] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    exact alloc_err hO hB (s := 72) (by omega) (AffErr.of_eq hret1_16 e8 hc) fr st r' m' h10 hacc
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
  simp only [show (72#64 : Word).toNat = 72 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hN
  have hq := hN.ptr (V.top + 18446744073709551528#64) rfl
  subst hq
  obtain ⟨hB1, -⟩ := base_alloc hO hB (fun b hb => hb) eS e16 eA hN hret1_14 hret1_15
    (M3 := m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (V.top + 18446744073709551544#64)))
    (fun a _ => rfl) (by simp only [MachineState.code_setMem]; exact hret1_17) hB.hsp hB.ks
  rw [a72] at hB1
  exact at56 hO (hB1.regs rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.Perm.refl _) (by omega) rfl rfl rfl rfl rfl rfl

end Rv64mc.ProofF.Layout.StateDerived
