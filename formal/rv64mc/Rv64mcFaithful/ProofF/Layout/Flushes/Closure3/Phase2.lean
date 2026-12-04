/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase2

  **The second phase** (labels 163 to 216): the sum's header reloaded and stored back, then, where the second summand
  is present (its capacity word in `s10` not `s6`'s `-1`), its header `(s10, [sp], s9)` copied to `sp + 0x30`,
  `add_scaled(sum, copy, 1, 0)` and the copy's drop (`drop2`); then the third phase (`phase3`).

  ## Main results

  * `phase2`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Drop2
import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase3

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Layout.StateDerived (Ent At blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The second phase** (labels 163 to 216): from `Ph` with the second summand's header `(s10, [sp], s9)` and the
third's `(s5, [sp + 0x10], [sp + 8])`, `s6 = -1`, the sum after both phases the result, then `phase3`. -/
theorem phase2 (hO : Ok V L nC nP nS nD A) {D cap : Nat} {T2 T3 S : List Hole} {acc : Form}
    {os2 os3 : Option Form} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hP : Ph V D (T2 ++ T3) S acc cap r M g lv) (hH2 : SumH M (r .x26) (M.getMem (spX V)) (r .x25) os2 T2)
    (hH3 : SumH M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64)) os3 T3)
    (h22 : r .x22 = 0xffffffffffffffff#64)
    (hD : D + stepD acc cap os2 + stepD (stepF acc os2) (stepC acc cap os2) os3 ≤ PK A)
    (hv : stepF (stepF acc os2) os3 = A.val) :
    At V 326 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hR := And.intro hP.cut.hsp (And.intro hP.h8 (And.intro hP.h9 (And.intro hP.h20 h22)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [434, 359]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.cut.code]) (slX_win hO (by omega))
      (by decide)
  all_goals simp only [setMem_self]
  · -- absent
    cases os2 with
    | some s => exact absurd hc hH2.1
    | none =>
      obtain ⟨-, rfl⟩ := hH2
      exact phase3 hO ⟨hP.cut.regs rfl, hP.sum, hP.cap, rfl, rfl, rfl⟩ hH3
        (by simpa only [stepD, stepF, stepC, Nat.add_zero] using hD) hv
  · -- present
    cases os2 with
    | none => exact absurd hH2.1 hc
    | some s =>
    obtain ⟨g48, g56, g64, gy⟩ := cp3_get hO (M := M) (c := r .x26) (p := M.getMem (spX V)) (l := r .x25)
    have hoff : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ T2 ++ T3 ++ S) → ∀ y, InBlocks B y →
        (cp3 V M (r .x26) (M.getMem (spX V)) (r .x25)).getMem y = M.getMem y :=
      fun hB y ⟨b, hb, hm⟩ => gy y fun ⟨h1, _⟩ => by have := cut_blk hO hP.cut (hB b hb) hm; omega
    have e8 := slX_toNat hO (o := 8) (by omega)
    have e16 := slX_toNat hO (o := 16) (by omega)
    have e24 := slX_toNat hO (o := 24) (by omega)
    have e32 := slX_toNat hO (o := 32) (by omega)
    have e40 := slX_toNat hO (o := 40) (by omega)
    have hG := (hH2.move (M' := cp3 V M (r .x26) (M.getMem (spX V)) (r .x25)) rfl (fun _ => rfl) (fun _ => rfl)
      (hoff fun b hb => List.mem_append_left _ (List.mem_append_left _ hb))).formAt g48
      (by rw [BitVec.add_assoc]; exact g56) (by rw [BitVec.add_assoc]; exact g64)
    have hFs := Layout.formAtH_move hP.sum (gy _ (by omega))
      (by rw [show spX V + 24#64 + 8#64 = spX V + 32#64 by rw [BitVec.add_assoc]; rfl]; exact gy _ (by omega))
      (by rw [show spX V + 24#64 + 16#64 = spX V + 40#64 by rw [BitVec.add_assoc]; rfl]; exact gy _ (by omega))
      (hoff fun b hb => List.mem_append_right _ hb)
    have hcap : memNat (cp3 V M (r .x26) (M.getMem (spX V)) (r .x25)) (spX V + 24#64).toNat = cap := by
      rw [← hP.cap]; unfold memNat; rw [DropBridge.ofNat_toNat, gy _ (by omega)]
    refine addScaled_call hO (P := PK A) (by simp only [stepD] at hD; omega) hO.hstop (r := _)
      (M := cp3 V M (r .x26) (M.getMem (spX V)) (r .x25))
      (hP.cut.store hO (fun a ha => gy a fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩) (by simp) rfl)
      (by body_at) (by exact callee_site hL.addScaled hL.s7 (Tactic.rf_get_x1 ..)) (o := 24) (o2 := 48)
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl hFs hcap hG
      (fun _ h => List.mem_append_left _ h) fun r' M' g' lv' bufs hC hF' hcap' habi hK => ?_
    obtain ⟨a2, a8, a9, -, -, a20, a21, -⟩ := habi
    have hf2 : FormAtH M' (spX V + 48#64) s T2 :=
      Layout.formAtH_move hG (hK.1 48 (by omega) (by omega))
        (by rw [BitVec.add_assoc]; exact hK.1 56 (by omega) (by omega))
        (by rw [BitVec.add_assoc]; exact hK.1 64 (by omega) (by omega))
        fun y ⟨b, hb, hm⟩ => hK.2 b (List.mem_append_left _ hb) y hm
    refine drop2 hO hC ((List.Perm.of_eq (List.append_assoc _ _ _)).trans List.perm_append_comm) hf2 a8 a20
      fun r'' M'' g'' lv'' hC' hkp hab h8' h20' hq => ?_
    have hbl : ∀ b ∈ T3 ++ bufs, b ∈ lv'' := fun b hb => hC'.heap.2.1.symm.subset (List.mem_append_left _ hb)
    have hge : ∀ o, o < 0xb0 → spX V ≤ spX V + BitVec.ofNat 64 o := fun o ho => by
      rw [BitVec.le_def, slX_toNat hO ho]; omega
    have hsum : FormAtH M'' (spX V + 24#64) (addRust acc s) bufs :=
      Layout.formAtH_move hF' (hab _ (hge 24 (by omega)))
        (by rw [BitVec.add_assoc]; exact hab _ (hge 32 (by omega)))
        (by rw [BitVec.add_assoc]; exact hab _ (hge 40 (by omega)))
        fun y ⟨b, hb, hm⟩ => hkp b (hbl b (List.mem_append_right _ hb)) y hm
    have hcap'' : memNat M'' (spX V + 24#64).toNat = capTo cap (addRust acc s).terms.length := by
      rw [← hcap']; unfold memNat; rw [DropBridge.ofNat_toNat, hab _ (hge 24 (by omega))]
    have hH3' : SumH M'' (r'' .x21) (M''.getMem (spX V + 16#64)) (M''.getMem (spX V + 8#64)) os3 T3 :=
      hH3.move (hq.2.trans a21)
        (fun _ => (hab _ (hge 16 (by omega))).trans ((hK.1 16 (by omega) (by omega)).trans (gy _ (by omega))))
        (fun _ => (hab _ (hge 8 (by omega))).trans ((hK.1 8 (by omega) (by omega)).trans (gy _ (by omega))))
        fun y ⟨b, hb, hm⟩ => (hkp b (hbl b (List.mem_append_left _ hb)) y hm).trans
          ((hK.2 b (List.mem_append_right _ hb) y hm).trans
            (hoff (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)) y ⟨b, hb, hm⟩))
    exact phase3 hO ⟨hC', hsum, hcap'', h8', hq.1.trans a9, h20'⟩ hH3' hD hv

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.phase2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.phase2
