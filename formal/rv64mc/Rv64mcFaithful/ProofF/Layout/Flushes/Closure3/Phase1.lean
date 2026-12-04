/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase1

  **The first phase** (labels 116 to 162): where the first summand is present (its capacity word in `s11` not `s6`'s
  `-1`), its header `(s11, s7, s8)` copied to `sp + 0x30`, `add_scaled(sum, copy, 1, 0)` and the copy's drop
  (`drop1`); then the second phase (`phase2`).

  ## Main results

  * `phase1`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Drop1
import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase2
import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Model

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
/-- **The first phase** (labels 116 to 162): from `Ph` with the three summands' headers `(s11, s7, s8)`,
`(s10, [sp], s9)` and `(s5, [sp + 0x10], [sp + 8])`, `s6 = -1`, the sum after the three phases the result, then
`phase2`. -/
theorem phase1 (hO : Ok V L nC nP nS nD A) {D cap : Nat} {T1 T2 T3 S : List Hole} {acc : Form}
    {os1 os2 os3 : Option Form} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hP : Ph V D (T1 ++ (T2 ++ T3)) S acc cap r M g lv) (hH1 : SumH M (r .x27) (r .x23) (r .x24) os1 T1)
    (hH2 : SumH M (r .x26) (M.getMem (spX V)) (r .x25) os2 T2)
    (hH3 : SumH M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64)) os3 T3)
    (h22 : r .x22 = 0xffffffffffffffff#64) (hD : D + charge3 acc cap os1 os2 os3 ≤ PK A)
    (hv : stepF (stepF (stepF acc os1) os2) os3 = A.val) :
    At V 232 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  unfold charge3 at hD
  have hR := And.intro hP.cut.hsp (And.intro hP.h8 (And.intro hP.h9 (And.intro hP.h20 h22)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [326, 251]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.cut.code]) (slX_win hO (by omega))
      (by decide)
  · -- absent
    cases os1 with
    | some s => exact absurd hc hH1.1
    | none =>
      obtain ⟨-, rfl⟩ := hH1
      exact phase2 hO (T2 := T2) (T3 := T3) ⟨hP.cut.regs rfl, hP.sum, hP.cap, rfl, rfl, rfl⟩ hH2 hH3 rfl
        (by simpa only [stepD, stepF, stepC, Nat.zero_add, Nat.add_assoc] using hD) hv
  · -- present
    cases os1 with
    | none => exact absurd hH1.1 hc
    | some s =>
    obtain ⟨g48, g56, g64, gy⟩ := cp3_get hO (M := M) (c := r .x27) (p := r .x23) (l := r .x24)
    have hoff : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ T1 ++ (T2 ++ T3) ++ S) → ∀ y, InBlocks B y →
        (cp3 V M (r .x27) (r .x23) (r .x24)).getMem y = M.getMem y :=
      fun hB y ⟨b, hb, hm⟩ => gy y fun ⟨h1, _⟩ => by have := cut_blk hO hP.cut (hB b hb) hm; omega
    have e8 := slX_toNat hO (o := 8) (by omega)
    have e16 := slX_toNat hO (o := 16) (by omega)
    have e24 := slX_toNat hO (o := 24) (by omega)
    have e32 := slX_toNat hO (o := 32) (by omega)
    have e40 := slX_toNat hO (o := 40) (by omega)
    have hG := (hH1.move (M' := cp3 V M (r .x27) (r .x23) (r .x24)) rfl (fun _ => rfl) (fun _ => rfl)
      (hoff fun b hb => List.mem_append_left _ (List.mem_append_left _ hb))).formAt g48
      (by rw [BitVec.add_assoc]; exact g56) (by rw [BitVec.add_assoc]; exact g64)
    have hFs := Layout.formAtH_move hP.sum (gy _ (by omega))
      (by rw [show spX V + 24#64 + 8#64 = spX V + 32#64 by rw [BitVec.add_assoc]; rfl]; exact gy _ (by omega))
      (by rw [show spX V + 24#64 + 16#64 = spX V + 40#64 by rw [BitVec.add_assoc]; rfl]; exact gy _ (by omega))
      (hoff fun b hb => List.mem_append_right _ hb)
    have hcap : memNat (cp3 V M (r .x27) (r .x23) (r .x24)) (spX V + 24#64).toNat = cap := by
      rw [← hP.cap]; unfold memNat; rw [DropBridge.ofNat_toNat, gy _ (by omega)]
    refine addScaled_call hO (P := PK A) (by simp only [stepD] at hD; omega) hO.hstop (r := _)
      (M := cp3 V M (r .x27) (r .x23) (r .x24))
      (hP.cut.store hO (fun a ha => gy a fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩) (by simp) rfl)
      (by body_at) (by exact callee_site hL.addScaled hL.s4 (Tactic.rf_get_x1 ..)) (o := 24) (o2 := 48)
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl hFs hcap hG
      (fun _ h => List.mem_append_left _ h) fun r' M' g' lv' bufs hC hF' hcap' habi hK => ?_
    obtain ⟨a2, a8, a9, -, -, a20, a21, a22, -, -, a25, a26, -⟩ := habi
    have hf1 : FormAtH M' (spX V + 48#64) s T1 :=
      Layout.formAtH_move hG (hK.1 48 (by omega) (by omega))
        (by rw [BitVec.add_assoc]; exact hK.1 56 (by omega) (by omega))
        (by rw [BitVec.add_assoc]; exact hK.1 64 (by omega) (by omega))
        fun y ⟨b, hb, hm⟩ => hK.2 b (List.mem_append_left _ hb) y hm
    refine drop1 hO hC ((List.Perm.of_eq (List.append_assoc _ _ _)).trans List.perm_append_comm) hf1 a8 a20
      fun r'' M'' g'' lv'' hC' hkp hab h8' h20' hq => ?_
    obtain ⟨q9, q21, q22, q25, q26⟩ := hq
    have hbl : ∀ b ∈ T2 ++ T3 ++ bufs, b ∈ lv'' := fun b hb =>
      hC'.heap.2.1.symm.subset (List.mem_append_left _ hb)
    have hge : ∀ o, o < 0xb0 → spX V ≤ spX V + BitVec.ofNat 64 o := fun o ho => by
      rw [BitVec.le_def, slX_toNat hO ho]; omega
    have hsum : FormAtH M'' (spX V + 24#64) (addRust acc s) bufs :=
      Layout.formAtH_move hF' (hab _ (hge 24 (by omega)))
        (by rw [BitVec.add_assoc]; exact hab _ (hge 32 (by omega)))
        (by rw [BitVec.add_assoc]; exact hab _ (hge 40 (by omega)))
        fun y ⟨b, hb, hm⟩ => hkp b (hbl b (List.mem_append_right _ hb)) y hm
    have hcap'' : memNat M'' (spX V + 24#64).toNat = capTo cap (addRust acc s).terms.length := by
      rw [← hcap']; unfold memNat; rw [DropBridge.ofNat_toNat, hab _ (hge 24 (by omega))]
    have kw : ∀ o, o < 24 → o % 8 = 0 → M''.getMem (spX V + BitVec.ofNat 64 o) =
        M.getMem (spX V + BitVec.ofNat 64 o) := fun o ho _ =>
      (hab _ (hge o (by omega))).trans ((hK.1 o (by omega) (by omega)).trans
        (gy _ (by rw [slX_toNat hO (by omega)]; omega)))
    have kb : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ T2 ++ T3) → ∀ y, InBlocks B y →
        M''.getMem y = M.getMem y :=
      fun hB y ⟨b, hb, hm⟩ => (hkp b (hbl b (List.mem_append_left _ (hB b hb))) y hm).trans
        ((hK.2 b (List.mem_append_right _ (hB b hb)) y hm).trans
          (hoff (fun b' hb' => List.mem_append_left _ (List.mem_append_right _ (hB b' hb'))) y ⟨b, hb, hm⟩))
    have k0 := kw 0 (by omega) rfl
    rw [show spX V + BitVec.ofNat 64 0 = spX V from BitVec.add_zero _] at k0
    have hH2' : SumH M'' (r'' .x26) (M''.getMem (spX V)) (r'' .x25) os2 T2 :=
      hH2.move (q26.trans a26) (fun _ => k0) (fun _ => q25.trans a25)
        (kb fun b hb => List.mem_append_left _ hb)
    have hH3' : SumH M'' (r'' .x21) (M''.getMem (spX V + 16#64)) (M''.getMem (spX V + 8#64)) os3 T3 :=
      hH3.move (q21.trans a21) (fun _ => kw 16 (by omega) rfl) (fun _ => kw 8 (by omega) rfl)
        (kb fun b hb => List.mem_append_right _ hb)
    exact phase2 hO (T2 := T2) (T3 := T3) ⟨hC', hsum, hcap'', h8', q9.trans a9, h20'⟩ hH2' hH3' (q22.trans a22)
      (by simpa only [stepD, stepF, stepC, Nat.add_assoc] using hD) hv

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.phase1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.phase1
