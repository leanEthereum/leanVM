/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase3

  **The third phase** (labels 217 to 272): the sum's header reloaded and stored back, then, where the third summand
  is present (its capacity word in `s5` not `-1`), its header copied to `sp + 0x30`, `add_scaled(sum, copy, 1, 0)`
  and the copy's drop (`drop3`); label 273 with the sum `stepF`.

  ## Main definitions

  * `cp3`

  ## Main results

  * `cp3_get`, `cut_blk`, `phase3`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Drop3

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Layout.StateDerived (Ent At blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

/-- **A summand's header copied** to `sp + 0x30`. -/
abbrev cp3 (V : Ent) (M : MachineState) (c p l : Word) : MachineState :=
  ((M.setMem (spX V + 48#64) c).setMem (spX V + 56#64) p).setMem (spX V + 64#64) l

set_option hygiene false in
/-- Two frame words apart by their numbers (with `e48`, `e56`, `e64` in scope). -/
local macro "nevF" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; (try simp only [e48, e56, e64]); omega))

/-- **What `cp3` reads**: the three words, and the memory outside them. -/
theorem cp3_get (hO : Ok V L nC nP nS nD A) {M : MachineState} {c p l : Word} :
    (cp3 V M c p l).getMem (spX V + 48#64) = c ∧ (cp3 V M c p l).getMem (spX V + 56#64) = p ∧
      (cp3 V M c p l).getMem (spX V + 64#64) = l ∧
      ∀ y : Word, ¬((spX V).toNat + 48 ≤ y.toNat ∧ y.toNat < (spX V).toNat + 72) →
        (cp3 V M c p l).getMem y = M.getMem y := by
  have e48 := slX_toNat hO (o := 48) (by omega)
  have e56 := slX_toNat hO (o := 56) (by omega)
  have e64 := slX_toNat hO (o := 64) (by omega)
  have hf := hO.fr
  refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
  · simp (disch := nevF) only [cp3, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nevF) only [cp3, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp only [cp3, MachineState.getMem_setMem_eq]
  · simp (disch := nevF) only [cp3, MachineState.getMem_setMem_ne]

/-- **A cut's block is off the frame.** -/
theorem cut_blk (hO : Ok V L nC nP nS nD A) {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V D B r M g lv) {b : Hole} (hb : b ∈ B) {y : Word}
    (hy : b.Mem y.toNat) : y.toNat < (spX V).toNat := by
  have := blk_img hO.hae hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ hb))
  have := hO.fr
  simp only [Hole.Mem, Hole.stop] at hy
  omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The third phase** (labels 217 to 272): from `Ph` with the third summand's header `(s5, [sp + 0x10],
[sp + 8])`, the sum `stepF` the result, label 273 and the exit (`at546`). -/
theorem phase3 (hO : Ok V L nC nP nS nD A) {D cap : Nat} {T S : List Hole} {acc : Form} {os : Option Form}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hP : Ph V D T S acc cap r M g lv)
    (hH : SumH M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64)) os T)
    (hD : D + stepD acc cap os ≤ PK A) (hv : stepF acc os = A.val) :
    At V 434 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hR := And.intro hP.cut.hsp (And.intro hP.h8 (And.intro hP.h9 hP.h20))
  unfold At
  rv_introT hR
  rv_symTH hp stop [546, 471]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hP.cut.code]) (slX_win hO (by omega))
      (by decide)
  all_goals simp only [setMem_self]
  · -- absent
    cases os with
    | some s => exact absurd hc hH.1
    | none =>
      obtain ⟨-, rfl⟩ := hH
      exact at546 hO (hP.cut.regs rfl) (hv ▸ hP.sum) rfl (by simpa [stepD] using hD)
  · -- present
    cases os with
    | none => exact absurd hH.1 hc
    | some s =>
    obtain ⟨g48, g56, g64, gy⟩ := cp3_get hO (M := M) (c := r .x21) (p := M.getMem (spX V + 16#64))
      (l := M.getMem (spX V + 8#64))
    have hoff : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ T ++ S) → ∀ y, InBlocks B y →
        (cp3 V M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64))).getMem y = M.getMem y :=
      fun hB y ⟨b, hb, hm⟩ => gy y fun ⟨h1, _⟩ => by have := cut_blk hO hP.cut (hB b hb) hm; omega
    have e24 := slX_toNat hO (o := 24) (by omega)
    have e32 := slX_toNat hO (o := 32) (by omega)
    have e40 := slX_toNat hO (o := 40) (by omega)
    have hG := (hH.move (M' := cp3 V M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64))) rfl
      (fun _ => rfl) (fun _ => rfl) (hoff fun b hb => List.mem_append_left _ hb)).formAt g48
      (by rw [BitVec.add_assoc]; exact g56) (by rw [BitVec.add_assoc]; exact g64)
    have hFs := Layout.formAtH_move hP.sum (gy _ (by omega))
      (by rw [show spX V + 24#64 + 8#64 = spX V + 32#64 by rw [BitVec.add_assoc]; rfl]; exact gy _ (by omega))
      (by rw [show spX V + 24#64 + 16#64 = spX V + 40#64 by rw [BitVec.add_assoc]; rfl]; exact gy _ (by omega))
      (hoff fun b hb => List.mem_append_right _ hb)
    have hcap : memNat (cp3 V M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64)))
        (spX V + 24#64).toNat = cap := by
      rw [← hP.cap]; unfold memNat; rw [DropBridge.ofNat_toNat, gy _ (by omega)]
    refine addScaled_call hO (P := PK A) hD hO.hstop (r := _)
      (M := cp3 V M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64)))
      (hP.cut.store hO (fun a ha => gy a fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩) (by simp) rfl)
      (by body_at) (by exact callee_site hL.addScaled hL.s10 (Tactic.rf_get_x1 ..)) (o := 24) (o2 := 48)
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl hFs hcap hG (fun _ h => h)
      fun r' M' g' lv' bufs hC hF' hcap' habi hK => ?_
    obtain ⟨a2, a8, -, -, -, a20, -⟩ := habi
    have hf3 : FormAtH M' (spX V + 48#64) s T :=
      Layout.formAtH_move hG (hK.1 48 (by omega) (by omega))
        (by rw [BitVec.add_assoc]; exact hK.1 56 (by omega) (by omega))
        (by rw [BitVec.add_assoc]; exact hK.1 64 (by omega) (by omega)) fun y ⟨b, hb, hm⟩ => hK.2 b hb y hm
    refine drop3 hO hC List.perm_append_comm hf3 a8 a20 fun r'' M'' g'' lv'' hC' hkp hab h8' _ => ?_
    have hbl : ∀ b ∈ bufs, b ∈ lv'' := fun b hb => hC'.heap.2.1.symm.subset (List.mem_append_left _ hb)
    have hge : ∀ o, o < 0xb0 → spX V ≤ spX V + BitVec.ofNat 64 o := fun o ho => by
      rw [BitVec.le_def, slX_toNat hO ho]; omega
    refine at546 hO hC' (hv ▸ ?_) h8' hD
    exact Layout.formAtH_move hF' (hab _ (hge 24 (by omega)))
      (by rw [BitVec.add_assoc]; exact hab _ (hge 32 (by omega)))
      (by rw [BitVec.add_assoc]; exact hab _ (hge 40 (by omega))) fun y ⟨b, hb, hm⟩ => hkp b (hbl b hb) y hm

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.phase3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.phase3
