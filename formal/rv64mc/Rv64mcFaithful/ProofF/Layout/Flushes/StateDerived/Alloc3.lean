/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc3

  **`state_derived`'s third allocation** (labels 63 to 75, pc 126 to 151): the pull's buffer (72 bytes) allocated
  (`base_alloc`; its `Err` a stop, `alloc_err`), then `at152`.

  ## Main results

  * `at126`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc4

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **After the push's elements' headers** (label 63): the third allocation, then `at152`. -/
theorem at126 (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) {q1 : Word} {q1b q2b : Hole}
    (hBp : B.Perm (V.own ++ [q1b, q2b]))
    (hD : D + 72 + 40 + colP + colP + pushP f.push.length + pushP f.pull.length ≤
      stateDerivedP f.push.length f.pull.length)
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)
    (h20 : r .x20 = q1) (h21 : r .x21 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (he1 : FormsV M 3#64 q1 3#64 [constantRust 1, npc, nfp] (q1b :: ([q2b] ++ nbs ++ fbs))) :
    At V 126 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hw := hO.win
  have hf := hO.fr
  have hi := hO.img
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hw
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = V.env.alloc.heap := by rw [hO.hA, hi.1]; rfl
  have ha := hO.haff.site hO.hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hAS := AllocAtS.intro hB.heap.1
  have hH := hO.hhalt
  have hsp16 : V.sp.toNat % 16 = 0 := by have := hO.al; omega
  have hwin : WindowsH V.env V.sp M := (hw.callee (by omega)).after hB.code
  have hlv : ∀ b ∈ V.live, b ∈ lv := hB.live_sub fun b hb => hBp.symm.subset (List.mem_append_left _ hb)
  have winA : inWindow (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) 8 = true :=
    inWindow_iff.2 (.inr ⟨by rw [eA, hi.1]; omega, by rw [eA, hi.1]; omega⟩)
  have e0 : (V.sp + 24#64).toNat = V.sp.toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 32#64).toNat = (V.sp + 24#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 40#64).toNat = (V.sp + 24#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have a72 : alignSize 72 = 72 := by decide
  have hR := And.intro hB.hsp (And.intro h8 (And.intro h9 (And.intro h20 h21)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [152] with [hL] using [ha, hH]
  all_goals try with_reducible first | exact hB.static | exact hwin
  all_goals try
    (intro fr st r' m' h10 hacc
     exact alloc_err hO hB (s := 72) (by omega) (AffErr.of_eq hret1_16 e8 (by assumption)) fr st r' m' h10 hacc)
  all_goals try exact (hw.callee (top' := V.sp) (by omega)).after (hret1_17.trans hB.code)
  all_goals try first
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17, hB.code]) winA (by decide)
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
  simp only [show (72#64 : Word).toNat = 72 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hN
  have hq := hN.ptr (V.sp + 24#64) rfl
  subst hq
  obtain ⟨hB1, kl⟩ := base_alloc hO hB hlv (S := V.sp + 24#64) e0 e16 eA hN hret1_14 hret1_15
    (M3 := m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (V.sp + 40#64)))
    (fun a _ => rfl) (by simp only [MachineState.code_setMem]; exact hret1_17) hB.hsp hB.ks
  rw [a72] at hB1
  obtain ⟨-, -, -, -, -, hKn, -, -, hKf⟩ := hO.pre
  have hRl : ∀ b ∈ [q1b, q2b], b ∈ lv := fun b hb => hB.heap.memB (hBp.symm.subset (List.mem_append_right _ hb))
  refine at152 hO (by exact hB1.regs rfl hB.ks) (q3 := m1.getMem (V.sp + 24#64))
    ((hBp.append_right _).trans (List.Perm.of_eq (by simp))) (by omega) rfl rfl rfl rfl rfl
    (he1.keepB fun y ⟨b, hb, hm⟩ => kl b ?_ y hm)
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
  rcases hb with h | (h | h) | h
  · exact hRl b (by simp [h])
  · exact hRl b (by simp [h])
  · exact hlv b (hKn b h).1
  · exact hlv b (hKf b h).1

end Rv64mc.ProofF.Layout.StateDerived
