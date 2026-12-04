/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Tail

  **The tail call** (labels 49 to 67) where the limb's lanes are equal and present: the saves restored, the frame
  popped, then `col(a, 0)` into the slot by a tail call, whose return is the contract's.

  ## Main results

  * `at98`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Exit

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The tail call** (label 49): `col(a, 0)` into the slot, at the caller's stack. -/
theorem at98 (hO : Ok V L nC nP nS nD A) {av : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap}
    (hB : Cut V 0 [] r M g V.live) (h8 : r .x8 = V.R0 .x10) (ha : A.a = some av) (hab : A.b = A.a)
    (h18 : (r .x18).toNat = av) : At V 98 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hcol := hO.hcol V.live [] V.τ
  have hab' : A.a = A.b := hab.symm
  have hPK : PK A = colP := by
    simp only [PK, closure3P, hab', ↓reduceIte]; rw [← hab', ha]; rfl
  have hval : A.val = colRust av 0 := by
    unfold Args.val Model.layoutLimbRust
    simp only [Args.a, Args.b] at hab' ha
    simp only [hab', ↓reduceIte]
    rw [← hab', ha]
  have hR := And.intro hB.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp with [hL] using [hcol]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  · exact hB.static
  · rw [spX_top]; exact hO.slot.2
  · exact ⟨g, hB.heap.1, fun b hb => absurd hb (List.not_mem_nil), by have := hB.heap.2.2.2; omega⟩
  · exact hO.win.after hB.code
  · exact fun fr st r' m' hs => hO.hstop fr st r' m' ⟨hs.1, by rw [hPK]; exact hs.2⟩
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hB.saved
    obtain ⟨h', lv', hA', hPR, bufs, hF, hperm, hfr⟩ := hret1_16
    refine hO.hk _ _ ⟨⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩,
      (hB.frame.mono fun a ha => stepW_heapW hO ha).trans hret1_14 fun a ha => ?_, hret1_15,
      h', lv', hA', by rw [hO.own, hPK]; exact hPR, bufs, ?_, hperm, hfr⟩, hret1_17.trans hB.code⟩
    · unfold HeapW MayWriteH at ha ⊢
      rw [Tactic.rf_get_x2, spX_top, ← hO.hsp] at ha
      rw [hO.own]
      unfold FormOut at ha ⊢
      rw [Tactic.rf_get_x10] at ha
      exact ha
    · show FormAtH m1 (V.R0 .x10) A.val bufs
      rw [hval, ← h18]; exact hF

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at98' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at98
