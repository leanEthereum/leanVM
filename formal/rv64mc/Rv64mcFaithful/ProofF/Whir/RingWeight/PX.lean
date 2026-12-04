/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.PX

  **Part PX of `RingWeight::evaluate`** (labels 1007 to 1017): from X, `buf` freed (`deallocate` of its `16 n`
  bytes), the allocator's `used` lowered by the size returned: R, the blocks in use the entry's.

  ## Main results

  * `px_proof`: `PXGoal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Tail

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts)
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- The ghost allocator with its blocks in use reordered. -/
theorem allocAt_permR {ae : AllocEnv} {m : MachineState} {h : LHeap} {live live' : List Hole}
    (hA : AllocAt ae m h live) (hp : live.Perm live') : AllocAt ae m h live' := by
  obtain ⟨⟨hb, ht, hc, hu⟩, rest⟩ := hA
  exact ⟨⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, rest⟩

set_option rv_sym.heap true in
theorem px_proof : PXGoal env p i L n need := by
  intro X Q ret top rest hH kR r M hX
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hl, hn, ⟨bB, hB⟩, h8, h19⟩ := hX
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hWs : WindowsH X.env X.sp M := hWM.callee (by have := hs.2.1; omega)
  have hsp := hs.2.1
  have hroom := F.room
  have hbt := bf_top hB hn
  simp only [GenF.Layouts.E.byteSize] at hbt
  obtain ⟨hbuf, -, b10, b18, b20, g, lv, hA, hperm, hfr, hhi⟩ := id hB
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  obtain ⟨i1, -⟩ := imgFacts hae
  have e8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [i1]; rfl
  have ha := F.hD.site hae hb rfl hd e8
  have hA' := AllocAtS.intro hA
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hWs
  replace b10 : M.getMem (X.sp + 16#64) = _ := b10
  replace b18 : M.getMem (X.sp + 24#64) = _ := b18
  replace b20 : M.getMem (X.sp + 32#64) = _ := b20
  have hR := And.intro hFr.1 (And.intro h8 h19)
  clear h8 h19
  unfold AtV
  rv_introT hR
  have hst := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rv_symTH hp stop [2060] with [hL] using [ha]
  all_goals try exact hba.symm
  · show alignSize (M.getMem (X.sp + 24#64)).toNat = b.size
    rw [b18, hbs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [GenF.Layouts.E.byteSize]; omega)]
  all_goals rw [show MachineState.getMem m1 (X.sp + 32#64) = BitVec.ofNat 64 X.env.alloc.heap from
    (hret1_14 _ (slot_step hs (o := 0x20) (by norm_num))).trans b20]
  all_goals try (rw [i1]; decide)
  · exact (hWs.after hret1_19).noCodeAt (by rw [i1]; decide) (by decide)
  · have hp' : (lv.erase b).Perm X.live := (hperm.erase b).trans (by simp)
    have kS : ∀ o, o < 0x180 → ∀ v, (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) v).getMem (X.at_ o) =
        M.getMem (X.at_ o) := fun o ho v => by
      rw [MachineState.getMem_setMem_ne (fun e => by
        have h1 := congrArg BitVec.toNat e
        rw [e8, at_toNat hs ho] at h1
        have := hs.1; omega)]
      exact hret1_14 _ (slot_step hs ho)
    obtain ⟨-, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, fW, -, fC⟩ := hFr
    refine kR _ _ ⟨⟨rfl, (kS _ (by norm_num) _).trans s1, (kS _ (by norm_num) _).trans s8,
      (kS _ (by norm_num) _).trans s9, (kS _ (by norm_num) _).trans s18, (kS _ (by norm_num) _).trans s19,
      (kS _ (by norm_num) _).trans s20, (kS _ (by norm_num) _).trans s21, (kS _ (by norm_num) _).trans s22,
      (kS _ (by norm_num) _).trans s23, (kS _ (by norm_num) _).trans s24, (kS _ (by norm_num) _).trans s25,
      (kS _ (by norm_num) _).trans s26, (kS _ (by norm_num) _).trans s27, ?_, ?_, ?_⟩, hl,
      ⟨_, allocAt_permR hret1_18.get hp'⟩, rfl, rfl⟩
    · refine (fW.trans hret1_14 fun a h => ?_).setMem (.inr (.inr (.inl ⟨by rw [e8], by rw [e8]; omega⟩)))
      rcases h with ⟨h1, h2⟩ | h | h | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, by rw [hs.2.2.1]; omega⟩
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, hco, hm⟩ => h3 ⟨c, hp'.mem_iff.2 hc, hco, hm⟩⟩))
    · exact X.env.static_frameW hret1_15 ((FrameW.refl _ m1).setMem rfl) fun a h => by
        subst h; rw [e8]; omega
    · simp only [MachineState.code_setMem]
      rw [hret1_19, fC]

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.px_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.px_proof
