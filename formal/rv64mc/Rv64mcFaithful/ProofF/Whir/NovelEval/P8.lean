/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P8

  **P8** (labels 482 to 510): the basis freed (`deallocate` of `8 capK k` bytes at the pointer in `0xf8`; `cap == 0`
  at 483 refuted by `pow_le_capK`), `used -= size`, the sum in `a0`, `a1`, the saves restored and the return through
  `NovelEvalC`'s return continuation (`Rets`), the blocks in use the entry's.

  ## Main results

  * `p8_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Lemmas

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}

set_option rv_sym.heap true in
theorem p8_proof : P8Goal env p i L n need := by
  intro X Q ret top rest k bB ⟨hXe, F, hE, hS⟩ hK r M hN
  obtain ⟨⟨hFr, hAr, hSl, hD, hcle, h120, hKB, hHp⟩, h21, h20⟩ := hN
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hXe, ← hx2] at hroom
  rw [← hx2] at hal
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  obtain ⟨g, lv, hA, hperm, hfr, hhi⟩ := hHp
  have hpk := pow_le_capK k
  have h1k := Nat.one_le_two_pow (n := k)
  have hbH := kbuf_heap hKB hA (fun b hb => hperm.mem_iff.2 (List.mem_append_left _ hb)) (by omega)
  obtain ⟨hB, -⟩ := hKB
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [kb8] at h0; omega
  have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  obtain ⟨i1, -⟩ := imgFacts (hXe ▸ hae)
  have e8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [i1]; rfl
  have ha := (hXe ▸ F.hD).site (hXe ▸ hae) hb rfl hd e8
  have hA' := AllocAtS.intro hA
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hwin2
  unfold Rets at hK
  unfold AtV
  have hR := And.intro h2 (And.intro h21 h20)
  rv_introT hR
  have hc0 : M.getMem (X.sp + 288#64) ≠ 0#64 := by
    rw [show M.getMem (X.sp + 288#64) = M.getMem (X.at_ 0x120) from rfl, h120]
    exact ofNat_ne (by omega) (by omega) (by omega)
  have h288 : M.getMem (X.sp + 288#64) <<< 3 = BitVec.ofNat 64 (8 * capK k) := by
    rw [show M.getMem (X.sp + 288#64) = M.getMem (X.at_ 0x120) from rfl, h120, shl3]
  rv_symTH hp stop [980, 988] with [hL] using [ha]
  all_goals try exact absurd hc hc0
  iterate 6 fr_side htop hwin2 hcode
  · rw [sp_toNat htop]; omega
  · rw [show M.getMem (X.sp + 32#64) = M.getMem (X.at_ 0x20) from rfl, hSl.2.1, i1]; rfl
  · rw [hba]; rfl
  · rw [h288, hbs, kb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  all_goals try (rw [Tactic.rf_get_x2, sp_toNat htop]; omega)
  · exact (hwin2.after hcode).callee (by rw [Tactic.rf_get_x2, sp_toNat htop]; omega)
  -- after `deallocate`
  have e40 : m1.getMem (X.sp + 40#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (callee_at hsl hret1_14 (o := 40) (by omega)).trans hSl.2.2
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat < X.env.stackLimit.toNat := by rw [e8]; omega
  have e3 : ∀ o, o < 0x1c0 → (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap)
      (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) - r1 .x11)).getMem (X.sp + BitVec.ofNat 64 o) =
      M.getMem (X.sp + BitVec.ofNat 64 o) := fun o ho => by
    rw [MachineState.getMem_setMem_ne (fun e => by
      have := congrArg BitVec.toNat e; rw [fr_toNat (by omega) ho] at this; omega), callee_at hsl hret1_14 ho]
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hF, -, -⟩ := hFr
  simp only [Ctx.at_] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  rv_symTH hp with [hL]
  all_goals try rw [e40]
  iterate 28 fr_side htop hwin2 hcode
  · rw [Tactic.rf_get_x1, e3 _ (by omega), s1, hE.x1]
  · rw [Tactic.rf_get_x2, sp_add_frame, hx2]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x2, sp_add_frame, hx2]
    · rw [Tactic.rf_get_x8, e3 _ (by omega), s2]
    · rw [Tactic.rf_get_x9, e3 _ (by omega), s3]
    · rw [Tactic.rf_get_x18, e3 _ (by omega), s4]
    · rw [Tactic.rf_get_x19, e3 _ (by omega), s5]
    · rw [Tactic.rf_get_x20, e3 _ (by omega), s6]
    · rw [Tactic.rf_get_x21, e3 _ (by omega), s7]
    · rw [Tactic.rf_get_x22, e3 _ (by omega), s8]
    · rw [Tactic.rf_get_x23, e3 _ (by omega), s9]
    · rw [Tactic.rf_get_x24, e3 _ (by omega), s10]
    · rw [Tactic.rf_get_x25, e3 _ (by omega), s11]
    · rw [Tactic.rf_get_x26, e3 _ (by omega), s12]
    · rw [Tactic.rf_get_x27, e3 _ (by omega), s13]
  · refine (hF.trans hret1_14 fun a h => step_wr hsl (own := []) ?_ h).setMem (.inr (.inr (.inl ⟨by rw [e8], ?_⟩)))
    · exact (hperm.erase b).trans (by simp)
    · rw [e8]; omega
  · beta_reduce
    refine ⟨_, X.live, allocAt_perm hret1_18.get ((hperm.erase b).trans (by simp)),
      ⟨fun c hc _ => hc, fun c hc hn => absurd hc hn⟩, rfl, dotK X k X.count, ?_, ?_, ?_⟩
    · rw [novelEvalRust_done hD]; simp only [hcle, ↓reduceIte]
    · rw [Tactic.rf_get_x10]
    · rw [Tactic.rf_get_x11]

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p8_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p8_proof
