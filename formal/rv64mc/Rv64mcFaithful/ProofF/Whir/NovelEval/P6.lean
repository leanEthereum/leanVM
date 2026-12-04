/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P6

  **P6** (labels 431 to 443, 511 to 517): `assert!(len >= count)` (to `panic_fmt` where the basis is shorter than
  `count`, the Model's `none` by `novelEvalRust_done`), the basis' capacity and pointer spilled to `0x120`, `0xf8`; to
  term 0, or with no coefficient to the sum done.

  ## Main results

  * `p6_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Lemmas

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}

/-- **The sum's frame** after the two spills at 433, 434. -/
theorem p6_sf {X : Ctx} {need : Nat} {ret top : Word} {k : Nat} {bB : List Hole} {r r' : Reg → Word}
    {M : MachineState} (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    (hFr : Fr X r M) (hAr : Ar X M) (hSl : Sl0 X M) (hD : Done X.count X.what k) (hc : X.count ≤ 2 ^ k)
    (hBas : BasAt X M k bB) (hHp : Hp X M bB (spentP k)) (h2 : r' .x2 = X.sp) :
    SF X k bB r' ((M.setMem (X.sp + 288#64) (M.getMem (X.sp + 296#64))).setMem (X.sp + 248#64)
      (M.getMem (X.at_ 304))) := by
  obtain ⟨hb1, hb2, -, -⟩ := bas_heap hBas hHp
  simp only [Ctx.at_] at hb1 hb2
  have hsl' := X.env.layout
  have e2 : ∀ o, o + 8 ≤ 0x1c0 → o ≠ 288 → o ≠ 248 →
      ((M.setMem (X.sp + 288#64) (M.getMem (X.sp + 296#64))).setMem (X.sp + 248#64)
        (M.getMem (X.at_ 304))).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h1 h2 => by
    simp only [Ctx.at_]; rw [sm_off (by omega) (by omega) h2, sm_off (by omega) (by omega) h1]
  have a288 := fr_toNat (X := X) (o := 288) (by omega) (by omega)
  have a248 := fr_toNat (X := X) (o := 248) (by omega) (by omega)
  refine ⟨fr_keep (fr_setMem (fr_setMem hFr hsl (o := 288) (by omega)) hsl (o := 248) (by omega))
      (FrameW.refl _ _) (fun _ _ _ => rfl) (fr_setMem (fr_setMem hFr hsl (o := 288) (by omega)) hsl
        (o := 248) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl h2,
    ar_setMem hE (ar_setMem hE hAr hsl (o := 288) (by omega)) hsl (o := 248) (by omega), ?_, hD, hc, ?_, ?_, ?_⟩
  · obtain ⟨s8, s20, s28⟩ := hSl
    exact ⟨(e2 8 (by omega) (by omega) (by omega)).trans s8, (e2 0x20 (by omega) (by omega) (by omega)).trans s20,
      (e2 0x28 (by omega) (by omega) (by omega)).trans s28⟩
  · simp only [Ctx.at_]; rw [sm_off (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq]
    exact hBas.1
  · simp only [Ctx.at_]; rw [MachineState.getMem_setMem_eq]
    exact kbuf_out (kbuf_out hBas.2.2 (.inr (by omega))) (.inr (by omega))
  · exact hp_setMem (hp_setMem hHp (by omega)) (by omega)

set_option rv_sym.heap true in
theorem p6_proof : P6Goal env p i L n need := by
  intro X Q ret top rest k bB ⟨hXe, F, hE, hS⟩ k6 k7 r M hN
  obtain ⟨hFr, hAr, hSl, hD, hBas, h19, h20, h26, hHp⟩ := hN
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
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
  have hcnt := count_lt hE
  have hx11 := x11_eq hE
  obtain ⟨hb1, hb2, -, hpk⟩ := bas_heap hBas hHp
  have hk64 : 2 ^ k < 2 ^ 64 := by omega
  have hS' : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (novelP X.count X.what) ∨
      Model.novelEvalRust X.cs X.wk = none) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := hS
  obtain ⟨w19, hw19⟩ : ∃ w, w = BitVec.ofNat 64 (2 ^ k) := ⟨_, rfl⟩
  rw [← hw19] at h19
  unfold AtV at k6 k7 ⊢
  have hR := And.intro h2 (And.intro h19 (And.intro h20 h26))
  rv_introT hR
  rv_symTH hp stop [888, 964] with [hL] using [F.hPF]
  · rw [sp_toNat htop, ← hXe]; omega
  · exact hXe ▸ hSt
  · rw [Tactic.rf_get_x2, sp_toNat htop]; omega
  · rw [← hXe]; exact (hwin.after hcode).callee (by rw [sp_toNat htop, ← hx2]; omega)
  · -- the `assert!`: the basis shorter than `count`
    rw [hx11, hw19, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.mod_eq_of_lt (by omega)] at hc
    refine .inr ?_
    rw [novelEvalRust_done hD]; simp only [show ¬ X.count ≤ 2 ^ k by omega, ↓reduceIte]
  iterate 8 fr_side htop hwin2 hcode
  · -- no coefficient: the sum done
    rw [hx11] at hc
    have hc0 : X.count = 0 := by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show X.count < 2 ^ 64 by omega)] at this
    refine k7 _ _ ⟨p6_sf hE hsl hFr hAr hSl hD (by rw [hc0]; exact Nat.zero_le _) hBas hHp rfl, ?_, ?_⟩
    · rw [Tactic.rf_get_x21, hc0, dotK_zero, Model.limbs_zero]; rfl
    · rw [Tactic.rf_get_x20, hx11, hc0, dotK_zero, Model.limbs_zero]; rfl
  iterate 2 fr_side htop hwin2 hcode
  · -- term 0
    rw [hx11] at hc hc_1
    rw [hw19] at hc_1
    have hc0 : X.count ≠ 0 := fun h => hc (by rw [h])
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.mod_eq_of_lt (by omega)] at hc_1
    refine k6 _ _ ⟨p6_sf hE hsl hFr hAr hSl hD hc_1 hBas hHp rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x21, dotK_zero, Model.limbs_zero]; rfl
    · rw [Tactic.rf_get_x20, dotK_zero, Model.limbs_zero]; rfl
    · rw [Tactic.rf_get_x23, show M.getMem (X.sp + 8#64) = M.getMem (X.at_ 8) from rfl, hSl.1]; rfl
    · simp only [Ctx.at_]; rw [Tactic.rf_get_x24, hx11, shl3, MachineState.getMem_setMem_eq, kb8]
    · simp only [Ctx.at_]; rw [Tactic.rf_get_x25, MachineState.getMem_setMem_eq, Nat.mul_zero, BitVec.add_zero]

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p6_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p6_proof
