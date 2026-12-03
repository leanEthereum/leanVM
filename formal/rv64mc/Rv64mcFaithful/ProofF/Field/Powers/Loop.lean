/-
  Rv64mcFaithful.ProofF.Field.Powers.Loop

  **The loop** (labels 123, 65 to 122): power `k` pushed at `P + 16 k` (`BufAt.push`), the length stored, the next
  power `power * base` by three `clmul` calls and the inlined `reduce` (named by its Model value with `total_upd`:
  `eMul_eq_halves'`, `field_norm`, `ac_rfl`), back to label 123 (`I123` at `k + 1`) or, after the last push, out to
  label 130 with the `Vec` built on the stack (`I130`). `grow_one` (label 124) is never reached: the length stays below
  the capacity `count`.

  ## Main results

  * `step123`, `loop123`
-/

import Rv64mcFaithful.ProofF.Field.Powers.Cut

namespace Rv64mc.ProofF.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eOne eMul)
open Rv64mc.ProofF.Shared.Contracts (ClmulC powersP)
open Rv64mc.GenF.Verifier.Field.Powers (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **One pass** (label 123): back to its head with one more power pushed, or out to label 130. -/
theorem step123 (F : Fx env p i L needC top m0) {regs : Reg → Word} {τ P k : Nat} (h2r : regs .x2 = top)
    (ih : ∀ R' M', I123 env top live τ regs m0 P (k + 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R', M'⟩)
    (h130 : ∀ bufs R M, I130 env top live τ regs m0 bufs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I123 env top live τ regs m0 P k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hC' := keepAbove F.hC
  have hI' := hI
  obtain ⟨hk, hB, hn, hS, h9, h18, h22, h21, h20, hlen, hbuf⟩ := hI'
  obtain ⟨h2, h8, h19, h27, hsv, l68, l70, l78, l80, l88, hF, hSt, hcode, hH⟩ := hS
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hWM : WindowsH env top M := hW.after hcode
  have hA16 := le_alignSize (16 * (regs .x13).toNat)
  have hk16 : P + 16 * k + 16 ≤ env.alloc.top := by omega
  have e9 : (BitVec.ofNat 64 P + BitVec.ofNat 64 (16 * k)).toNat = P + 16 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e98 : (BitVec.ofNat 64 P + BitVec.ofNat 64 (16 * k) + 8#64).toNat = P + 16 * k + 8 := by
    rw [BitVec.toNat_add, e9]; simp; omega
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h9 (And.intro h18 (And.intro h20 h27)))))
  rv_introT hR
  rv_symTH hp stop [246, 248, 260] with [hL] using [hC']
  · clear hc
    rv_symTH hp stop [242] with [hL] using [hC']
    -- the memory after the body's stores and calls
    have e112 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
    have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
    have f1 : FrameW _ _ _ := hret1_14
    have f2 : FrameW _ _ _ := hret2_14
    have f3 : FrameW _ _ _ := hret3_14
    have hsub : ∀ a, StackW env (top + 0xffffffffffffff60#64) (fun _ => False) a →
        LocW env top P (alignSize (16 * (regs .x13).toNat)) a := fun a h => by
      rcases h with h | h
      · exact .inl ⟨h.1, by rw [e160] at h; exact h.2⟩
      · exact h.elim
    have f0 : FrameW (LocW env top P (alignSize (16 * (regs .x13).toNat))) M
        (((M.setMem (BitVec.ofNat 64 P + BitVec.ofNat 64 (16 * k)) (R .x22)).setMem
          (BitVec.ofNat 64 P + BitVec.ofNat 64 (16 * k) + 8#64) (R .x21)).setMem
          (top + 0xffffffffffffff90#64) (BitVec.ofNat 64 k + 1#64)) :=
      (((FrameW.refl _ M).setMem (.inr (.inr ⟨by omega, by omega⟩))).setMem
        (.inr (.inr ⟨by omega, by omega⟩))).setMem
        (.inr (.inl ⟨by omega, by omega⟩))
    have hFr : FrameW (LocW env top P (alignSize (16 * (regs .x13).toNat))) M m3 :=
      FrameW.trans (FrameW.trans (FrameW.trans f0 f1 hsub) f2 hsub) f3 hsub
    have hsubB : ∀ a, StackW env (top + 0xffffffffffffff60#64) (fun _ => False) a →
        env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104 := fun a h => by
      rcases h with h | h
      · rw [e160] at h; omega
      · exact h.elim
    have fB : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104)
        ((M.setMem (BitVec.ofNat 64 P + BitVec.ofNat 64 (16 * k)) (R .x22)).setMem
          (BitVec.ofNat 64 P + BitVec.ofNat 64 (16 * k) + 8#64) (R .x21)) m3 :=
      FrameW.trans (FrameW.trans (FrameW.trans ((FrameW.refl _ _).setMem ⟨by omega, by omega⟩) f1 hsubB) f2 hsubB)
        f3 hsubB
    have hq : (pst (regs .x11, regs .x12) k).2 = (R .x22, R .x21) := Prod.ext h22.symm h21.symm
    have hb3 : BufAt m3 P (pst (regs .x11, regs .x12) (k + 1)).1 := by
      rw [pst_succ, hq]
      refine BufAt.frame (hbuf.push (e := (R .x22, R .x21)) (by rw [pst_len]; omega) (by rw [pst_len, e9]))
        (by rw [List.length_append, pst_len]; simp; omega) fB fun a h => .inr ?_
      rw [List.length_append, pst_len]; simp; omega
    have hlen3 : m3.getMem (top + 0xffffffffffffff90#64) = BitVec.ofNat 64 (k + 1) := by
      rw [hret3_18 _ (by rw [BitVec.le_def, e112, e160]; omega), hret2_18 _ (by rw [BitVec.le_def, e112, e160]; omega),
        hret1_18 _ (by rw [BitVec.le_def, e112, e160]; omega), MachineState.getMem_setMem_eq]
      exact BitVec.eq_of_toNat_eq (by simp)
    have hc3 : m3.code = M.code := by simp only [hret3_19, hret2_19, hret1_19, MachineState.code_setMem]
    have hs3 : env.Static m3 := hret3_15
    have hS3 := fun (R' : Reg → Word) => St.keep (R' := R')
      ⟨h2, h8, h19, h27, hsv, l68, l70, l78, l80, l88, hF, hSt,
      hcode, hH⟩ hB hW (by omega) h2r hFr (fun _ h => h) hc3 hs3
    refine total_upd .x22 (v := (eMul (R .x22, R .x21) (regs .x11, regs .x12)).1) ?_ ?_
    · rv_mem
      rw [l70, l78, eMul_eq_halves']
      field_norm
      ac_rfl
    refine total_upd .x21 (v := (eMul (R .x22, R .x21) (regs .x11, regs .x12)).2) ?_ ?_
    · rv_mem
      rw [l70, l78, eMul_eq_halves']
      field_norm
      ac_rfl
    rv_symTH hp stop [246, 260] with [hL]
    · have hcnt : (regs .x13).toNat = k + 1 := by rw [hc]; simp; omega
      obtain ⟨-, -, -, -, hsv3, l68', -, -, l80', l88', hF3, -, hc3', g, hAg, hhi⟩ := hS3 R h2 h8 h19 h27
      have ec : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = top + 0xffffffffffffff80#64 := by
        simp [GenF.Layouts.Vec.cap]
      have ep : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = top + 0xffffffffffffff88#64 := by
        rw [BitVec.add_assoc]; rfl
      have el : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 0xffffffffffffff90#64 := by
        rw [BitVec.add_assoc]; rfl
      have hP0 : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
      have hstop := hAg.1.2.2.1.stop_le_hi
        (List.mem_cons_self (a := (⟨P, alignSize (16 * (regs .x13).toNat)⟩ : Hole)) (l := live))
      refine h130 [⟨P, alignSize (16 * (regs .x13).toNat)⟩] _ _ ⟨rfl, hsv3, l68', hF3, hs3, hc3', ?_,
        ⟨g, hAg, by rw [powersP_pos (by omega)]; exact hhi⟩, fun b hb => ?_⟩
      · have hb3' : BufAt m3 P (pst (regs .x11, regs .x12) (regs .x13).toNat).1 := by rw [hcnt]; exact hb3
        rw [powersM_eq_pst]
        refine ⟨k + 1, BitVec.ofNat 64 P, [⟨P, alignSize (16 * (regs .x13).toNat)⟩], List.replicate (k + 1) [],
          ?_,
          by rw [ep, l88'], by rw [el, hlen3, hcnt, pst_len], by rw [hcnt, pst_len], by omega, ?_,
          .inr ⟨by simp only [GenF.Layouts.E.byteSize]; omega, _, rfl, hP0.symm, by rw [hcnt]⟩,
          by rw [hcnt, pst_len, List.length_replicate], fun j hj _ => ⟨hb3' j hj,
            List.getElem_replicate ..⟩, by rw [List.flatten_replicate_nil, List.append_nil]⟩
        · rw [ec, l80']; exact BitVec.eq_of_toNat_eq (by rw [hcnt]; simp; omega)
        · rw [hP0]; simp only [GenF.Layouts.E.byteSize]; omega
      · rw [List.mem_singleton.1 hb]
        simp only [Hole.stop] at hstop ⊢
        refine ⟨hB.2.2.2, by rw [powersP_pos (by omega)]; omega, hB0, hB1⟩
    · have hk1 : k + 1 < (regs .x13).toNat := by
        have : (regs .x13).toNat ≠ k + 1 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; simp; omega))
        omega
      refine ih _ _ ⟨hk1, hB, hn, hS3 _ rfl rfl rfl rfl, ?_, ?_, ?_, ?_, rfl, hlen3, hb3⟩
      · rv_mem; exact BitVec.eq_of_toNat_eq (by simp; omega)
      · rv_mem; exact BitVec.eq_of_toNat_eq (by simp)
      · rv_mem; rw [pst_succ, hq]
      · rv_mem; rw [pst_succ, hq]
  · exact absurd (congrArg BitVec.toNat hc) (by rw [BitVec.toNat_ofNat]; omega)

/-- **The loop**: from label 123 with `n + 1` powers left, out to label 130. -/
theorem loop123 (F : Fx env p i L needC top m0) {regs : Reg → Word} {τ P : Nat} (h2r : regs .x2 = top)
    (h130 : ∀ bufs R M, I130 env top live τ regs m0 bufs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ n k R M, k + n + 1 = (regs .x13).toNat → I123 env top live τ regs m0 P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩
  | 0, _, R, M, hk, hI => step123 F h2r (fun _ _ h => absurd h.1 (by omega)) h130 R M hI
  | n + 1, k, R, M, hk, hI =>
    step123 F h2r (fun R' M' h => loop123 F h2r h130 n (k + 1) R' M' (by omega) h) h130 R M hI

end Rv64mc.ProofF.Field.Powers
