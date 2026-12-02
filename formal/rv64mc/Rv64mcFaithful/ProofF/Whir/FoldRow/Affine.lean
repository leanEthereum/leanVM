/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Affine

  **A round's head** (labels 72 to 113): the round's address saved, the length halved; with no pair left, back to the
  outer loop's test (label 68); else `affine = alpha + beta * x` by two calls of `clmul` (`ClmulC`) and the inlined
  reductions, its limbs named by `FoldRowW.limbs_aff` (labels 97 and 114), to the planes' spill (label 114).

  ## Main results

  * `affine`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Defs
import Rv64mcFaithful.ProofF.Shared.Contracts.Field

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared Rv64mc.Spec.Field
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Whir.FoldRowW (cur part limbs_aff)
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

/-- Halving the length as the code does. -/
theorem ushr1 {n : Nat} (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pow_one]
  omega

set_option rv_sym.heap true in
theorem affine {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC need : Nat}
    (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
    (hn : 0x200 + needC ≤ need) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {n0 : Nat} {values : List E} {rs : List FoldRound} {k : Nat}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hrs : (regs .x12).toNat + 32 * rs.length < 2 ^ 64)
    (hro : (regs .x12).toNat + 32 * rs.length ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x12).toNat)
    (hcl : (cur values (BF64.ofBitVec (regs .x11)) rs k).length < 2 ^ 64)
    (hPt : 0 < (cur values (BF64.ofBitVec (regs .x11)) rs k).length →
      P.toNat + 16 * (cur values (BF64.ofBitVec (regs .x11)) rs k).length ≤ env.alloc.top)
    (h136 : ∀ R M, R .x2 = top + 0xfffffffffffffe00#64 → Masks R →
      BufE M P (cur values (BF64.ofBitVec (regs .x11)) rs (k + 1)) →
      FrameAt M top (outL top ret (regs .x12 + BitVec.ofNat 64 (32 * rs.length)) P regs
        (cur values (BF64.ofBitVec (regs .x11)) rs (k + 1)).length ++
        [(top + 0xfffffffffffffe30#64, regs .x12 + BitVec.ofNat 64 (32 * k))]) →
      M.code = m.code → env.Static M → FrameW (BW env top P n0) m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hk : k < rs.length)
    (h228 : ∀ R M, R .x2 = top + 0xfffffffffffffe00#64 →
      R .x10 = (Model.limbs ((rs[k]'hk).alpha + Model.mulKE (rs[k]'hk).beta (BF64.ofBitVec (regs .x11)))).1 →
      R .x9 = (Model.limbs ((rs[k]'hk).alpha + Model.mulKE (rs[k]'hk).beta (BF64.ofBitVec (regs .x11)))).2 →
      Masks R → 0 < (cur values (BF64.ofBitVec (regs .x11)) rs k).length / 2 →
      BufE M P (cur values (BF64.ofBitVec (regs .x11)) rs k) →
      FrameAt M top (outL top ret (regs .x12 + BitVec.ofNat 64 (32 * rs.length)) P regs
        ((cur values (BF64.ofBitVec (regs .x11)) rs k).length / 2) ++
        [(top + 0xfffffffffffffe30#64, regs .x12 + BitVec.ofNat 64 (32 * k))]) →
      M.code = m.code → env.Static M → FrameW (BW env top P n0) m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩)
    (hI : OutI env top ret P regs m n0 values rs k R M)
    (hra : (regs .x12).toNat % 8 = 0)
    (hw : ∀ o : Nat, o + 8 ≤ 32 → inWindow (regs .x12 + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 o) 8 = true)
    (hr0 : M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k)) = (Model.limbs (rs[k]'hk).alpha).1)
    (hr1 : M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 8#64) = (Model.limbs (rs[k]'hk).alpha).2)
    (hr2 : M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 16#64) = (Model.limbs (rs[k]'hk).beta).1)
    (hr3 : M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 24#64) = (Model.limbs (rs[k]'hk).beta).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, h12, ⟨m18, m23, m25, m19, m20, m22, m26⟩, -, hB, ⟨X, hmem⟩, hcode, hS, hFW⟩ := hI
  have hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat := by omega
  simp only [outL, saves, base, List.cons_append, List.nil_append, wr] at hmem
  have hw24 := hw 24 (by omega)
  have hw16 := hw 16 (by omega)
  have hw8 := hw 8 (by omega)
  have hw0 := hw 0 (by omega)
  simp only [BitVec.add_zero] at hw0
  have hrcN : (regs .x12 + BitVec.ofNat 64 (32 * k)).toNat = (regs .x12).toNat + 32 * k := toNat_add_ofNat (by omega)
  generalize hrc : regs .x12 + BitVec.ofNat 64 (32 * k) = rc at h12 hr0 hr1 hr2 hr3 hw24 hw16 hw8 hw0 hrcN
  have e24 : (rc + 24#64).toNat = rc.toNat + 24 := toNat_add_ofNat (by omega)
  have e16 : (rc + 16#64).toNat = rc.toNat + 16 := toNat_add_ofNat (by omega)
  have e8 : (rc + 8#64).toNat = rc.toNat + 8 := toNat_add_ofNat (by omega)
  have hsl := hW.stackLimit_ge
  have et30 : (top + 0xfffffffffffffe30#64).toNat = top.toNat - 0x1d0 := toNat_neg rfl (by omega)
  have et38 : (top + 0xfffffffffffffe38#64).toNat = top.toNat - 0x1c8 := toNat_neg rfl (by omega)
  have rnd : ∀ o, o < 32 → ¬ StackW env (top + 0xfffffffffffffe00#64) (fun _ => False) (rc + BitVec.ofNat 64 o) :=
    fun o ho h => by
      have e : (rc + BitVec.ofNat 64 o).toNat = rc.toNat + o := toNat_add_ofNat (by omega)
      rcases h with ⟨h1, h2⟩ | h
      · rw [e, toNat_neg (k := 0x200) rfl (by omega)] at *; omega
      · exact h
  have rne : ∀ o, o < 32 → ∀ q, q ≤ 0x200 → ∀ c : Word, c.toNat + q = 2 ^ 64 → rc + BitVec.ofNat 64 o ≠ top + c :=
    fun o ho q hq c hc h => by
      have e : (rc + BitVec.ofNat 64 o).toNat = rc.toNat + o := toNat_add_ofNat (by omega)
      have e' : (top + c).toNat = top.toNat - q := toNat_neg hc (by omega)
      have := congrArg BitVec.toNat h
      omega
  have hR := And.intro h2 (And.intro h12 (And.intro m18 (And.intro m23 (And.intro m25 (And.intro m19
    (And.intro m20 (And.intro m22 m26)))))))
  rv_introT hR
  rv_symTH hp stop [136, 158] with [hL, hlim]
  all_goals try first | exact hw24 | omega
  · have hz : (cur values (BF64.ofBitVec (regs .x11)) rs k).length / 2 = 0 := by
      rw [ushr1 hcl] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hl : (cur values (BF64.ofBitVec (regs .x11)) rs (k + 1)).length = 0 := by
      rw [Rv64mc.Proof.Whir.FoldRowW.cur_succ hk, Rv64mc.Proof.Whir.FoldRowW.round_length, hz]
    refine h136 _ _ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (fun t ht => absurd ht (by omega)) ?_ ?_ ?_ ?_
    rotate_left 8
    · rw [hrc]
      refine FrameAt.of ?_
      simp only [outL, saves, base, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (rv_mem; try rfl)
      rw [hl, ← hz]
      exact ushr1 hcl
    · simp only [MachineState.code_setMem]; exact hcode
    · rv_staticTH
    · rv_frameTH
    all_goals (rv_mem; rfl)
  refine total_upd .x10 (v := (Model.limbs (rs[k]'hk).beta).2) ?_ ?_
  · rv_mem
    exact hr3
  rv_symTH hp stop [168] with [hL, hlim] using [hC]
  all_goals try first | exact hw8 | omega
  have f1 := hret1_14
  have c1 := hret1_19
  refine total_upd .x13 (v := (Model.limbs (rs[k]'hk).alpha).2) ?_ ?_
  · rv_mem
    rw [hret1_14 _ (rnd 8 (by omega)), MachineState.getMem_setMem_ne (rne 8 (by omega) 0x1c8 (by omega) _ rfl),
      MachineState.getMem_setMem_ne (rne 8 (by omega) 0x1d0 (by omega) _ rfl)]
    exact hr1
  rv_symTH hp stop [176] with [hL, hlim]
  all_goals try first | exact hw16 | omega
  refine total_upd .x12 (v := (Model.limbs (rs[k]'hk).beta).1) ?_ ?_
  · rv_mem
    rw [hret1_14 _ (rnd 16 (by omega)), MachineState.getMem_setMem_ne (rne 16 (by omega) 0x1c8 (by omega) _ rfl),
      MachineState.getMem_setMem_ne (rne 16 (by omega) 0x1d0 (by omega) _ rfl)]
    exact hr2
  rv_symTH hp stop [194] with [hL, hlim]
  refine total_upd .x9 (v := (Model.limbs ((rs[k]'hk).alpha +
    Model.mulKE (rs[k]'hk).beta (BF64.ofBitVec (regs .x11)))).2) ?_ ?_
  · rv_mem
    rw [limbs_aff]
    simp only [Model.baseMul, reduce_eq_reduce64]
    field_norm
    ac_rfl
  rv_symTH hp stop [204] with [hL, hlim] using [hC]
  all_goals try first | exact hw0 | omega
  refine total_upd .x12 (v := (Model.limbs (rs[k]'hk).alpha).1) ?_ ?_
  · rv_mem
    have r0 := rnd 0 (by omega)
    have q0 := rne 0 (by omega) 0x1c8 (by omega) 0xfffffffffffffe38#64 rfl
    have q1 := rne 0 (by omega) 0x1d0 (by omega) 0xfffffffffffffe30#64 rfl
    simp only [BitVec.add_zero] at r0 q0 q1
    rw [hret1_14 _ r0, f1 _ r0, MachineState.getMem_setMem_ne q0, MachineState.getMem_setMem_ne q1]
    exact hr0
  rv_symTH hp stop [228] with [hL, hlim]
  refine total_upd .x10 (v := (Model.limbs ((rs[k]'hk).alpha +
    Model.mulKE (rs[k]'hk).beta (BF64.ofBitVec (regs .x11)))).1) ?_ ?_
  · rv_mem
    rw [limbs_aff]
    simp only [Model.baseMul, reduce_eq_reduce64]
    field_norm
    ac_rfl
  have hht := hW.heapEnd_le
  refine h228 _ _ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left 10
  · by_contra hn
    exact hc (by rw [ushr1 hcl, show (cur values (BF64.ofBitVec (regs .x11)) rs k).length / 2 = 0 by omega])
  · refine BufE.frame hB (W := fun a => env.stackLimit.toNat ≤ a.toNat) (fun a ha => ?_) fun t ht => ?_
    · have hlt : a.toNat < env.stackLimit.toNat := by simp only at ha; omega
      have hs : ¬ StackW env (top + 0xfffffffffffffe00#64) (fun _ => False) a := by
        rintro (⟨h1, -⟩ | h)
        · omega
        · exact h
      rw [hret1_14 a hs, f1 a hs, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero]
      have hPt' := hPt (by omega)
      have pk : (P + BitVec.ofNat 64 (16 * t)).toNat = P.toNat + 16 * t := toNat_add_ofNat (by omega)
      have pk8 : (P + BitVec.ofNat 64 (16 * t) + 8#64).toNat = P.toNat + 16 * t + 8 := by
        rw [toNat_add_ofNat (by rw [pk]; omega), pk]
      exact ⟨fun h => by omega, fun h => by omega⟩
  · rw [hrc]
    refine FrameAt.of ?_
    simp only [outL, saves, base, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; try rfl)
    exact ushr1 hcl
  · simp only [hret1_19, c1, MachineState.code_setMem]; exact hcode
  · exact hret1_15
  · intro a ha
    have hs : ¬ StackW env (top + 0xfffffffffffffe00#64) (fun _ => False) a := by
      rintro (⟨h1, h2⟩ | h)
      · exact ha (.inl ⟨h1, by rw [toNat_neg (k := 0x200) rfl (by omega)] at h2; omega⟩)
      · exact h
    have n38 : a ≠ top + 0xfffffffffffffe38#64 := fun h => ha (.inl ⟨by rw [h, et38]; omega, by rw [h, et38]; omega⟩)
    have n30 : a ≠ top + 0xfffffffffffffe30#64 := fun h => ha (.inl ⟨by rw [h, et30]; omega, by rw [h, et30]; omega⟩)
    rw [hret1_14 a hs, f1 a hs, MachineState.getMem_setMem_ne n38, MachineState.getMem_setMem_ne n30]
    exact hFW a ha
  all_goals (rv_mem; rfl)

end Rv64mc.ProofF.Whir.FoldRow
