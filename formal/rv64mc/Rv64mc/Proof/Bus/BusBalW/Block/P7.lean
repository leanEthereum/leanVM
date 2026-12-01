/-
  Rv64mc.Proof.Bus.BusBalW.Block.P7

  The block's weight with values (template labels 741 to 763): `BusBalT.b1_5a` again, `padding_weight`'s value
  (`PaddingWeightOwnT`'s post) over the point's first `logRows` coordinates read from memory (`xsOf_take`) and the
  block's rows, times `T2[j]` (`E::mul`'s post, `Model.eMul_eq`), in `x10`, `x11`; the calls write nothing of the
  caller's (`KC`, from `BusBalT.dmem_none`).

  ## Main definitions

  * `KC`

  ## Main results

  * `KC.trans`, `kc_call`, `xsOf_take`, `blk_words`, `b1_5ag`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P6

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)

/-- **What a call writing nothing of the caller's keeps**: `NEXT` no lower, every word below `NEXT`, every word
    from `sp` up and every static word (at or above the heap's end, below the stack, not `NEXT`'s word). -/
def KC (env : Env) (top : Word) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    (∀ c : Word, (c.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ c.toNat) → X.getMem c = M.getMem c) ∧
    ∀ c : Word, env.heapEnd.toNat ≤ c.toNat → c.toNat < env.stackLimit.toNat → c ≠ env.nextAddr →
      X.getMem c = M.getMem c

theorem KC.refl {env : Env} {top : Word} {M : MachineState} : KC env top M M :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem KC.trans {env : Env} {top : Word} {M X Y : MachineState} (h1 : KC env top M X) (h2 : KC env top X Y) :
    KC env top M Y :=
  ⟨by have := h1.1; have := h2.1; omega, fun c hc => (h2.2.1 c (by have := h1.1; omega)).trans (h1.2.1 c hc),
    fun c a b d => (h2.2.2 c a b d).trans (h1.2.2 c a b d)⟩

/-- **`KC` across a call writing nothing of the caller's.** -/
theorem kc_call {env : Env} {top sp : Word} {M X : MachineState} (hf : env.Frame sp (fun _ => False) M X)
    (kk : ∀ c : Word, (c.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ c.toNat) → X.getMem c = M.getMem c) :
    KC env top M X :=
  ⟨hf.1, kk, fun _ h1 h2 h3 => frame_static hf (fun _ h => h.elim) h1 h2 h3⟩

/-- **The `n` `E`s read from `q`** are the list's first `n`. -/
theorem xsOf_take {M : MachineState} {q : Word} {xs : List E} (h : EListAt M q (xs.map Model.limbs)) {n : Nat}
    (hn : n ≤ xs.length) : xsOf M q n = xs.take n := by
  apply List.ext_getElem (by simp [xsOf]; omega)
  intro i h1 h2
  simp only [xsOf, List.getElem_ofFn, List.getElem_take]
  have he := h.2 i (by simp only [List.length_map]; simp [xsOf] at h1; omega)
  simp only [List.getElem_map, EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1,
    BitVec.add_zero] at he
  rw [he.1, he.2]
  exact Model.ofLimbsW_limbs _

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **Block `j`'s log-rows and rows words**, read in `M` (the block below `NEXT` at the entry). -/
theorem blk_words {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {b : BusBlock} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk : k < 3) (h : BMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) b) :
    M.getMem (BB top k M1 j + 24#64) = BitVec.ofNat 64 b.logRows ∧
      M.getMem (BB top k M1 j + 32#64) = BitVec.ofNat 64 b.rows := by
  obtain ⟨b1, b2, -, -, -⟩ := blk_at hC hk h
  obtain ⟨-, hl, -, hr, -⟩ := hb
  simp only [Layouts.BusBlock.log_rows, Layouts.BusBlock.rows] at hl hr
  have := (env.next m).isLt
  simp only [BB] at hl hr ⊢
  refine ⟨?_, ?_⟩
  · rw [← hl]; exact base_m hC hlim h.1.1 (by rw [toNat_add_ofNat (by omega)]; omega)
  · rw [← hr]; exact base_m hC hlim h.1.1 (by rw [toNat_add_ofNat (by omega)]; omega)

set_option rv_sym.heap true in
/-- **The block's weight with values** (labels 741 to 763). -/
theorem b1_5ag (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nP nM nB nI : Nat} (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need)
    (hnB : 1152 + nB ≤ need) (hnI : 1152 + nI ≤ need)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hmul : Field.EMulT.specT env p L.mul.idx nM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat) (b : BusBlock)
    (point : List E) (w : E) (y19 y18 : Word) (M : MachineState) (hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) b)
    (hpt : EListAt M (M.getMem (top + 18446744073709550704#64)) (point.map Model.limbs))
    (hpl : (M.getMem (top + 18446744073709550696#64)).toNat = point.length)
    (hnext : ∀ R X, BHInv env ret top regs m k M1 t1 t2 t3 cnt j R X → KC env top M X → R .x19 = y19 →
      R .x18 = y18 →
      R .x10 = (Model.limbs (w * Model.paddingWeightRust (point.take b.logRows) (BitVec.ofNat 64 b.rows))).1 →
      R .x11 = (Model.limbs (w * Model.paddingWeightRust (point.take b.logRows) (BitVec.ofNat 64 b.rows))).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, X⟩) :
    ∀ R, BGInv env ret top regs m k M1 t1 t2 t3 cnt j R M → R .x19 = y19 → R .x18 = y18 →
      R .x27 = (Model.limbs w).1 → R .x25 = (Model.limbs w).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1482, ret, top⟩ :: rest, R, M⟩ := by
  intro R ⟨h2, h8, hk3, h24, h9, h23, h20, h22, h21, hG⟩ h19 h18 h27 h25
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 hG.1
  obtain ⟨elr, er⟩ := blk_words hC hlim hk3 hG.1 hb
  have eo : M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64) = OWm top k M1 j m :=
    ow_m hC hlim hk3 hG.1
  have hB := hG.1.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨R1, hI⟩ := hG.1.1.2.1
  have hF := lframe_keep (linv_lframe hI) hG.1.1.2.2.1 hG.1.1.2.2.2.1 hlim
  have ec0 : M.getMem (top + 18446744073709550656#64) = m.getMem (regs .x11 + 16#64) := hF.2.2.2.2.2.2.1
  have eb8 : M.getMem (top + 18446744073709550648#64) = m.getMem (regs .x11 + 8#64) := hF.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x23 = BitVec.ofNat 64 k ∧ R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) ∧
      R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) ∧ R .x19 = y19 ∧ R .x18 = y18 ∧
      R .x27 = (Model.limbs w).1 ∧ R .x25 = (Model.limbs w).2 := ⟨h2, h8, h24, h23, h20, h22, h21, h19, h18, h27, h25⟩
  have hX := PLift.up hG
  clear hB h2 h8 h24 h9 h23 h20 h22 h21 hG hI hF h19 h18 h27 h25
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3 eo elr er
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  have hpw' : HoldsT env p L.paddingWeight.idx nP
      (PWPre env (xsOf M (M.getMem (top + 18446744073709550704#64)) (M.getMem (B + 24#64)).toNat))
      (Spec.Multilinear.PaddingWeight.Post
        (xsOf M (M.getMem (top + 18446744073709550704#64)) (M.getMem (B + 24#64)).toNat)) := by
    unfold PWPre; exact hpw _
  rv_introT hR
  rv_symT hp stop [1526] with [hL, hlim, hnP, hnM, hnB, hnI] using [hpw', hmul, hpb, hsf]
  all_goals subst hBd
  · unfold PWPre
    refine pw_pre hlim hX.down (BitVec.le_def.mp hc) ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
  · obtain ⟨g3, p3, l3⟩ := gmem_none hC hlim hX.down hret3_14 hret3_18 hret3_15 keep3_1
    obtain ⟨g4, p4, l4⟩ := gmem_none hC hlim g3 hret4_14 hret4_18 hret4_15 keep4_1
    have k3 := (dmem_none hC.tO hlim hX.down.1.1 hret3_14 hret3_18 hret3_15 keep3_1).2
    have k4 := (dmem_none hC.tO hlim g3.1.1 hret4_14 hret4_18 hret4_15 keep4_1).2
    have hlr : (M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 24#64)).toNat ≤ point.length := by
      have := BitVec.le_def.mp hc; rw [hpl] at this; exact this
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    refine hnext _ _ ⟨rfl, rfl, hk3, (BitVec.ofNat_add j 1).symm, rfl, rfl, ?_, ?_, ?_, ?_, g4⟩
      ((kc_call hret3_14 k3).trans (kc_call hret4_14 k4)) rfl rfl ?_ ?_
    · simp only [Tactic.rf_get_x9]; rw [eb8, sh80, eo]
    · have := BitVec.lt_def.mp hc_1
      rw [ec0, eo] at this
      exact this
    · simp only [Tactic.rf_get_x22]; rw [p4, p3]
    · simp only [Tactic.rf_get_x21]; rw [l4, l3]
    · simp only [Tactic.rf_get_x10]
      rw [xsOf_take hpt hlr, elr, er, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb.2.2.1]
      simp only [Prod.mk.eta, Model.eMul_eq]
    · simp only [Tactic.rf_get_x11]
      rw [xsOf_take hpt hlr, elr, er, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb.2.2.1]
      simp only [Prod.mk.eta, Model.eMul_eq]

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.b1_5ag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.b1_5ag
