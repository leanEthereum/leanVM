/-
  Rv64mc.Proof.Bus.BusBalT.SideB10

  The block's weight (template labels 741 to 763): the owner checked against the tables' count
  (`panic_bounds_check` at 921), the block's coordinate count against the point's length (`slice_index_fail` at
  913), `padding_weight` over the point's first coordinates (`PaddingWeightOwnT`, the point's prefix as a list of
  `E`s read from memory, `xsOf`), `E::mul` by `T2[j]`. The calls write nothing of the caller's (`gmem_none`).

  ## Main definitions

  * `xsOf`, `PWPre`, `TB`, `BHInv`

  ## Main results

  * `gmem_none`, `pw_pre`, `b1_5a`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB9
import Rv64mc.Proof.Multilinear.PaddingWeightOwnT
import Rv64mc.Proof.Layout.FormEvaluateT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The `n` `E`s from `q` in `M`. -/
def xsOf (M : MachineState) (q : Word) (n : Nat) : List LeanVM.Parameters.E :=
  List.ofFn fun j : Fin n =>
    Model.ofLimbsW (M.getMem (q + BitVec.ofNat 64 (16 * j.1)), M.getMem (q + BitVec.ofNat 64 (16 * j.1) + 8#64))

/-- `padding_weight`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def PWPre (env : Env) (xs : List LeanVM.Parameters.E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Multilinear.PaddingWeightOwnT.PreT env xs regs m

/-- The owner's table (80 bytes each, the `Layout`'s tables), by the owner's entry word. -/
abbrev TB (top : Word) (regs : Reg → Word) (k : Nat) (M1 : MachineState) (j : Nat) (m : MachineState) : Word :=
  m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (80 * (OWm top k M1 j m).toNat)

/-- At label 763, after `E::mul`: the stack pointer, the result `x8`, `k` in `x23`, `j + 1` in `x24`, block `j`'s
    address in `x20`, the owner's table in `x9`, below the tables' count, the constant form's terms in `x22`, `x21`;
    `GMem`. -/
def BHInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ k < 3 ∧ R .x24 = BitVec.ofNat 64 (j + 1) ∧
    R .x23 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧ R .x9 = TB top regs k M1 j m ∧
    (OWm top k M1 j m).toNat < (m.getMem (regs .x11 + 16#64)).toNat ∧
    R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) ∧ GMem env ret top regs m k M1 t1 t2 t3 cnt j M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`GMem` across a call writing nothing of the caller's**, the constant form's header kept. -/
theorem gmem_none {k j : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h : GMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (hf : env.Frame (top + 18446744073709550464#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = M.getMem a) :
    GMem env ret top regs m k M1 t1 t2 t3 cnt j X ∧ vecPtr X (CC top) = vecPtr M (CC top) ∧
      vecLen X (CC top) = vecLen M (CC top) := by
  obtain ⟨⟨hD, hS, hL, hj, hc1, hc2⟩, hFC⟩ := h
  have hlay := env.layout
  obtain ⟨hD', kk⟩ := dmem_none hC.tO hlim hD hf hc hs hk
  have kx : ∀ x : Word, top.toNat - 1152 ≤ x.toNat → X.getMem x = M.getMem x := fun x h1 => kk x (.inr h1)
  have frd : FRD top M X := by
    constructor
    · intro x h1 _
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
    · intro x h1 _
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hh : ∀ b : Word, (CC top).toNat ≤ b.toNat → b.toNat < (CC top).toNat + 24 → X.getMem b = M.getMem b :=
    fun b h1 _ => kx b (by omega)
  obtain ⟨ep, el, -⟩ := hdr3 (by omega) hh
  refine ⟨⟨⟨hD', slT_keep (by omega) frd hS, slL_keep (by omega) frd hL, hj, hc1, hc2⟩,
    hFC.keep hf.1 hh fun b h1 h2 => kk b (.inl (by
      rcases hFC.foot with h0 | ⟨-, h0, -⟩
      · omega
      · omega))⟩, ep, el⟩

/-- **`padding_weight`'s precondition**: the point's first `n` coordinates (`n` at most its length), read from
    memory, a slice its caller owns. -/
theorem pw_pre {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : GMem env ret top regs m k M1 t1 t2 t3 cnt j M) {n : Word}
    (hn : n.toNat ≤ (M.getMem (top + 18446744073709550696#64)).toNat) {R : Reg → Word}
    (h2 : R .x2 = top + 18446744073709550464#64) (h10 : R .x10 = M.getMem (top + 18446744073709550704#64))
    (h11 : R .x11 = n) :
    Multilinear.PaddingWeightOwnT.PreT env (xsOf M (M.getMem (top + 18446744073709550704#64)) n.toNat) R M := by
  obtain ⟨⟨⟨hB, ⟨R1, hI⟩, hK, hnx, -⟩, -⟩, -⟩ := h
  have hP := (lframe_keep (linv_lframe hI) hK hnx hlim).2.1
  have hnM := hB.1.1.2.1
  have hb := hP.1.1.mono (Nat.le_refl _)
  have hlc := hP.1.2.1
  have hw : (M.getMem (top + 18446744073709550704#64)).toNat + 16 * n.toNat < 2 ^ 64 := by
    rcases hP.1.1 with h0 | ⟨-, h0, -⟩
    · omega
    · unfold Env.Live at h0; have := (env.next M).isLt; omega
  have hl : (xsOf M (M.getMem (top + 18446744073709550704#64)) n.toNat).length = n.toNat := List.length_ofFn
  unfold Multilinear.PaddingWeightOwnT.PreT
  rw [h2, h10, h11, hl]
  refine ⟨⟨?_, ?_⟩, OwnSlice.of_bufT hb (by omega) hnM⟩
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, List.length_map, hl, Nat.mod_eq_of_lt n.isLt]
  · have he := Field.ESumCopiedSafeT.elist (m := M) hw
    simp only [xsOf, List.map_ofFn]
    convert he using 2
    funext x
    simp only [Function.comp, Rv64mc.Model.limbs_ofLimbsW]

/-- `o << 6 + o << 4` is `80 o`. -/
theorem sh80 (o : Word) : o <<< 6 + o <<< 4 = BitVec.ofNat 64 (80 * o.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **The block's weight** (labels 741 to 763). -/
theorem b1_5a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nP nM nB nI : Nat} (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need)
    (hnB : 1152 + nB ≤ need) (hnI : 1152 + nI ≤ need)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hmul : Field.EMulT.specT env p L.mul.idx nM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BHInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BGInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hk3, h24, h9, h23, h20, h22, h21, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 hG.1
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
      R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) := ⟨h2, h8, h24, h23, h20, h22, h21⟩
  have hX := PLift.up hG
  clear hB h2 h8 h24 h9 h23 h20 h22 h21 hG hI hF
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3 eo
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
    refine hnext _ _ ⟨rfl, rfl, hk3, (BitVec.ofNat_add j 1).symm, rfl, rfl, ?_, ?_, ?_, ?_, g4⟩
    · simp only [Tactic.rf_get_x9]; rw [eb8, sh80, eo]
    · have := BitVec.lt_def.mp hc_1
      rw [ec0, eo] at this
      exact this
    · simp only [Tactic.rf_get_x22]; rw [p4, p3]
    · simp only [Tactic.rf_get_x21]; rw [l4, l3]

end Rv64mc.Proof.Bus.BusBalT
