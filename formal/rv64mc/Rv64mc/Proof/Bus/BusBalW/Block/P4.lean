/-
  Rv64mc.Proof.Bus.BusBalW.Block.P4

  The block's inner loop with values (template labels 715 to 727): `BusBalT.il_loop` again, with the constant form
  holding the block's form after its first `c` coordinates (`bfPart`). At label 725 `add_scaled`'s functional
  precondition: `self` the constant form (a `self` value over `NEXT` at label 692), `other` coordinate `c`'s terms
  (the block's coordinates at the entry, kept below `NEXT` there: `oth725`), the weight the side's weights' entry
  `c`, read through `Low` (`w725`); after it, `Low` again (`low_add`).

  ## Main definitions

  * `ILInvG`, `BFInvG`

  ## Main results

  * `low_add`, `oth725`, `w725`, `il_loopG`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P3

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff ExtraF OthV)
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- At label 715, coordinate `c`, with values: `ILInv`, `CnMem` at `NEXT Ms`, `Low` since `Ms`, the constant form
    holding `bfPart b ws beta c`. -/
def ILInvG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (Ms : MachineState) (b : BusBlock) (ws : List E) (beta : E) (c : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ILInv env ret top regs m k M1 t1 t2 t3 cnt j c R M ∧
    CnMem env ret top regs m k M1 t1 t2 t3 cnt j (env.next Ms).toNat M ∧ Low env (env.next Ms).toNat top Ms M ∧
    SelfV env (env.next Ms) (CC top) M (bfPart b ws beta c).terms

/-- At label 727 with values: `BFInv`, `CnMem` at `NEXT Ms`, `Low` since `Ms`, the constant form holding the
    block's form. -/
def BFInvG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (Ms : MachineState) (b : BusBlock) (ws : List E) (beta : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BFInv env ret top regs m k M1 t1 t2 t3 cnt j R M ∧
    CnMem env ret top regs m k M1 t1 t2 t3 cnt j (env.next Ms).toNat M ∧ Low env (env.next Ms).toNat top Ms M ∧
    SelfV env (env.next Ms) (CC top) M (Model.blockFormRust b ws beta).terms

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`Low` across `add_scaled` into the constant form**: it writes the constant form's header and its buffer, at
    or above `Nc`, and fresh memory. -/
theorem low_add {out' : Word → Prop} {k j Nc : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word}
    (hC : Ctx env top regs m) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (CC top) 24 a ∨ InRange (vecPtr M (CC top)) (40 * (vecCap M (CC top)).toNat) a)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a) :
    Low env Nc top M X := by
  have hlay := env.layout
  have htop := hW.top_le
  have hcb := cc_buf hM
  obtain ⟨hX, -, -, -, -, -, hn0, hNc, -⟩ := hM
  have hnM := hX.1.1.1.2.1
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hout' : ∀ a, out' a → (top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) ∨
      (Nc ≤ a.toNat ∧ a.toNat < (env.next X).toNat) := fun a h => by
    rcases hout a h with h | h
    · unfold InRange at h; rw [eC] at h; exact .inl ⟨by omega, by omega⟩
    · unfold InRange at h
      rcases hcb with h0 | h0
      · omega
      · exact .inr ⟨by omega, by have := hf.1; omega⟩
  obtain ⟨-, kk⟩ := xmem_out hC hlim hX hn0 hf hc hs hout' hk
  intro a ha
  by_cases hs : env.heapEnd.toNat ≤ a.toNat ∧ a.toNat < env.stackLimit.toNat ∧ a ≠ env.nextAddr
  · refine frame_static hf (fun c h => ?_) hs.1 hs.2.1 hs.2.2
    rcases hout' c h with h | h
    · exact .inr (by omega)
    · exact .inl (by have := hf.2.1; omega)
  replace ha := ha.imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.resolve_right hs
  refine kk a (by omega) fun h => ?_
  rcases hout a h with h | h
  · unfold InRange at h; rw [eC] at h; omega
  · unfold InRange at h; rcases hcb with h0 | h0 <;> omega

/-- **Coordinate `c`'s terms as `add_scaled`'s `other`** at label 725: the block's coordinates at the entry, below
    `NEXT` there, kept in `M`; apart from the constant form. -/
theorem oth725 {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {b : BusBlock} {c : Nat}
    (hC : Ctx env top regs m) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M) (hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) b)
    (hI : ∀ f ∈ b.coordinates, MonoOk f) (hc : c < b.coordinates.length) :
    (NCm top k M1 j m).toNat = b.coordinates.length ∧
      OthV env 0#64 (env.next m) (CC top) (M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * c) + 8#64)) M
        b.coordinates[c].terms ∧
      (M.getMem (CPm top k M1 j m + BitVec.ofNat 64 (24 * c) + 16#64)).toNat = b.coordinates[c].terms.length := by
  have hlay := env.layout
  have htop := hW.top_le
  have hnext := hW.next_ge
  have hcb := cc_buf hM
  have hn0 := hM.2.2.2.2.2.2.1
  have hBm := hM.1.1
  have hnM := hBm.1.1.2.1
  have hkeep : ∀ a : Word, a.toNat < (env.next m).toNat → M.getMem a = m.getMem a := fun a ha =>
    base_m hC hlim hBm ha
  obtain ⟨⟨ptr, cap, hv, hl⟩, -⟩ := hb
  simp only [Layouts.BusBlock.coordinates, BitVec.add_zero] at hv
  have ep : CPm top k M1 j m = ptr := by
    have := hv.ptr_eq; simp only [vecPtr, Layouts.Vec.ptr] at this; simpa [CPm] using this
  have hcl := hv.cap_lt
  have hle := hv.len_le
  have en : (NCm top k M1 j m).toNat = b.coordinates.length := by
    have := hv.len_eq; simp only [vecLen, Layouts.Vec.len] at this
    simp only [NCm]; rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Env.Live at hl
  simp only [Layouts.Form.byteSize] at hl
  have hnx := (env.next m).isLt
  have eC : (ptr + BitVec.ofNat 64 (24 * c)).toNat = ptr.toNat + 24 * c := toNat_add_ofNat (by omega)
  have hF0 := hv.elems c hc
  simp only [Layouts.Form.byteSize] at hF0
  have hF : Spec.Layout.FormIn 0#64 (env.next m) M (ptr + BitVec.ofNat 64 (24 * c)) b.coordinates[c] :=
    Layout.FormInKeep.formIn_keep hF0
      (fun jj hj => hkeep _ (by rw [toNat_add_ofNat (by omega), eC]; omega)) fun a _ h2 => hkeep a h2
  obtain ⟨q, cq, hvq, hbq⟩ := hF
  have hclq := hvq.cap_lt
  have hleq := hvq.len_le
  rw [ep]
  have eCC : (CC top).toNat = top.toNat - 176 := by tn
  refine ⟨en, ⟨?_, hBm.1.1.1, fun t ht i hi => hI _ (List.getElem_mem hc) t ht i hi,
    .inl (by have := hBm.1.1.1; rw [eCC]; omega), ?_⟩, ?_⟩
  · have e8 : M.getMem (ptr + BitVec.ofNat 64 (24 * c) + 8#64) = q := hvq.ptr_eq
    rw [e8]; exact hvq.elems
  · rcases hcb with h0 | h0
    · exact .inl h0
    · exact .inr (.inl (by omega))
  · have e16 : M.getMem (ptr + BitVec.ofNat 64 (24 * c) + 16#64) = BitVec.ofNat 64 b.coordinates[c].terms.length :=
      hvq.len_eq
    rw [e16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The weights' entry `c` read through `Low`** (cursor `a + 8 + 16 c`): its limbs. The weights live or static
    (their static words below the stack and not `NEXT`'s word). -/
theorem w725 {top : Word} {Ms M : MachineState} {q : Word} {ws : List E} {c : Nat}
    (hws : EListAt Ms q (ws.map Model.limbs))
    (hlv : env.Live Ms q (16 * ws.length) ∨ env.heapEnd.toNat ≤ q.toNat)
    (hsb : ∀ b, InRange q (16 * ws.length) b → env.heapEnd.toNat ≤ b.toNat →
      b.toNat < env.stackLimit.toNat ∧ b ≠ env.nextAddr)
    (hL : Low env (env.next Ms).toNat top Ms M) (hc : c < ws.length) :
    M.getMem (q + 8#64 + BitVec.ofNat 64 (16 * c) + 18446744073709551608#64) = (Model.limbs (ws.getD c 0)).1 ∧
      M.getMem (q + 8#64 + BitVec.ofNat 64 (16 * c)) = (Model.limbs (ws.getD c 0)).2 := by
  have hq := hws.1
  simp only [List.length_map, Layouts.E.byteSize] at hq
  have rd : ∀ b : Word, InRange q (16 * ws.length) b → M.getMem b = Ms.getMem b := fun b hb => by
    by_cases hh : env.heapEnd.toNat ≤ b.toNat
    · exact hL b (.inr (.inr (.inr (.inr ⟨hh, hsb b hb hh⟩))))
    · refine hL b (.inl ?_)
      unfold InRange at hb
      rcases hlv with h | h
      · unfold Env.Live at h; omega
      · omega
  have e1 : q + 8#64 + BitVec.ofNat 64 (16 * c) + 18446744073709551608#64 =
      q + BitVec.ofNat 64 (Layouts.E.byteSize * c) + BitVec.ofNat 64 Layouts.E.c0 := by
    apply BitVec.eq_of_toNat_eq; simp only [Layouts.E.byteSize, Layouts.E.c0]; tn
  have e2 : q + 8#64 + BitVec.ofNat 64 (16 * c) =
      q + BitVec.ofNat 64 (Layouts.E.byteSize * c) + BitVec.ofNat 64 Layouts.E.c1 := by
    apply BitVec.eq_of_toNat_eq; simp only [Layouts.E.byteSize, Layouts.E.c1]; tn
  have he := hws.2 c (by simpa using hc)
  simp only [List.getElem_map] at he
  rw [List.getD_eq_getElem _ _ hc, e1, e2]
  refine ⟨?_, ?_⟩
  · rw [rd _ (by unfold InRange; simp only [Layouts.E.byteSize, Layouts.E.c0]; constructor <;> tn)]; exact he.1
  · rw [rd _ (by unfold InRange; simp only [Layouts.E.byteSize, Layouts.E.c1]; constructor <;> tn)]; exact he.2

/-- Block `j`'s coordinates' count is the block's. -/
theorem ncm_len {k j : Nat} {M1 : MachineState} {b : BusBlock} (hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) b) :
    (NCm top k M1 j m).toNat = b.coordinates.length := by
  obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hb
  simp only [Layouts.BusBlock.coordinates, BitVec.add_zero] at hv
  have hcl := hv.cap_lt
  have hle := hv.len_le
  have := hv.len_eq; simp only [vecLen, Layouts.Vec.len] at this
  simp only [NCm]; rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option rv_sym.heap true in
/-- **The inner loop with values** (labels 715 to 727). -/
theorem il_loopG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nB : Nat} (hnS : 1152 + nS ≤ need) (hnB : 1152 + nB ≤ need)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (haddF : Layout.AddScaledF.SpecF env p L.addScaled.idx nS)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat) (Ms : MachineState)
    (b : BusBlock) (ws : List E) (beta : E) (y19 y18 y27 y25 : Word)
    (hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) b) (hI : ∀ f ∈ b.coordinates, MonoOk f)
    (hws : EListAt Ms (RW top k 48 M1) (ws.map Model.limbs))
    (hlv : env.Live Ms (RW top k 48 M1) (16 * ws.length) ∨ env.heapEnd.toNat ≤ (RW top k 48 M1).toNat)
    (hsb : ∀ b, InRange (RW top k 48 M1) (16 * ws.length) b → env.heapEnd.toNat ≤ b.toNat →
      b.toNat < env.stackLimit.toNat ∧ b ≠ env.nextAddr)
    (hwl : (RW top k 56 M1).toNat = ws.length)
    (hnext : ∀ R M, BFInvG env ret top regs m k M1 t1 t2 t3 cnt j Ms b ws beta R M → R .x19 = y19 →
      R .x18 = y18 → R .x27 = y27 → R .x25 = y25 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ c, c + d = (NCm top k M1 j m).toNat ∧
      ILInvG env ret top regs m k M1 t1 t2 t3 cnt j Ms b ws beta c R M ∧
      R .x19 = y19 ∧ R .x18 = y18 ∧ R .x27 = y27 ∧ R .x25 = y25) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have eNC := ncm_len hb
  refine Total.loop (I := rvIsa) _ fun d R M ⟨c, hcd, ⟨hI0, hM, hLo, hSV⟩, h19, h18, h27, h25⟩ ih => ?_
  obtain ⟨h2, h8, hk3, h24, h9, h20, h22, h26, h23, h21, hcn, hcw, -⟩ := hI0
  have hcb : c < b.coordinates.length := by omega
  have hadd' := addG hadd haddF (bfPart b ws beta c) b.coordinates[c].terms (ws.getD c 0) (env.next Ms) 0#64
    (env.next m)
  obtain ⟨-, hO, hOl⟩ := oth725 hC hW hlim hM hb hI hcb
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
      R .x26 = RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) ∧
      R .x23 = CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) ∧ R .x19 = y19 ∧ R .x18 = y18 ∧
      R .x27 = y27 ∧ R .x25 = y25 := ⟨h2, h8, h24, h9, h20, h26, h23, h19, h18, h27, h25⟩
  obtain ⟨q1, q2, q3, hFc, hTc⟩ := crd_form hC hlim hM hk3 hcn
  have hww := wts_ok hM hk3
  have hwl' := inWindow_iff.mp hww.1
  have hhe := hW.heapEnd_le
  have hY := PLift.up (And.intro (win_w hww.1 hww.2 (c := c)) (And.intro
    (win_c q1 (by omega) q3 hcn) (And.intro hFc (And.intro hTc hwl'))))
  have hZ := PLift.up (w725 hws hlv hsb hLo (c := c))
  have hX := PLift.up (And.intro hM (And.intro hLo (And.intro hSV (And.intro hO hOl))))
  clear hB h2 h8 h24 h9 h20 h26 h23 hM q1 q2 q3 hFc hTc hww hwl' hLo hSV hO hOl h19 h18 h27 h25 hws hlv hsb
  generalize hQd : RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) = Qw at hR
  generalize hCd : CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) = Cw at hR
  generalize hBd : BB top k M1 j = B at hR
  generalize hr22 : R .x22 = w22 at h22
  generalize hr21 : R .x21 = w21 at h21
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hL, hlim, hnS, hnB] using [hadd', hpb]
  all_goals
    obtain ⟨hqw, hcw', hFc, hTc, hwl'⟩ := hY.down
    subst hQd hCd hBd
    have hW1 : (RW top k 56 M1).toNat + 1 < 2 ^ 64 := by omega
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).1
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).2.1
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).2.2.1
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).2.2.2
  · exact hcw'.1
  · exact hcw'.2.1
  · exact hcw'.2.2.1
  · exact hcw'.2.2.2
  · obtain ⟨c1, c2⟩ := cur_c (CPm top k M1 j m) c
    unfold AS7G
    refine pre725 hW hlim hX.down.1 (Layout.FormReprT.vecT_buf hFc.1).1 hFc.2
      (hTc.imp id fun h => by have := hX.down.1.2.2.2.2.2.2.1; omega) ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        reduceCtorEq, ite_false]
    · rw [c1, Runtime.VecHdrT.vecPtr_eq]
    · rw [c2, Runtime.VecHdrT.vecLen_eq]
  · obtain ⟨c1, c2⟩ := cur_c (CPm top k M1 j m) c
    have hcW := (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1
    obtain ⟨w1, w2⟩ := hZ.down (by omega)
    refine hide_iff.2 ⟨?_, hX.down.1.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩ <;>
      simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
    · exact hX.down.2.2.1
    · rw [c1]; exact hX.down.2.2.2.1
    · rw [c2]; exact hX.down.2.2.2.2
    · exact w1
    · exact w2
  all_goals
    have hM2 := cmem_add hC hW hlim hX.down.1 hret2_14 hret2_26 hret2_15
      (fun a h => by simpa only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] using h)
      keep2_1 ⟨⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩, hret2_22⟩ hret2_23 hret2_24
    have hLo2 := hX.down.2.1.trans (low_add hC hW hlim hX.down.1 hret2_14 hret2_26 hret2_15
      (fun a h => by simpa only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] using h)
      keep2_1)
    obtain ⟨hcW, e22⟩ := dec22 h22 hcw hW1 (by rw [← hr22]; exact hc_1)
  · have hc1 : c + 1 < (NCm top k M1 j m).toNat := by
      by_contra hn
      exact hc (by rw [hr22, hr21]; exact BitVec.eq_of_toNat_eq (by rw [e22, h21]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨c + 1, by omega, ⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hc1,
      by omega, _, hM2⟩, hM2, hLo2, ?_⟩, rfl, rfl, rfl, rfl⟩
    · simp only [Tactic.rf_get_x22]; rw [hr22, e22]; omega
    · simp only [Tactic.rf_get_x26]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x23]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x21]; rw [hr21]; exact h21
    · rw [bfPart_succ _ _ _ hcb]
      exact hide_iff.1 hret2_25
  · have hce : c + 1 = b.coordinates.length := by
      have := congrArg BitVec.toNat hc
      rw [hr22, hr21, e22, h21] at this
      omega
    refine hnext _ _ ⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, _, hM2⟩, hM2, hLo2, ?_⟩ rfl rfl rfl rfl
    rw [← bfPart_all, ← hce, bfPart_succ _ _ _ hcb]
    exact hide_iff.1 hret2_25

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.il_loopG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.il_loopG
