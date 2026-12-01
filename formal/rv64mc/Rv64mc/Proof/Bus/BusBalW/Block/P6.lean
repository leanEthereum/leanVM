/-
  Rv64mc.Proof.Bus.BusBalW.Block.P6

  `add_scaled` into the owner's `Form` `k` with values (template labels 727 to 741): `BusBalT.b1_4` again over
  `add_scaled`'s two total contracts (`addG`). Its functional precondition: `self` the forms' `Form` `(owner, k)`, a
  `self` value by the forms' values and `FormsSep` (`selfV_forms`); `other` the constant form's terms, the block's
  form over `[NEXT Ms, NEXT)` (`oth740`: the owner's `Form` and its buffer pieces, below `NEXT Ms` by `CnMem`); the
  weight `T2[j]`'s limbs in `x27`, `x25`. After it, `VB` at the forms with `(owner, k)` added to (`vb_740`), as the
  mirror's `sideStepRust` modifies them (`modify_set`), the constant form's value kept (`selfV_foot`), and `KO`.

  ## Main results

  * `modify_set`, `forms_len`, `owm_eq`, `selfV_forms`, `oth740`, `b1_4g`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P5

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff ExtraF OthV)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

theorem modify_set {α : Type} {l : List α} {i : Nat} (h : i < l.length) (f : α → α) :
    l.modify i f = l.set i (f l[i]) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  rw [List.getElem_modify, List.getElem_set]
  split <;> rename_i he <;> simp_all

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The forms' counts**: the `Vec<Form>`s', each one's `Form`s'. -/
theorem forms_len {H : Word} {M : MachineState} {fs : List (List Form)}
    (hV : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (Spec.Bus.FormsAt env)) M H fs) :
    (vecLen M H).toNat = fs.length ∧
      ∀ i (hi : i < fs.length), (vecLen M (vecPtr M H + BitVec.ofNat 64 (24 * i))).toNat = fs[i].length := by
  obtain ⟨ptr, cap, hv, -⟩ := hV
  have ep : vecPtr M H = ptr := hv.ptr_eq
  have hcl := hv.cap_lt
  have hle := hv.len_le
  refine ⟨by rw [hv.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], fun i hi => ?_⟩
  obtain ⟨p2, c2, hv2, -⟩ := hv.elems i hi
  have hcl2 := hv2.cap_lt
  have hle2 := hv2.len_le
  rw [ep, hv2.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Block `j`'s owner word is its owner. -/
theorem owm_eq {k j : Nat} {M1 : MachineState} {b : BusBlock} (hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) b) :
    (OWm top k M1 j m).toNat = b.owner := by
  obtain ⟨-, -, -, -, -, ho, hlt⟩ := hb
  simp only [OWm]
  simp only [Layouts.BusBlock.owner] at ho
  rw [ho, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- **The forms' `Form` `(o, s)` a `self` value**, by the forms' values and `FormsSep`. -/
theorem selfV_forms {H : Word} {M : MachineState} {fs : List (List Form)}
    (hV : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (Spec.Bus.FormsAt env)) M H fs)
    (hS : FormsSep M (vecPtr M H) fs) {o s : Nat} (ho : o < fs.length) (hs : s < fs[o].length) :
    SelfV env 0#64 (FHd M (vecPtr M H) o s) M fs[o][s].terms :=
  ⟨(forms_get hV ho hs).2.2.2.2, fun t ht => hS o ho s hs t ht⟩

/-- **A `Form`'s heap lies in its region.** -/
theorem foot_in {lo hi h b : Word} {M : MachineState} {f : Form} (hF : Spec.Layout.FormIn lo hi M h f)
    (hb : FormFoot M h b) : lo.toNat ≤ b.toNat ∧ b.toNat < hi.toNat := by
  obtain ⟨q, cap, hv, hbuf⟩ := hF
  have hp : vecPtr M h = q := hv.ptr_eq
  have hc : vecCap M h = BitVec.ofNat 64 cap := hv.cap_eq
  have hl : vecLen M h = BitVec.ofNat 64 f.terms.length := hv.len_eq
  have hcl := hv.cap_lt
  have hle := hv.len_le
  rcases hb with hb | ⟨t, ht, hb⟩
  · unfold InRange at hb
    rw [hp, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    rcases hbuf with h0 | ⟨h1, h2⟩
    · omega
    · simp only [Layouts.VecUsizeE.byteSize] at h2; omega
  · rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    obtain ⟨q', cap', hv', hb', -⟩ := hv.elems.2 t ht
    have hcl' := hv'.cap_lt
    simp only [Layouts.VecUsizeE.byteSize] at hv'
    have hp' : vecPtr M (q + BitVec.ofNat 64 (40 * t)) = q' := hv'.ptr_eq
    have hc' : vecCap M (q + BitVec.ofNat 64 (40 * t)) = BitVec.ofNat 64 cap' := hv'.cap_eq
    unfold InRange at hb
    rw [hp, hp', hc', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    rcases hb' with h0 | ⟨h1, h2⟩
    · omega
    · omega

/-- **The constant form's terms as `add_scaled`'s `other`** at label 740, `self` the owner's `Form` `k`: the
    constant form a `self` value over `[NEXT Ms, NEXT)` (`Nc = NEXT Ms`), the owner's `Form` and its buffer below
    `Nc`. -/
theorem oth740 {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt lo : Word} {ts : List (List Nat × E)}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j lo.toNat M) (hSV : SelfV env lo (CC top) M ts)
    (hI : ∀ t ∈ ts, ∀ i ∈ t.1, i < 2 ^ 64) :
    OthV env lo (env.next M) (FS top M (OWm top k M1 j m).toNat k) (vecPtr M (CC top)) M ts := by
  obtain ⟨ho, hkl⟩ := own_k hlim hM
  obtain ⟨-, g2, g3⟩ := fs_at hM.1 ho hkl
  obtain ⟨q, cap, hv, -⟩ := hSV.1
  have ep : vecPtr M (CC top) = q := hv.ptr_eq
  rw [ep]
  refine ⟨hv.elems, Nat.le_refl _, hI, .inr g2, ?_⟩
  rcases g3 with h | ⟨h, -⟩
  · exact .inl h
  · exact .inr (.inr h)

set_option rv_sym.heap true in
/-- **`add_scaled` into the owner's `Form` `k` with values** (labels 727 to 741). -/
theorem b1_4g (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS : Nat} (hnS : 1152 + nS ≤ need)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (haddF : Layout.AddScaledF.SpecF env p L.addScaled.idx nS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (a : Arg) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (Ms : MachineState) (b : BusBlock) (ws : List E) (beta w : E) (x : Fix) (fs : List (List Form))
    (y19 y18 : Word) (M : MachineState) (hb : Spec.Bus.BusBlockAt env m (BB top k M1 j) b)
    (hI : ∀ f ∈ b.coordinates, MonoOk f) (hSB : SB env a top k M1 t1 t2 x)
    (hnext : ∀ R X, BGInvG env a ret top regs m k M1 t1 t2 t3 cnt j x
        (fs.modify b.owner fun row => row.modify k fun f => Model.addScaledRust f (Model.blockFormRust b ws beta) w)
        (env.next Ms) (Model.blockFormRust b ws beta) R X → KO env top M X → R .x19 = y19 → R .x18 = y18 →
      R .x27 = (Model.limbs w).1 → R .x25 = (Model.limbs w).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1482, ret, top⟩ :: rest, R, X⟩) :
    ∀ R, BFInvG env ret top regs m k M1 t1 t2 t3 cnt j Ms b ws beta R M → VB env a top k M1 t1 t2 x fs M →
      R .x19 = y19 → R .x18 = y18 → R .x27 = (Model.limbs w).1 → R .x25 = (Model.limbs w).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩ := by
  intro R ⟨⟨h2, h8, hk3, h24, h9, h20, _⟩, hM, _, hSV⟩ hV h19 h18 h27 h25
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨ho, hkl⟩ := own_k hlim hM
  have eow := owm_eq hb
  obtain ⟨efl, efi⟩ := forms_len hV.2.2.2.2.2.2.1
  rw [efl, eow] at ho
  have hs : k < fs[b.owner].length := by rw [eow, efi _ ho] at hkl; exact hkl
  have hSF := selfV_forms hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2 ho hs
  have hO := oth740 hlim hM hSV (blockForm_monoOk b ws beta hI)
  have hlen := (Layout.AddScaledVals.selfV_parts hSV).1
  have hadd' := addG hadd haddF fs[b.owner][k] (Model.blockFormRust b ws beta).terms w 0#64 (env.next Ms)
    (env.next M)
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧ R .x19 = y19 ∧ R .x18 = y18 ∧
      R .x27 = (Model.limbs w).1 ∧ R .x25 = (Model.limbs w).2 := ⟨h2, h8, h24, h9, h20, h19, h18, h27, h25⟩
  have eS := self740 hlim hM hk3
  have hX := PLift.up (And.intro hM (And.intro hV (And.intro hSV (And.intro hSF (And.intro hO hlen)))))
  clear hB h2 h8 h24 h9 h20 hM hV hSV hSF hO hlen h19 h18 h27 h25
  generalize hBd : BB top k M1 j = B at hR
  rv_introT hR
  rv_symT hp stop [1482] with [hL, hlim, hnS] using [hadd']
  all_goals subst hBd
  · unfold AS7G
    refine pre740 hlim hX.down.1 ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
    · exact eS
    · rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  · refine hide_iff.2 ⟨?_, by simp, ?_, ?_, ?_, ?_⟩ <;>
      simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
    · rw [eS, eow]; exact hX.down.2.2.2.1
    · have e11 : vecPtr M (CC top) = M.getMem (top + 18446744073709551448#64) := by
        rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
      rw [eS, ← e11]; exact hX.down.2.2.2.2.1
    · have e12 : vecLen M (CC top) = M.getMem (top + 18446744073709551456#64) := by
        rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
      rw [← e12]; exact hX.down.2.2.2.2.2
  · obtain ⟨hG, ep, el⟩ := gmem_740 hC hW hlim hX.down.1 hret1_14 hret1_26 hret1_15 (fun a h => by
        have h' := h
        simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h'
        rw [eS] at h'
        exact h') keep1_1
      (by rw [eS] at hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22
          exact ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩)
      (by rw [eS] at hret1_23; exact hret1_23) (by rw [eS] at hret1_24; exact hret1_24)
    have hM := hX.down.1
    obtain ⟨ho', hkl'⟩ := own_k hlim hM
    obtain ⟨-, g2, g3⟩ := fs_at hM.1 ho' hkl'
    have hlay := env.layout
    have hNc := hM.2.2.2.2.2.2.1
    rw [eow] at g2 g3
    have hin : ∀ c, InRange (FS top M b.owner k) 24 c ∨
        InRange (vecPtr M (FS top M b.owner k)) (40 * (vecCap M (FS top M b.owner k)).toNat) c →
        c.toNat < (env.next Ms).toNat := fun c hc => by
      unfold InRange at hc
      rcases g3 with h0 | ⟨h1, -⟩ <;> rcases hc with hc | hc
      · omega
      · rw [h0] at hc; omega
      · omega
      · omega
    have hSV2 := hide_iff.1 hret1_25
    rw [eS, eow] at hSV2
    rw [eS, eow] at hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24
    obtain ⟨hVB, -, kk, hKO⟩ := vb_740 hC hlim (cmem_bmem hM).1 hX.down.2.1 ho hs hret1_14 hret1_26 hret1_15
      (fun a h => by
        have h' := h
        simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h'
        rw [eS, eow] at h'
        exact h') keep1_1
      ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩ hret1_23 hret1_24 hSV2 hSB
    have hnM' := hX.down.1.1.1.1.2.1
    have hNc2 := hM.2.2.2.2.2.2.2.1
    have hSVc := selfV_foot hX.down.2.2.1 (fun jj hj => kk _ (.inr (by tn)) fun h => by
        have h' := h
        simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h'
        rw [eS, eow] at h'
        have := hin _ h'
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega)
      (fun c hc => by
        have hfi := foot_in hX.down.2.2.1.1 hc
        exact kk c (.inl hfi.2) fun h => by
          have h' := h
          simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h'
          rw [eS, eow] at h'
          have := hin _ h'
          omega) hret1_14.1
    refine hnext _ _ ⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, rfl, ?_, ?_, hG⟩, ?_, hSVc⟩ hKO rfl rfl rfl rfl
    · simp only [Tactic.rf_get_x22]; rw [ep, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · simp only [Tactic.rf_get_x21]; rw [el, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    · rw [modify_set ho, modify_set hs]; exact hVB

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.b1_4g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.b1_4g
