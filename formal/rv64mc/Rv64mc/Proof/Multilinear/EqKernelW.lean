/-
  Rv64mc.Proof.Multilinear.EqKernelW

  `verifier::multilinear::eq_kernel(point) -> Vec<E>` computes `Model.eqKernelRust point`: a functional total contract
  (`FnT`: precondition `EqKernelT.PreT` and `EqKernel.PreR`, the slot in the caller's frame; postcondition
  `EqKernelT.PostT` and `EqKernel.Post`, the result `FreshVecE` of `eqKernelRust point`; or the run ends with
  `a0 = 2`), and from it the windowed partial contract (`specW`, by `HoldsT.holds_abort_code`).

  The proof re-runs `EqKernelT.total` with values. `from_elem` is stepped with its total contract and its first
  contract (`FromElemESpec`, `vec![ZERO; n]`) combined (`FromElemFn`, by `HoldsT.of_holds_out`); the store of `ONE`
  gives `init` (`init_ok`); the loops are `EqKernelW/Loops.lean`'s; at the exit the header and the buffer give
  `FreshVecE` (`post_ok`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `FromElemFn`

  ## Main results

  * `ofT`, `fromElemFn`, `post_ok`, `init_ok`, `finW`, `total`
-/

import Rv64mc.Proof.Multilinear.EqKernelW.Loops
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Multilinear.EqKernelW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.FromElemT (FromElemPreT FromElemSpecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Multilinear.EqKernelT
open Rv64mc.Spec.Multilinear.EqKernel (PreR Post)
open Rv64mc.Gen.Verifier.Multilinear.EqKernel (Link tmpl)

/-- The functional precondition: the safety one and the corrected first contract's (`PreR`). -/
def PreF (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ PreR env pt regs m

/-- The functional postcondition: the safety one and the first contract's. -/
def PostF (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PostT env regs m r' m' ∧ Post env pt regs m r' m'

/-- **The functional total contract of `eq_kernel`**, for every point. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, HoldsT env p i need (PreF env pt) (PostF env pt) (Spec.Whir.SretOut Layouts.Vec.byteSize) AbortStop

/-- **The windowed partial contract**: the first contract's postcondition, under the functional precondition. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, HoldsW env p i need (PreF env pt) (Post env pt) (Spec.Whir.SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun pt => ((h pt).holds_abort_code).mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h)

/-- `from_elem::<E>`'s total contract with its first contract's postcondition. -/
def FromElemFn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FromElemPreT env)
    (fun regs m r' m' => ClonePostT env 16 regs m r' m' ∧
      NewVecE env m m' (regs .x10) (List.replicate (regs .x12).toNat (regs .x11, 0#64))) SretVecOut AbortStop

/-- **`from_elem`'s total and first contracts combined.** -/
theorem fromElemFn {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : FromElemSpecT env p i need)
    (hp : FromElemESpec env p i need) : FromElemFn env p i need :=
  (ht.of_holds_out hp).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, hP.1⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- **The result at the exit**: the header (`Frm`) and the buffer `q` holding `xs`, `N` elements, give a fresh vector
    of `xs`. -/
theorem post_ok {ret top : Word} {regs : Reg → Word} {m M : MachineState} {N q : Word} {xs : List E}
    (hF : Frm env ret top regs m N q M) (hB : EListAt M q (xs.map Model.limbs)) (hxl : xs.length = N.toNat) :
    Spec.Multilinear.FreshVecE env m M (regs .x10) xs := by
  obtain ⟨-, hV, hl, hq, -, -, -, -, -, hq4⟩ := hF
  obtain ⟨-, ⟨-, -, hb, hc⟩, hlc⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq, hq] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
  rw [hl] at hlc
  refine ⟨q, (vecCap M (regs .x10)).toNat, ⟨hq, by simp, ?_, by simp only [List.length_map]; omega, by omega,
    hB⟩, ?_⟩
  · rw [hl, List.length_map, hxl]; simp
  · rcases hb with h0 | ⟨-, hlv, -⟩
    · exact .inl h0
    · refine .inr ⟨hq4, ?_⟩
      unfold Env.Live at hlv
      simp only [Layouts.E.byteSize]
      omega

/-- `init` as limbs: `ZERO`s with `ONE` at the head. -/
theorem init_map (pt : List E) :
    (init pt).map Model.limbs = (List.replicate (2 ^ (pt.length % 64)) (0#64, 0#64)).set 0 (1#64, 0#64) := by
  simp only [init, List.map_set, List.map_replicate, Model.limbs_zero, Model.limbs_one, Model.eZero, Model.eOne]

set_option rv_sym.heap true in
/-- **The exit with values**: `fin_ok`'s epilogue, the result `FreshVecE` of `eqKernelRust pt` (`post_ok`). -/
theorem finW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 128 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {pt : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF env pt) (Spec.Whir.SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {N q : Word} (hN : N = 1#64 <<< (regs .x12 &&& 63#64).toNat) (hNl : N.toNat = 2 ^ (pt.length % 64)) :
    ∀ R M, FInvW env pt ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hB⟩
  have hfr := post_ok hinv.2 hB (by rw [← outAt_length, length_outAt, hNl])
  clear hB
  obtain ⟨-, ⟨hF, hcd, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩, hV, hl, hq, -, -, -, -, -,
    hq4⟩ := id hinv
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  exact ⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hF, hst, ⟨hV, by rw [hl, hN],
    by rw [hq]; exact hq4⟩, hfr⟩

set_option rv_sym.heap true in
/-- **`eq_kernel` computes `Model.eqKernelRust`**: `from_elem` into `sret`, `ONE` stored at its first element, then
    the outer loop (`outerW`) or, for an empty point, the exit (`finW`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF needN needM needS needP needB : Nat} (hnF : 128 + needF ≤ need) (hnN : 128 + needN ≤ need)
    (hnM : 128 + needM ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need) (hnB : 128 + needB ≤ need)
    (hfe : FromElemFn env p L.fromElemGlobal.idx needF)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needS) (hpf : Aborts env p L.panicFmt.idx needP)
    (hpbc : Aborts env p L.panicBoundsCheck.idx needB) :
    FnT env p i need := by
  intro pt
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  have hpb : (regs .x11).toNat + 16 * pt.length < 2 ^ 64 := by
    have := hpre_14.1; simpa only [List.length_map, Layouts.E.byteSize] using this
  have hlen : (regs .x12).toNat = pt.length := by
    rw [hpre_13, List.length_map, BitVec.toNat_ofNat]; omega
  have hin : Spec.Transcript.InFrame top (regs .x10) Layouts.Vec.byteSize := ⟨hpre_2 ▸ hpre_16, hpre_17⟩
  have hPt : True → EListAt m (regs .x11) (pt.map Model.limbs) ∧ env.Live m (regs .x11) (16 * pt.length) :=
    fun _ => ⟨hpre_14, hpre_15⟩
  have hx12 : True → regs .x12 = BitVec.ofNat 64 (List.map Model.limbs pt).length := fun _ => hpre_13
  clear hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_8
  have hNl : (1#64 <<< (BitVec.ofNat 64 (List.map Model.limbs pt).length &&& 63#64).toNat).toNat =
      2 ^ (pt.length % 64) := by
    have hm : (BitVec.ofNat 64 (List.map Model.limbs pt).length &&& 63#64).toNat = pt.length % 64 := by
      rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_ofNat, List.length_map]
      omega
    have : 2 ^ (pt.length % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
    rw [hm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, one_mul,
      Nat.mod_eq_of_lt this]
  have hfin := fun N q (hN : N = 1#64 <<< (BitVec.ofNat 64 (List.map Model.limbs pt).length &&& 63#64).toNat) =>
    finW p i L hp (by omega : 128 ≤ need) hk hpre_3 hpre_18 hpre_19 (N := N) (q := q) (by rw [hx12 trivial, hN])
      (by rw [hN, hNl])
  rv_symT hp stop [80, 154] with [hL, hlim] using [hfe, hpbc]
  all_goals
    have hlay := env.layout
    have hhe := hpre_19.heapEnd_le
    have hn1 := hret1_14.2.1
    obtain ⟨b1, b2, b3, b4, b5⟩ := buf_of hret1_19 hret1_20 hret1_21 (by assumption)
    rw [Runtime.VecHdrT.vecPtr_eq] at b3 b4 b5
  · rw [inWindow_iff]; omega
  · exact b4
  · rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  all_goals
    obtain ⟨hM1, hn0⟩ := mem_call (m := m) (regs := regs) (ret := ret) hlim ho
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      hret1_14 (fun a ha => by
        simpa only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep1_1 hret1_25 hret1_15
    obtain ⟨hf1, -⟩ := hret1_23.resolve_left (by rw [← hret1_22]; omega)
    rw [Runtime.VecHdrT.vecPtr_eq] at hf1
    have hF1 : Frm env ret top regs m (vecLen m1 (regs .x10)) (m1.getMem (regs .x10 + 8#64)) m1 :=
      ⟨hM1, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, rfl, rfl, b1, b2, b3, b4, b5,
        by omega⟩
    obtain ⟨hF2, -⟩ := Frm.store hlim ho hF1 (a := m1.getMem (regs .x10 + 8#64)) (by omega) (by omega) 1#64
    obtain ⟨hF3, -⟩ := Frm.store hlim ho hF2 (a := m1.getMem (regs .x10 + 8#64) + 8#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega) 0#64
    have hB0 : EListAt ((m1.setMem (m1.getMem (regs .x10 + 8#64)) 1#64).setMem
        (m1.getMem (regs .x10 + 8#64) + 8#64) 0#64) (m1.getMem (regs .x10 + 8#64)) ((outAt pt 0).map Model.limbs) := by
      obtain ⟨q', hv, -⟩ := hret1_24
      have hq' : q' = m1.getMem (regs .x10 + 8#64) := hv.ptr_eq.symm
      subst hq'
      have h0 := elist_set hv.elems (t := 0) (by rw [List.length_replicate, hNl]; exact Nat.one_le_two_pow)
        (a := m1.getMem (regs .x10 + 8#64))
        (a' := m1.getMem (regs .x10 + 8#64) + 8#64) (by omega) (toNat_add_ofNat (by omega)) 1#64 0#64
      rwa [outAt_zero, init_map, ← hNl]
  -- no coordinate: the exit
  · have hp0 : pt.length = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, List.length_map] at this; simp at this; omega
    refine hfin _ _ hret1_22 _ _ ⟨⟨rfl, hF3⟩, ?_⟩
    rwa [← outAt_length, hp0]
  -- the outer loop
  · have hl0 : pt.length ≠ 0 := fun h => hc (by simp [h])
    obtain ⟨hptv, hlv⟩ := hPt trivial
    refine outerW p i L hp hL hnN hnM hnS hnP hnew hmul hsif hpf hpre_3 hpre_18 hpre_19 ho
      (hpre_10.resolve_left (by omega)) (by rw [← hNl, ← hret1_22]) hlen hin hptv hlv hstop
      (hfin _ _ hret1_22) (regs .x12).toNat _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, hF3⟩,
        ?_⟩
    rotate_right
    · simpa only [Tactic.rf, BitVec.toNat_ofNat] using hB0
    all_goals simp only [Tactic.rf]
    all_goals simp
    rw [Nat.shiftLeft_eq]
    omega

end Rv64mc.Proof.Multilinear.EqKernelW

/-- info: 'Rv64mc.Proof.Multilinear.EqKernelW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqKernelW.total
