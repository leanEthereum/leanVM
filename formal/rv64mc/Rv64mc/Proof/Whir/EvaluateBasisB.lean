/-
  Rv64mc.Proof.Whir.EvaluateBasisB

  `verify_stacked_opening`'s closure `evaluate_basis(point)` never aborts (`specB`) where every claim's weight fits
  the point (`StackClaimsOkB.StackClaimsOk (point.len)`) and the heap at entry holds `ebBudget`: the weights' block
  (`16 n + 7`), `reserve(n)` at its stated budget (`48 n + 135`, the room is there) and `n` weights' evaluations at
  `wBudget (point.len)` each. `EvaluateBasisT`'s proof with no stopping set: `alloc` under `Fits` never returns null
  (so `handle_error` is not reached), `StackWeight::evaluate` through `StackWeightEvaluateB` (`CallPreB`, the claim's
  `WeightOk` kept by the frame, `weightOk_keep`), `dot` through `DotB`'s no-abort contract on slices of one length.
  The loop's invariant carries the heap the claims left need (`LInvB`).

  ## Main definitions

  * `ebBudget`, `PreB`, `specB`, `EvW`, `CallPreB`, `LInvB`

  ## Main results

  * `weightOk_keep`, `callPreB_of`, `callSafeB`, `finB`, `loopB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.EvaluateBasisT
import Rv64mc.Proof.Whir.StackWeightEvaluateB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Whir.EvaluateBasisB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Whir.StackClaimsOkB (WeightOk wBudget StackClaimsOk)
open Rv64mc.Proof.Whir.EvaluateBasisT
open Rv64mc.Gen.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

/-- `evaluate_basis`' heap, from the claims' count `n` (the captures' word at `8`) and the point's length (`a2`):
    the weights' block, `reserve(n)`'s stated budget, `n` weights' evaluations. -/
def ebBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  64 * (m.getMem (regs .x10 + 8#64)).toNat + 142 + (m.getMem (regs .x10 + 8#64)).toNat * wBudget (regs .x12).toNat

/-- The precondition with no abort: `PreT`, every claim's weight fits the point, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧
    StackClaimsOk (regs .x12).toNat (m.getMem (regs .x10)) (m.getMem (regs .x10 + 8#64)).toNat m ∧
    Fits env ebBudget regs m

/-- **`evaluate_basis` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True)

/-- `StackWeight::evaluate` with no abort and its heap use (`BoolB2a2.stackWeightEvaluateW`). -/
def EvW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (StackWeightEvaluateB.PreB env)
    (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + wBudget (regs .x12).toNat)

/-- `StackWeight::evaluate`'s precondition with no abort, sealed. -/
@[irreducible] def CallPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StackWeightEvaluateB.PreB env regs m

/-- **A weight's fit kept** across a frame: its words are a caller's. -/
theorem weightOk_keep {env : Env} {m M : MachineState} {top w : Word} {n : Nat} (h : WeightOk n w m)
    (ho : env.Owned m top w 64) (hF : env.Frame top Tactic.F m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) : WeightOk n w M := by
  have hl := ho.2
  have kp : ∀ c : Nat, c ≤ 56 → M.getMem (w + BitVec.ofNat 64 c) = m.getMem (w + BitVec.ofNat 64 c) :=
    fun c hc => Runtime.ReserveT.getMem_owned hF ho hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩ id
  have hz : w + BitVec.ofNat 64 0 = w := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have k0 : M.getMem w = m.getMem w := by rw [← hz]; exact kp 0 (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  have k16 := kp 16 (by omega)
  have k24 := kp 24 (by omega)
  have k48 := kp 48 (by omega)
  refine ⟨fun e => ?_, fun e => ?_, fun e1 e2 => ?_⟩
  · rw [k0] at e; rw [k24]; exact h1 e
  · rw [k0] at e; rw [k24]; exact h2 e
  · rw [k0] at e1 e2; rw [k16, k48]; exact h3 e1 e2

theorem callPreB_of {env : Env} {regs : Reg → Word} {m : MachineState} (h : WeightT env m (regs .x2) (regs .x10))
    (ho : OwnSlice env m (regs .x2) (regs .x11) (regs .x12).toNat) (hok : WeightOk (regs .x12).toNat (regs .x10) m)
    (hf : (env.next m).toNat + wBudget (regs .x12).toNat ≤ env.heapEnd.toNat) : CallPreB env regs m := by
  unfold CallPreB
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨h1, h2, h3, ho, h4, h5, h6⟩, hok, hf⟩

theorem callSafeB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : EvW env p i need) :
    HoldsT env p i need (CallPreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + wBudget (regs .x12).toNat) := by
  unfold CallPreB; exact h

-- Raised: starting the executor at instruction 66, in the template's second chunk, costs most of the budget.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **From the call of `dot`** (instruction 66): `EvaluateBasisT.fin`, `dot` with no abort. -/
theorem finB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : needD ≤ need)
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h96 : 96 ≤ need) (hre : regs .x2 = top)
    (hpre : PreT env regs m) {c0 q : Word} :
    ∀ R M, FInv env m top ret regs c0 q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hew, hea, heo, hpt, -, hsw, hsa, hso, hsl, hss⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, hK, hF, hS, hcode, hq⟩ := id hI
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hKeep := Runtime.SpecExtendT.keep_of_frame hF hlim
  rw [hre] at heo hso hss
  have hel := heo.2
  have k16 : M.getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) := hKeep _ (by
    rw [toNat_add_ofNat (by omega)]; rcases heo.1 with h | h <;> omega)
  have hsl' := hso.2
  have ks8 : M.getMem (m.getMem (regs .x10 + 16#64) + 8#64) = m.getMem (m.getMem (regs .x10 + 16#64) + 8#64) :=
    hKeep _ (by rw [toNat_add_ofNat (by omega)]; rcases hso.1 with h | h <;> omega)
  have ks16 : M.getMem (m.getMem (regs .x10 + 16#64) + 16#64) =
      m.getMem (m.getMem (regs .x10 + 16#64) + 16#64) :=
    hKeep _ (by rw [toNat_add_ofNat (by omega)]; rcases hso.1 with h | h <;> omega)
  have hss' := hss.frame hF (Nat.le_refl _)
  simp only [Runtime.FromIterET.hdr, Runtime.FromIterET.saved] at hK
  rv_introT hI
  clear hI_9 hI_13 hKeep
  rv_symT hp with [hL, k16, ks8, ks16] using [hdot]
  all_goals rw [k16, ks16]
  · exact hsl.symm
  all_goals rw [hsl]
  all_goals first | (rw [ks8]; exact hss') | exact hq

/-- The loop's invariant with the heap the `k + 1` claims left need. -/
def LInvB (env : Env) (m M0 : MachineState) (top ret : Word) (regs : Reg → Word) (q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env m M0 top ret regs q k R M ∧ (env.next M).toNat + (k + 1) * wBudget (regs .x12).toNat ≤ env.heapEnd.toNat

-- Raised: one executor run through `StackWeight::evaluate`'s call and the two stores into the block.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The loop with no abort**: `EvaluateBasisT.loop`, each claim's evaluation under what `LInvB` leaves. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needD : Nat} (hnE : 96 + needE ≤ need) (hnD : needD ≤ need)
    (hev : HoldsT env p L.evaluate.idx needE (CallPreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + wBudget (regs .x12).toNat))
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m M0 : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h96 : 96 ≤ need) (hre : regs .x2 = top)
    (hpre : PreT env regs m)
    (hok : StackClaimsOk (regs .x12).toNat (m.getMem (regs .x10)) (m.getMem (regs .x10 + 8#64)).toNat m) {q : Word}
    (hfr : env.Fresh m M0 q ((m.getMem (regs .x10 + 8#64)).toNat * 16)) (hq8 : q.toNat % 8 = 0) :
    ∀ k R M, LInvB env m M0 top ret regs q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env m M0 top ret regs q) fun k R M hIx ih => ?_
  obtain ⟨hI, hx⟩ := hIx
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  have hge := hW.next_ge
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h19, hkn, h20, hK, hF, hS, hcode, hnM⟩ := id hI
  have hpre' := hpre
  obtain ⟨-, -, -, hpt, hcl, -⟩ := hpre'
  rw [hre] at hpt hcl
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hnmM := hF.1
  have hMh := hF.2.1
  have hxx := PLift.up hx
  clear hx
  simp only [Runtime.FromIterET.hdr, Runtime.FromIterET.saved] at hK
  rv_introT hI
  clear hI_16 hI_12
  rv_symT hp stop [112, 132] with [hL] using [hev]
  all_goals
    have hsp : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have hlim96 : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  · have hw := hcl _ (show (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) < _ by omega)
    have hko := hok _ (show (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) < _ by omega)
    simp only [Layouts.StackClaim.byteSize] at hko
    refine callPreB_of ?_ ?_ ?_ ?_ <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · exact weight_keep hw hF hnx hlim (by rw [hsp]; omega)
    · exact hpt.frame hF (by rw [hsp]; omega)
    · exact weightOk_keep hko hw.2.2.1 hF hnx hlim
    · have := hxx.down
      have : (k + 1) * wBudget (regs .x12).toNat = k * wBudget (regs .x12).toNat + wBudget (regs .x12).toNat :=
        Nat.succ_mul _ _
      omega
  · obtain ⟨hK2, hF2, hS2, hc2, hn2⟩ := step_mem (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hI_15 hF hret1_14
      keep1_1 hret1_15 (hret1_17.trans hcode) hlim96 (by omega) (by omega)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hc
      rw [step80, end80, show (m.getMem (regs .x10 + 8#64)).toNat - (0 + 1) + 1 =
        (m.getMem (regs .x10 + 8#64)).toNat by omega]
    clear hc
    have hx := hxx.down
    have e1 : (k + 1) * wBudget (regs .x12).toNat = k * wBudget (regs .x12).toNat + wBudget (regs .x12).toNat :=
      Nat.succ_mul _ _
    have e2 : (k - 1 + 1) = k := by omega
    refine ih (k - 1) _ _ (by omega)
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hK2, hF2, hS2, hc2, ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [step80, show (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) + 1 =
        (m.getMem (regs .x10 + 8#64)).toNat - (k - 1 + 1) by omega]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hn2]; have := hret1_14.1; omega
    · rw [hn2, e2]; omega
  · obtain ⟨hK2, hF2, hS2, hc2, hn2⟩ := step_mem (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hI_15 hF hret1_14
      keep1_1 hret1_15 (hret1_17.trans hcode) hlim96 (by omega) (by omega)
    clear hc
    refine finB env p i L hp hL hnD hdot hk hstk h16 hW hnx h96 hre hpre _ _
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK2, hF2, hS2, hc2, ?_⟩
    all_goals try simp only [Tactic.rf]
    have := hret1_14.1
    have := hret1_14.2.1
    refine .inr ⟨⟨.inl (by rw [hn2]; omega), by omega⟩, .inl ⟨by omega, by omega⟩, hq8⟩

/-- A bound rewritten by an equation on its budget. -/
theorem bud_le {a b c d : Nat} (h : a ≤ b + c) (e : c = d) : a ≤ b + d := e ▸ h

/-- `reserve(c)`'s stated budget on the header `(c, q, 0)` just stored at `top - 96`: the room is there. -/
theorem rb_hdr {N : MachineState} {top c q : Word} {R : Reg → Word} (h10 : R .x10 = top + 18446744073709551520#64) :
    reserveBudget 16 R (((N.setMem (top + 18446744073709551520#64) c).setMem (top + 18446744073709551528#64) q).setMem
      (top + 18446744073709551536#64) 0#64) = (2 * c.toNat + (R .x11).toNat + 8) * 16 + 7 := by
  have hr := Runtime.FromIterET.hdr_reads N top c q
  simp only [Runtime.FromIterET.hdr] at hr
  unfold reserveBudget
  simp only [vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_zero, h10, Runtime.FromIterET.at16]
  rw [hr.1, hr.2.2]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]

-- Raised: one executor run through `alloc`, `handle_error` and `reserve` on both of the block's paths.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **`verify_stacked_opening`'s `evaluate_basis` never aborts from `PreB`**: `EvaluateBasisT.total`, `alloc` and
    `reserve` under `Fits`, then `loopB` or `finB`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH needE needD : Nat} (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need)
    (hnH : 96 + needH ≤ need) (hnE : 96 + needE ≤ need) (hnD : needD ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (hev : EvW env p L.evaluate.idx needE)
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True)) :
    specB env p i need := by
  have hev' := callSafeB hev
  rv_autoT hp stop [112, 132] with [hL] using [hal, hres, hhe]
  all_goals
    have hn59 : (m.getMem (regs .x10 + 8#64)).toNat < 2 ^ 59 := by
      have h := hpre_19
      unfold ebBudget at h
      generalize (m.getMem (regs .x10 + 8#64)).toNat * wBudget (regs .x12).toNat = t at h
      have := env.heapEnd.isLt
      omega
  all_goals try exact hc (Multilinear.SelectorPointB.no_ovf hn59)
  all_goals have hov := Multilinear.SelectorPoint.ovf hc_1
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
      Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    rv_closeT
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    first
      | (refine Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq (rb_hdr ?_)) _) ?_
         · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
         simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod]
         have hz := hov.1
         try (rw [hc] at hz; simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hz)
         have h := hpre_19
         unfold ebBudget at h
         generalize (m.getMem (regs .x10 + 8#64)).toNat * wBudget (regs .x12).toNat = t at h
         first
           | omega
           | (have h19 := hret2_19
              unfold allocBudget at h19
              simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1] at h19
              omega))
      | (unfold allocBudget
         simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1]
         have h := hpre_19
         unfold ebBudget at h
         generalize (m.getMem (regs .x10 + 8#64)).toNat * wBudget (regs .x12).toNat = t at h
         omega)
  all_goals
    have hP : PreT env regs m := ⟨hpre_6, hpre_7, ⟨hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
      ⟨hpre_14, hpre_15⟩, hpre_16, hpre_17⟩
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (Runtime.FromIterET.saved m top ret regs) :=
      Runtime.FromIterET.saved_frame hlim hpre_5
    have s96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
  -- no claims: the dangling pointer, straight to `dot`
  · have hn0 : (m.getMem (regs .x10 + 8#64)).toNat = 0 := by rw [hc]; rfl
    have hK := Runtime.FromIterET.hdr_kept rfl (fun _ _ => rfl) keep1_1
      (hret1_17 (Runtime.FromIterET.hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).1
      (hret1_17 (Runtime.FromIterET.hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).2
    have r88 : m1.getMem (top + 18446744073709551528#64) = 8#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.1
    have r80 : m1.getMem (top + 18446744073709551536#64) = 0#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.2
    refine finB env p i L hp hL hnD hdot hk hpre_3 hpre_20 hpre_21 hpre_5 (by omega) hpre_2 hP _ _
      ⟨?_, ?_, r88, ?_, ?_, ?_, ?_, ?_, hK, ?_, hret1_15, hret1_27, .inl hn0⟩
    all_goals try simp only [Tactic.rf]
    · rw [hc]; exact r80
    exact Multilinear.frame_call_own (Runtime.FromIterET.hdr_frame hlim hF0) hret1_14 (by omega)
      fun b hb => Runtime.FromIterET.grow_stack hlim rfl hb
  · exfalso
    apply hc
    apply BitVec.eq_of_toNat_eq
    have := hov.1
    rw [hc_2] at this
    simp only [BitVec.toNat_ofNat] at this ⊢
    omega
  · exfalso
    apply hc_2
    rw [hc]
    rfl
  -- a block from `alloc`: into the loop
  · have hn0 : (m.getMem (regs .x10 + 8#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hK := Runtime.FromIterET.hdr_kept rfl keep2_1 keep3_1
      (hret3_17 (Runtime.FromIterET.hdr_spare _ _ _ _ le_rfl)).1
      (hret3_17 (Runtime.FromIterET.hdr_spare _ _ _ _ le_rfl)).2
    have r88 : m3.getMem (top + 18446744073709551528#64) = r2 .x10 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.1
    have r80 : m3.getMem (top + 18446744073709551536#64) = 0#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.2
    have hq1 := hov.1
    have hn3 := hret3_14.1
    have hm2 := hret2_14.2.1
    have h19 := hret2_19
    unfold allocBudget at h19
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1] at h19
    have h26 := bud_le hret3_26 (rb_hdr (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]))
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h26
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    have hF := hpre_19
    unfold ebBudget at hF
    have e1 : (m.getMem (regs .x10 + 8#64)).toNat - 1 + 1 = (m.getMem (regs .x10 + 8#64)).toNat := by omega
    refine loopB env p i L hp hL hnE hnD hev' hdot hk hpre_3 hpre_20 hpre_21 hpre_5 (by omega) hpre_2 hP hpre_18
      (M0 := m2) ⟨hret2_16, by omega⟩ hret2_17 ((m.getMem (regs .x10 + 8#64)).toNat - 1) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, r88, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hK, ?_, hret3_15,
        hret3_27.trans hret2_20, hn3⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [r80, BitVec.add_zero]
    · rw [show (m.getMem (regs .x10 + 8#64)).toNat - ((m.getMem (regs .x10 + 8#64)).toNat - 1 + 1) = 0 by omega]
      rw [show BitVec.ofNat 64 (80 * 0) = 0#64 from rfl, BitVec.add_zero]
    · rw [r80, r88, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]
      omega
    · exact Multilinear.frame_call_own (Runtime.FromIterET.hdr_frame hlim (Tactic.frame_call hF0 hret2_14
        (by omega))) hret3_14 (by omega) fun b hb => Runtime.FromIterET.grow_stack hlim rfl hb
    · rw [e1]
      omega

variable {env : Env}

/-- A claim's weight `WeightT` at a heap end no lower than `NEXT`: it is owned, so `Placed`. -/
theorem weightT_lower {m : MachineState} {top w hE : Word} (h : WeightT env m top w)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hge : (env.next m).toNat ≤ hE.toNat) : WeightT (env.lowerHeap hE) m top w := by
  obtain ⟨hw, ha, ho, he, hr, hpl⟩ := h
  have hpw : Placed env m w 64 := Multilinear.OwnSliceB.placed_of_owned ho hlim
  have hlt := hw.lt
  have pv : ∀ c : Nat, c ≤ 40 → VecT env m (w + BitVec.ofNat 64 c) 16 →
      VecT (env.lowerHeap hE) m (w + BitVec.ofNat 64 c) 16 := fun c hc hv =>
    Runtime.WinB.VecT.lower hv (by
      unfold Placed at hpw ⊢; simp only [Layouts.Vec.byteSize]; rw [toNat_add_ofNat (by omega)]; omega) hn hge
  have hz : w + BitVec.ofNat 64 0 = w := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨Runtime.WinB.InWin.lower hw hpw hn hge, ha, ho, fun h => Multilinear.OwnSliceB.lower (he h) hlim hn hge,
    fun h => ⟨pv 8 (by omega) (hr h).1, pv 32 (by omega) (hr h).2⟩, fun h1 h2 => ⟨?_, pv 24 (by omega) (hpl h1 h2).2⟩⟩
  rw [← hz]; exact pv 0 (by omega) (by rw [hz]; exact (hpl h1 h2).1)

/-- `PreB` at the heap end `hE = NEXT + ebBudget`: the captures, the claims' weights and the scales owned. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + ebBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hew, hea, heo, hpt, hcl, hsw, hsa, hso, hsl, hss⟩, hok, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨Runtime.WinB.InWin.lower hew (Multilinear.OwnSliceB.placed_of_owned heo hlim) hn hge, hea, heo,
    Multilinear.OwnSliceB.lower hpt hlim hn hge, fun j hj => weightT_lower (hcl j hj) hlim hn hge,
    Runtime.WinB.InWin.lower hsw (Multilinear.OwnSliceB.placed_of_owned hso hlim) hn hge, hsa, hso, hsl,
    Multilinear.OwnSliceB.lower hss hlim hn hge⟩, hok, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`evaluate_basis`' heap use**: `NEXT` at most `ebBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + ebBudget regs m) :=
  HoldsT.within (Pre := PreB) (B := ebBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.EvaluateBasisB

/-- info: 'Rv64mc.Proof.Whir.EvaluateBasisB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.EvaluateBasisB.total
