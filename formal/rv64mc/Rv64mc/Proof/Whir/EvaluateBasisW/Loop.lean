/-
  Rv64mc.Proof.Whir.EvaluateBasisW.Loop

  `EvaluateBasisT.fin` and `EvaluateBasisT.loop` with values. Each pass calls `StackWeight::evaluate` through its
  functional total contract (`StackWeightEvaluateW.FnT`, sealed as `CallW`, `EvPost`), its precondition from the
  claims and the point at the entry, kept by the frame (`sw_keep`), and stores the value into the block (`buf_step`);
  `finW` tail-calls `dot` through its functional total contract (`DotOwnT.specT`, sealed as `DotS`, `DotQ`) over the
  scales and the block's elements (`DotSafeT.elemsAt`), which are the weights where every claim's weight evaluates
  (`elemsAt_eq`).

  ## Main definitions

  * `CallW`, `EvPost`, `LInvW`, `FInvW`, `DotS`, `DotQ`

  ## Main results

  * `callW`, `callW_of`, `evPost`, `dotW`, `finW`, `loopW`
-/

import Rv64mc.Proof.Whir.EvaluateBasisW.Buf

namespace Rv64mc.Proof.Whir.EvaluateBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.RingWeight (ESlice)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Spec.Transcript (HeapKept)
open Rv64mc.Proof.Runtime.FromIterET (saved hdr)
open Rv64mc.Proof.Whir.EvaluateBasisT (PreT FInv LInv CallPre callPre_of weight_keep step80 end80 step_mem)
open Rv64mc.Gen.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

/-- `StackWeight::evaluate`'s functional precondition, sealed for the executor. -/
@[irreducible] def CallW (env : Env) (w : Model.StackWeightRust) (x : List E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  StackWeightEvaluateT.PreT env regs m ∧ StackWeight.Pre env w x regs m

/-- `StackWeight::evaluate`'s postcondition, sealed for the executor. -/
@[irreducible] def EvPost (w : Model.StackWeightRust) (x : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  StackWeight.Post w x regs m r' m'

theorem callW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : StackWeightEvaluateW.FnT env p i need)
    (w : Model.StackWeightRust) (x : List E) :
    HoldsT env p i need (CallW env w x) (EvPost w x) (Stop := AbortStop) := by
  unfold CallW EvPost; exact h w x

theorem callW_of {env : Env} {w : Model.StackWeightRust} {x : List E} {regs : Reg → Word} {m : MachineState}
    (h : CallPre env regs m) (hP : StackWeight.Pre env w x regs m) : CallW env w x regs m := by
  unfold CallPre at h; unfold CallW; exact ⟨h, hP⟩

theorem evPost {w : Model.StackWeightRust} {x : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (h : EvPost w x regs m r' m') : StackWeight.Post w x regs m r' m' := by
  unfold EvPost at h; exact h

/-- The loop's head with values: `LInv`, the block holding the weights of the claims done. -/
def LInvW (env : Env) (m M0 : MachineState) (top ret : Word) (regs : Reg → Word)
    (cs : List (Model.StackWeightRust × E)) (point : List E) (q : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env m M0 top ret regs q k R M ∧ Buf cs point q ((m.getMem (regs .x10 + 8#64)).toNat - (k + 1)) M

/-- At the call of `dot` with values: `FInv`, the block holding every claim's weight. -/
def FInvW (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word)
    (cs : List (Model.StackWeightRust × E)) (point : List E) (c0 q : Word) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInv env m top ret regs c0 q R M ∧ env.Live M q (16 * (m.getMem (regs .x10 + 8#64)).toNat) ∧
    Buf cs point q cs.length M

/-- `dot`'s functional precondition, sealed for the executor. -/
@[irreducible] def DotS (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Multilinear.DotOwnT.PreT env xs ys regs m

/-- `dot`'s postcondition, sealed for the executor. -/
@[irreducible] def DotQ (xs ys : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.Dot.Post xs ys regs m r' m'

theorem dotW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Multilinear.DotOwnT.specT env p i need)
    (xs ys : List E) : HoldsT env p i need (DotS env xs ys) (DotQ xs ys) (Stop := AbortStop) := by
  unfold DotS DotQ; exact h xs ys

-- Raised: starting the executor at instruction 66, in the template's second chunk, costs most of the budget.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **From the call of `dot` with values** (instruction 66): the scales' slice loaded through the captures, the
    epilogue, and `dot`'s tail call over the scales and the block's elements, which are the weights where every claim's
    weight evaluates. -/
theorem finW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : needD ≤ need) (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    {cs : List (Model.StackWeightRust × E)} {scales point : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (StackedOpening.BasisPost cs scales point) (fun _ _ _ => False) ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h96 : 96 ≤ need) (hre : regs .x2 = top)
    (hpre : PreT env regs m) (hB : StackedOpening.BasisPre env cs scales point regs m) {c0 q : Word} :
    ∀ R M, FInvW env m top ret regs cs point c0 q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hqL, hbuf⟩
  obtain ⟨hew, hea, heo, hpt, -, hsw, hsa, hso, hsl, hss⟩ := hpre
  obtain ⟨⟨-, ⟨hcL, -⟩, hcnt, -, sp, scap, hsv, hslv⟩, -⟩ := hB
  simp only [StackedOpening.basisCount, StackedOpening.basisScales] at hcnt hsv hslv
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
  simp only [hdr, saved] at hK
  have hdot' := dotW hdot scales (Multilinear.DotSafeT.elemsAt M q (m.getMem (regs .x10 + 8#64)).toNat)
  rv_introT hI
  clear hI_9 hI_13 hKeep
  rv_symT hp with [hL, k16, ks8, ks16] using [hdot']
  all_goals
    have hhk := Spec.Transcript.HeapKept.of_frame hF hnx fun _ h => h.elim
    have hlay := env.layout
    have hcl : cs.length < 2 ^ 64 := by
      unfold Env.Live at hcL; have := (env.next m).isLt; simp only [Layouts.StackClaim.byteSize] at hcL; omega
    have hn : (m.getMem (regs .x10 + 8#64)).toNat = cs.length := by
      rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
    have hsn : scales.length = cs.length := by
      have h1 := hsv.len_eq
      have h2 := hsv.len_le
      have h3 := hsv.cap_lt
      simp only [vecLen, Layouts.Vec.len, List.length_map] at h1 h2
      rw [hsl, hcnt] at h1
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hsp : m.getMem (m.getMem (regs .x10 + 16#64) + 8#64) = sp := hsv.ptr_eq
  · unfold DotS
    simp only [Multilinear.DotOwnT.PreT, Tactic.rf]
    rw [k16, ks8, ks16, hsp]
    rw [hsp] at hss'
    unfold Env.Live at hslv hqL
    have hgN := hW.next_ge
    have hnM := hF.1
    refine ⟨⟨?_, Spec.Transcript.keepEList hhk hsv.elems (by rw [List.length_map]; exact hslv)⟩,
      Multilinear.DotSafeT.sliceArgs_elemsAt (by have := (env.next M).isLt; omega),
      ⟨.inl (by simp only [Layouts.E.byteSize] at hslv ⊢; omega), by
        have := (env.next m).isLt; simp only [Layouts.E.byteSize] at hslv ⊢; omega⟩,
      ⟨.inl ?_, ?_⟩, ?_, ?_⟩
    · rw [hsl, hcnt, List.length_map, hsn]
    · simp only [Multilinear.DotSafeT.elemsAt_length, Layouts.E.byteSize]; omega
    · simp only [Multilinear.DotSafeT.elemsAt_length, Layouts.E.byteSize]; have := (env.next M).isLt; omega
    · rcases hss' with h0 | ⟨-, hw, ha⟩
      · exact .inl (by omega)
      · exact .inr ⟨by rw [hsn, ← hn]; exact hw, ha⟩
    · rcases hq with h0 | ⟨-, hw, ha⟩
      · exact .inl (by simp [Multilinear.DotSafeT.elemsAt_length]; omega)
      · exact .inr ⟨by simpa [Multilinear.DotSafeT.elemsAt_length] using hw, ha⟩
  · intro v hv
    unfold DotQ at hret1_16
    simp only [StackedOpening.basisRust, Option.bind_eq_bind] at hv
    cases hws : cs.mapM (ev point) with
    | none => rw [hws] at hv; cases hv
    | some ws =>
      rw [hws, Option.bind_some] at hv
      have hE := hbuf ws (by rw [List.take_length]; exact hws)
      have hwl : ws.length = cs.length := mapM_length hws
      have he := elemsAt_eq hE
      rw [hwl, ← hn] at he
      rw [he] at hret1_16
      exact hret1_16 v hv

-- Raised: one executor run through `StackWeight::evaluate`'s call and the two stores into the block.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The loop with values**, from its head: `StackWeight::evaluate` of the next claim through its functional
    contract, its value stored into the block, then the head again or `finW`. -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needD : Nat} (hnE : 96 + needE ≤ need) (hnD : needD ≤ need)
    (hev : StackWeightEvaluateW.FnT env p L.evaluate.idx needE)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    {cs : List (Model.StackWeightRust × E)} {scales point : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m M0 : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (StackedOpening.BasisPost cs scales point) (fun _ _ _ => False) ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h96 : 96 ≤ need) (hre : regs .x2 = top)
    (hpre : PreT env regs m) (hB : StackedOpening.BasisPre env cs scales point regs m) {q : Word}
    (hfr : env.Fresh m M0 q ((m.getMem (regs .x10 + 8#64)).toNat * 16)) (hq8 : q.toNat % 8 = 0) :
    ∀ k R M, LInvW env m M0 top ret regs cs point q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env m M0 top ret regs cs point q) fun k R M ⟨hI, hbuf⟩ ih => ?_
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  have hge := hW.next_ge
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h19, hkn, h20, hK, hF, hS, hcode, hnM⟩ := id hI
  have hpre' := hpre
  obtain ⟨-, -, -, hpt, hcl, -⟩ := hpre'
  rw [hre] at hpt hcl
  have hB' := hB
  obtain ⟨⟨-, ⟨hcL, hcW⟩, hcnt, -⟩, hxs⟩ := hB'
  simp only [StackedOpening.basisCount, StackedOpening.basisClaims, BitVec.add_zero] at hcnt hcL hcW
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hnmM := hF.1
  have hMh := hF.2.1
  have hhk := Spec.Transcript.HeapKept.of_frame hF hnx fun _ h => h.elim
  have hcl' : cs.length < 2 ^ 64 := by
    unfold Env.Live at hcL; have := (env.next m).isLt; simp only [Layouts.StackClaim.byteSize] at hcL; omega
  have hn : (m.getMem (regs .x10 + 8#64)).toNat = cs.length := by
    rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl']
  have hj : (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) < cs.length := by omega
  have hl80 := Spec.Transcript.ArrayAt.live_elem hcL hj
  have hl64 : env.Live m (m.getMem (regs .x10) +
      BitVec.ofNat 64 (80 * ((m.getMem (regs .x10 + 8#64)).toNat - (k + 1)))) 64 := by
    unfold Env.Live at hl80 ⊢; simp only [Layouts.StackClaim.byteSize] at hl80; omega
  have hsw : StackWeight.StackWeightAt env M (m.getMem (regs .x10) +
      BitVec.ofNat 64 (80 * ((m.getMem (regs .x10 + 8#64)).toNat - (k + 1))))
      (cw cs ((m.getMem (regs .x10 + 8#64)).toNat - (k + 1))) := by
    have h := (hcW _ hj).1
    simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f0, Nat.add_zero] at h
    simp only [cw, List.getD_eq_getElem _ _ hj]
    exact sw_keep hhk hl64 h
  have hxs' : ESlice env M (regs .x11) (regs .x12) point :=
    ⟨⟨hxs.1.1, Spec.Transcript.keepEList hhk hxs.1.2 (by rw [List.length_map]; exact hxs.2)⟩, hhk.live hxs.2⟩
  have hY : True → _ := fun _ => And.intro hsw (And.intro hxs' (And.intro hl64 hbuf))
  clear hsw hxs' hbuf hcW hl80
  simp only [hdr, saved] at hK
  have hcall := callW hev (cw cs ((m.getMem (regs .x10 + 8#64)).toNat - (k + 1))) point
  rv_introT hI
  clear hI_16 hI_12
  rv_symT hp stop [112, 132] with [hL] using [hcall]
  all_goals
    have hsp : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have hlim96 : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    obtain ⟨hsw, hxs', hl64, hbuf⟩ := hY trivial
  · refine callW_of ?_ ?_
    · refine callPre_of ?_ ?_ <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      · exact weight_keep (hcl _ (by omega)) hF hnx hlim (by rw [hsp]; omega)
      · exact hpt.frame hF (by rw [hsp]; omega)
    · simp only [StackWeight.Pre, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      have hl64M := hhk.live hl64
      unfold Env.Live at hl64M
      exact ⟨⟨.inl (by simp only [Layouts.StackWeight.byteSize]; omega), by
        have := (env.next M).isLt; simp only [Layouts.StackWeight.byteSize]; omega⟩, hsw, hxs'⟩
  · obtain ⟨hK2, hF2, hS2, hc2, hn2⟩ := step_mem (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hI_15 hF hret1_14
      keep1_1 hret1_15 (hret1_17.trans hcode) hlim96 (by omega) (by omega)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hc
      rw [step80, end80, show (m.getMem (regs .x10 + 8#64)).toNat - (0 + 1) + 1 =
        (m.getMem (regs .x10 + 8#64)).toNat by omega]
    clear hc
    have hbuf' := buf_step (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hbuf
      ((Spec.Transcript.HeapKept.of_frame hret1_14 hMh fun _ h => h.elim).keeps
        (by unfold Env.Live; omega)) hj (by omega) (by omega)
      (by simpa only [cw, List.getD_eq_getElem _ _ hj, StackWeight.Post, ev] using evPost hret1_16)
    refine ih (k - 1) _ _ (by omega)
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hK2, hF2, hS2, hc2, ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [step80, show (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) + 1 =
        (m.getMem (regs .x10 + 8#64)).toNat - (k - 1 + 1) by omega]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hn2]; have := hret1_14.1; omega
    · rw [show (m.getMem (regs .x10 + 8#64)).toNat - (k - 1 + 1) =
        (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) + 1 by omega]
      exact hbuf'
  · obtain ⟨hK2, hF2, hS2, hc2, hn2⟩ := step_mem (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hI_15 hF hret1_14
      keep1_1 hret1_15 (hret1_17.trans hcode) hlim96 (by omega) (by omega)
    have hcb : (m.getMem (regs .x10)).toNat + 80 * cs.length < 2 ^ 64 := by
      unfold Env.Live at hcL; have := (env.next m).isLt; simp only [Layouts.StackClaim.byteSize] at hcL; omega
    have hk0 : k = 0 := by
      by_contra hk0
      have := congrArg BitVec.toNat hc
      rw [step80, end80, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    clear hc
    have hbuf' := buf_step (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hbuf
      ((Spec.Transcript.HeapKept.of_frame hret1_14 hMh fun _ h => h.elim).keeps
        (by unfold Env.Live; omega)) hj (by omega) (by omega)
      (by simpa only [cw, List.getD_eq_getElem _ _ hj, StackWeight.Post, ev] using evPost hret1_16)
    refine finW env p i L hp hL hnD hdot hstop hk hstk h16 hW hnx h96 hre hpre hB _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK2, hF2, hS2, hc2, ?_⟩, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · have := hret1_14.1
      have := hret1_14.2.1
      refine .inr ⟨⟨.inl (by rw [hn2]; omega), by omega⟩, .inl ⟨by omega, by omega⟩, hq8⟩
    · unfold Env.Live; rw [hn2]; have := hret1_14.1; omega
    · rw [show cs.length = (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) + 1 by omega]
      exact hbuf'

end Rv64mc.Proof.Whir.EvaluateBasisW
