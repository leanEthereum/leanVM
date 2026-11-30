/-
  Rv64mc.Proof.Bus.GkrW.Products

  The products' part of `verify_gkr_grand_products` with values (`GkrT.prod_ok`, instructions 202 to 287): from the
  children collected (`DInvF`, instruction 202) to the values' part (`GInvF`, instruction 287) or an error's stores
  (`XInvF`, instructions 425, 428, 441). A child's failure (the residual not `Ok`'s niche) goes to 425 with the
  mirror failing. With three children, the values are fixed in the memory at 202 (`Pr.PV`); the replay (the
  transcript's `checked` byte `0`) skips the check (`restL_afterChildren`), else the products are stored (the
  `Pr.ProductsLoop` parts) and `poly_eval` over them is compared with the claim. The count root `(x27, x26)` is
  spilled to `sp + 0x10`, `sp + 0x20` and reloaded before 287, so `cntR` there is the one at 202.

  ## Main results

  * `Pr.pr_okF`: the setup, from instruction 202 to the products' loop (254) or the replay's skip (287)
  * `prod_okF`
-/

import Rv64mc.Proof.Bus.GkrW.ProductsLoop

namespace Rv64mc.Proof.Bus.GkrW.Pr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Bus.GkrT (BaseM Ctx DInv QInv PeInv GInv XInv PMem RsPre RsPost rs_sealed chOk_slot chOk_hk
  pmem_rs k0_of k0_of' rd_lo hk_lo base_none bs_slot kp_above next_slot sh4)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

/-- The values at instruction 202 from `DInvF`'s registers and memory. -/
def pvOf (top : Word) (R : Reg → Word) (M : MachineState) (cb cl : E) (x : List E) (cs : List (List E))
    (tj : Model.TState) : PV :=
  ⟨cntR R, cb, cl, x, cs, tj, R .x21, R .x25, M.getMem (top + 18446744073709551432#64), M⟩

variable {env : Env} {top : Word}

/-- `reserve`'s `out` on the header at `sp + 0x88` lies in the frame. -/
theorem grow_in {r : Reg → Word} {X : MachineState} {a : Word} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (e10 : r .x10 = top + 18446744073709551336#64) (h : GrowOut r X a) :
    top.toNat - 416 ≤ a.toNat ∧ a.toNat < top.toNat := by
  unfold GrowOut rvCapAt rvPtrAt at h
  rw [e10] at h
  simp only [Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr] at h
  have e : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  rcases h with h | h <;> rw [h, toNat_add_ofNat (by omega), e] <;> omega

/-- `KV` of a memory and itself. -/
theorem kv_refl {M : MachineState} : KV env top M M := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

set_option rv_sym.heap true in
/-- **The checks and the products' setup with values**: from three children collected (instruction 202) to the
    replay's skip (287) or the products' loop (254). -/
theorem pr_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hE : Ent env t top regs m) (layer : Word)
    (hG : ∀ R M, GInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩)
    (hQ : ∀ v pp R M, QInvF env ret top regs m t layer v pp 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (cb cl : E) (x : List E) (cs : List (List E)) (tj : Model.TState)
    (hD : DInv env ret top regs m layer 3 R M) (h38 : M.getMem (top + 18446744073709551256#64) = 0#64)
    (hf8 : M.getMem (top + 18446744073709551448#64) = 18446744073709551615#64)
    (hv : PVal env t regs layer (pvOf top R M cb cl x cs tj))
    (h50 : M.getMem (top + 18446744073709551280#64) = (Model.limbs cb).1) (h22 : R .x22 = (Model.limbs cb).2)
    (h48 : M.getMem (top + 18446744073709551272#64) = (Model.limbs cl).1)
    (h40 : M.getMem (top + 18446744073709551264#64) = (Model.limbs cl).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, h8, h9, hl0, h18, h19, h23, hk3, ⟨hB, h30, h68, hV⟩, hBl, hCh⟩ := hD
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim hW.top_le h16 3
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 3 ∧ R .x22 = (Model.limbs cb).2 :=
    ⟨h2, h8, h9, h18, h19, h23, h22⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hwT := hB.2.1.2.1
  have hck : M.getByte (regs .x12 + 352#64) = boolByte tj.checked := by
    have := hv.2.1.1.checked
    simpa only [Layouts.Transcript.checked, pvOf] using this
  have h4 : M.getMem (top + 18446744073709551424#64) = 4#64 := (hBl.resolve_left (by omega)).1
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro hBl hCh)))))
  have hY := PLift.up (And.intro hv (And.intro h38 (And.intro h50 (And.intro h48 h40))))
  clear hB h2 h8 h9 h18 h19 h23 h22 h30 h68 hV hBl hCh hv h38 h50 h48 h40
  rv_introT hR
  rv_symT hp stop [850, 856, 574, 508, 546] with [hL, hlim] using [hac, hhe, hrs']
  -- a child's failure, refuted
  · exact absurd hf8 hc
  -- the collection's failure, refuted
  · exact absurd (h4.symm.trans hc) (by decide)
  -- the replay's skip
  · obtain ⟨hB, h30, h68, hV, hBl, hCh⟩ := hX.down
    obtain ⟨hv, s38, -, -, -⟩ := hY.down
    have hBl' := hBl.imp_right fun h => h.2
    have hc' := chOk_slot (c := 18446744073709551288#64) (v := R .x21) hlim hnM (by decide) hk3 hBl' hCh
    refine hG _ _ (ginvF_of hE hlim ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hc'.1, hc'.2⟩ hv
      (kv_slot kv_refl hnM hlim (by decide)) (by rdf; exact s38) rfl rfl MachineState.getMem_setMem_eq rfl
      fun h' => by rw [hck, show tj.checked = true from h'] at hc; exact absurd hc (by decide))
    · bmf; exact hB
    · rdf; exact h30
    · rdf; exact h68
    · rdf; exact hV.mono (by rw [next_slot hlim (by decide)])
  -- `reserve`'s call
  · obtain ⟨hB, -, -, -, -, -⟩ := hX.down
    obtain ⟨b3, -⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret2_14 hret2_19
      hret2_15 keep2_1
    have g16 := hret2_16
    have g18 := hret2_18
    simp only [show (48#64 : Word).toNat = 48 from rfl] at g18
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rdf, by rdf, ?_, hk3, by bmf; exact b3⟩
    rdf
    refine .inr ⟨by omega, ?_, hret2_17⟩
    unfold Env.Live; nxf; simp only [show (BitVec.ofNat 64 3).toNat = 3 from rfl]; omega
  -- the products' loop
  · obtain ⟨hB, h30, h68, hV, hBl, hCh⟩ := hX.down
    obtain ⟨hv, s38, s50, s48, s40⟩ := hY.down
    obtain ⟨b3, k3⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret2_14 hret2_19
      hret2_15 keep2_1
    unfold RsPost at hret4_16
    obtain ⟨b5, f5, k5, -, e5⟩ := hret4_16
    have g16 := hret2_16
    have g18 := hret2_18
    simp only [show (48#64 : Word).toNat = 48 from rfl] at g18
    have n5 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n5
    have n3 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n3
    have hBl' := (hBl.resolve_left (by omega)).2
    have hH3 : GkrT.HKeep env m M m2 := fun a h1 h2 => by
      have ha : a.toNat < env.heapEnd.toNat := by omega
      rw [k3 a (.inl (by nxf; exact h2))]
      simp (disch := decide) only [rd_lo ha hlim]
    have hq3 := chOk_hk hH3 n3 hk3 (.inr hBl') hCh
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have kv2 : KV env top M m2 := kv_call (kv_slot (kv_slot kv_refl hnM hlim (by decide)) hnM hlim (by decide))
      (hk_frame hret2_14 (by nxf; exact hnM) fun _ h => h.elim)
      (fun b hb => keep2_1 b (Tactic.le_of_toNat (by omega))) hret2_14.1
    have kv4 : KV env top M m4 := by
      refine kv_call (X := ((((((MachineState.setMem m2 (top + 18446744073709551208#64) 48#64).setMem
        (top + 18446744073709551288#64) (R .x21)).setMem (top + 18446744073709551216#64) (R .x27)).setMem
        (top + 18446744073709551336#64) 3#64).setMem (top + 18446744073709551240#64) (r2 .x10)).setMem
        (top + 18446744073709551344#64) (r2 .x10)).setMem (top + 18446744073709551352#64) 0#64) ?_
        (hk_frame hret4_14 (by nxf; exact hret2_14.2.1) fun a h => by
          have := grow_in hlim rfl h; have := env.layout; omega)
        (fun b hb => keep4_1 b (Tactic.le_of_toNat (by omega)) fun h => by have := grow_in hlim rfl h; omega)
        hret4_14.1
      repeat (refine kv_slot ?_ hnM hlim (by decide))
      exact kv2
    have fr : ∀ c : Word, 18446744073709551200 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709551336 →
        MachineState.getMem m4 (top + c) = MachineState.getMem
          (((((((MachineState.setMem m2 (top + 18446744073709551208#64) 48#64).setMem
          (top + 18446744073709551288#64) (R .x21)).setMem (top + 18446744073709551216#64) (R .x27)).setMem
          (top + 18446744073709551336#64) 3#64).setMem (top + 18446744073709551240#64) (r2 .x10)).setMem
          (top + 18446744073709551344#64) (r2 .x10)).setMem (top + 18446744073709551352#64) 0#64) (top + c) :=
      fun c h1 h2 => f5.lo (by have := c.isLt; rw [BitVec.toNat_add]; omega)
        (by have := c.isLt; rw [BitVec.toNat_add]; omega) (by omega)
    have k2 : ∀ c : Word, 18446744073709551200 ≤ c.toNat → MachineState.getMem m2 (top + c) =
        ((M.setMem (top + 18446744073709551232#64) (R .x26)).setMem (top + 18446744073709551224#64)
          (R .x25)).getMem (top + c) := fun c hc => kp_above keep2_1 hlim hc
    refine hQ (pvOf top R M cb cl x cs tj) (r2 .x10) _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, ?_,
      ?_, rfl, by omega, hk3, pmem_rs hlim b5 f5 k5 hret4_14.1 hk3 ?_ ?_ ?_ (by rdf; decide)
        (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret2_14.2.1) (by nxf; omega) hq3.1
        hq3.2, by have := hBl'.2.1; show (M.getMem _).toNat + 96 ≤ _; omega, by omega, hret2_17⟩,
      ⟨hv, kv4, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      g16, ⟨by simp only [prods, List.take_zero, List.map_nil, List.length_nil]; have := (r2 .x10).isLt; omega,
        fun k hk => absurd hk (by simp [prods])⟩⟩
    · show MachineState.getMem m4 (top + 18446744073709551344#64) = _
      rw [e5]; rdf
    · show MachineState.getMem m4 (top + 18446744073709551352#64) = _
      rw [f5.hi (by tn) (by tn) (by tn)]; rdf
    · rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h30
    · rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h68
    · rdf; simp (disch := decide) only [kp_above keep2_1 hlim]; rdf; exact hV.mono (by nxf; omega)
    · rw [fr _ (by decide) (by decide)]; rdf; rw [k2 _ (by decide)]; rdf; exact s38
    · rw [fr _ (by decide) (by decide)]; rdf; rw [k2 _ (by decide)]; rdf; exact s50
    · rw [fr _ (by decide) (by decide)]; rdf; rw [k2 _ (by decide)]; rdf; exact s48
    · rw [fr _ (by decide) (by decide)]; rdf; rw [k2 _ (by decide)]; rdf; exact s40
    · rw [fr _ (by decide) (by decide), fr _ (by decide) (by decide)]; rdf; rw [k2 _ (by decide)]; rdf; rfl
    · rw [fr _ (by decide) (by decide)]; rdf; rfl
    · rw [fr _ (by decide) (by decide)]; rdf; rw [k2 _ (by decide)]; rdf; rfl
    · show tj.checked = true
      cases h' : tj.checked
      · rw [hck, h'] at hc_3; exact absurd rfl hc_3
      · rfl

end Rv64mc.Proof.Bus.GkrW.Pr

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option rv_sym.heap true in
/-- **The products' part with values** (instructions 202 to 287): from the children collected (`DInvF`) to the
    values' part (`GInvF`, instruction 287), a child's failure's stores (instruction 425) or the claim's mismatch's
    (instruction 441), both with the mirror failing (`XInvF`); `alloc` and `handle_error` may end the run. -/
theorem prod_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needM needP : Nat} (hnA : 416 + needA ≤ need)
    (hnH : 416 + needH ≤ need) (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnP : 416 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : GkrT.Ctx env top regs m) (hE : Ent env t top regs m) (layer : Word)
    (hx : ∀ pc, (pc = 850 ∨ pc = 882) → ∀ R M, XInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩)
    (hG : ∀ R M, GInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨k, hD, h38, hcase⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  rcases hcase with ⟨rfl, hf8, cb, cl, x, cs, tj, hG0, hT, hl3, hes, h50, h22, h48, h40, hxs⟩ | ⟨hf8, hG0⟩
  · have hD' := hD
    obtain ⟨-, -, -, -, -, -, -, -, ⟨hB, -, -, hV⟩, hBl, -⟩ := hD'
    have hv : Pr.PVal env t regs layer (Pr.pvOf top R M cb cl x cs tj) :=
      ⟨hG0, hT, hl3, (hBl.resolve_left (by omega)).2.2.1, hB.1.1.2.1, hes, hxs, slice_live ⟨_, hV⟩ hxs⟩
    exact Pr.pr_okF env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC hE layer hG
      (fun v pp R M h => Pr.pl_loopF env p i L hp hL hnM hem hstk h16 hW hC layer v pp
        (fun R M h => Pr.pe_okF env p i L hp hL hnP hpe hstk h16 hW hE layer v (hx 882 (.inr rfl)) hG R M h)
        3 R M ⟨0, by omega, h⟩) R M cb cl x cs tj hD h38 hf8 hv h50 h22 h48 h40
  · obtain ⟨h2, h8, -, -, -, h19, -, -, ⟨hB, -, -, -⟩, -, -⟩ := hD
    have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x19 = 18446744073709551615#64 :=
      ⟨h2, h8, h19⟩
    have hX := PLift.up hB
    clear hB h2 h8 h19
    rv_introT hR
    rv_symT hp stop [850, 408] with [hlim]
    · exact hx 850 (.inl rfl) _ _ ⟨⟨rfl, rfl, hX.down⟩, hG0⟩
    · exact absurd hc hf8

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.prod_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.prod_okF
