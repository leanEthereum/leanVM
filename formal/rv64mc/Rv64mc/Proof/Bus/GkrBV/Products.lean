/-
  Rv64mc.Proof.Bus.GkrBV.Products

  The products' part of `verify_gkr_grand_products` (`GkrB.prod_okB`, instructions 202 to 287) with the epilogue's
  `ValLen` (`GkrBV.FInvB`): `GkrB.pr_okB`, `GkrB.pe_okB` and `GkrB.prod_okB`'s proofs, their error paths through
  `GkrBV.err_okB` (and `GkrB.Products`' private arithmetic lemmas restated). `prod_okBV` takes the children
  collected with `GkrBV.DInvB`: with three children it is `prod_okB` at `k = 3`, so the values' part starts from
  three children; otherwise the residual holds an error, and the check at instruction 202 takes the error path.

  ## Main results

  * `pr_okB`, `pe_okB`, `prod_okB`, `prod_okBV`
-/

import Rv64mc.Proof.Bus.GkrB.ProductsLoop
import Rv64mc.Proof.Bus.GkrBV.Fin

namespace Rv64mc.Proof.Bus.GkrBV

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT
open Rv64mc.Proof.Bus.GkrB
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `HKeep` across stores into the frame. -/
local macro "hks" : tactic => `(tactic| exact hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hnM)

set_option hygiene false in
/-- `HKeep` across stores into the frame after `alloc`. -/
local macro "hks'" : tactic =>
  `(tactic| exact hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret2_14.2.1)

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- The products' allocations fit after the children's bound. -/
private theorem c34 (d : Nat) : c3 d + 334 ≤ pL d := by
  obtain ⟨-, -, -, h3, -, -, -, -, h9⟩ := c_vals d
  omega

/-- The heap holds the products' `alloc` and `reserve` from `DInvB`'s `LX`. -/
private theorem fit_c3 {N0 : Nat} {layer : Word} (h : LX env top regs N0 layer (c3 (dN regs)) M)
    (hl : layer ≠ 0#64) : (env.next M).toNat + 334 ≤ env.heapEnd.toNat := by
  have h1 := lx_fit h hl
  have h2 := h.1
  have h3 := c34 (dN regs)
  omega

/-- `NEXT` within `c4` after `alloc` and `reserve`, from within `c3`. -/
private theorem next_c4 {N0 c n0 n1 n2 a : Nat} (h0 : n0 ≤ N0 + c) (h1 : n1 ≤ n0 + a) (ha : a ≤ 55)
    (h2 : n2 ≤ n1 + 279) : n2 ≤ N0 + (c + 55 + 279) := by
  have := Nat.le_trans h2 (Nat.add_le_add_right (Nat.le_trans h1 (Nat.add_le_add h0 ha)) 279)
  rwa [Nat.add_assoc N0, Nat.add_assoc N0] at this

/-- The capacity check of `k << 4` bytes passes for `k ≤ 3`. -/
private theorem cap_ok {k : Nat} (hk : k ≤ 3) :
    (BinOp.ult.eval (0#64) (BitVec.ofNat 64 k >>> 60) |||
      BinOp.ult.eval (9223372036854775800#64) (BitVec.ofNat 64 k <<< 4)) = 0#64 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals decide

set_option rv_sym.heap true in
/-- **The checks and the products' setup with no abort**: from the children collected (instruction 202) to an
    error's stores (425, 428), the replay's skip (287), the products' loop (254) or `poly_eval` with no children
    (273). -/
theorem pr_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 416 + needA ≤ need) (hnR : 416 + needR ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hrs : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (hG : ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩)
    (hQ : ∀ q pp R M, QInvB env ret top regs m N0 layer k q pp 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩)
    (hPe : ∀ q R M, PeInvB env ret top regs m N0 layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GkrB.DInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h23, hk3, ⟨hB, h30, h68, hV⟩, hBl, hCh⟩, hX0, h25, hCL⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hrs' := rs_sealedB (ret := ret) hrs hC.tO hlim hW.top_le h16 k
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k := ⟨h2, h8, h9, h18, h19, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hwT := hB.2.1.2.1
  have e4 := sh4 hk3
  have hfr := fit_c3 hX0 hl0
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro hBl (And.intro hCh
    (And.intro hX0 (And.intro h25 hCL))))))))
  clear hB h2 h8 h9 h18 h19 h23 h30 h68 hV hBl hCh hX0 h25 hCL
  rv_introT hR
  rv_symT hp stop [850, 856, 574, 508, 546, 832] with [hL, hlim] using [hal, hrs']
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 850 (by omega) _ _ ⟨rfl, rfl, hX.down.1⟩
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 856 (by omega) _ _ ⟨rfl, rfl, hX.down.1⟩
  · obtain ⟨hB, h30, h68, hV, hBl, hCh, hX0, h25, hCL⟩ := hX.down
    have hBl' := hBl.imp_right fun h => h.2
    have hc := chOk_slot (c := 18446744073709551288#64) (v := R .x21) hlim hnM (by decide) hk3 hBl' hCh
    refine hG _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hc.1, hc.2⟩,
      lx_mono (lx_slot hC.tO hB hlim (by decide) (by decide) (by decide) hX0) (by simp only [c4]; omega), h25,
      chLen_slot hlim hnM (by decide) hk3 hBl' hCL⟩
    · bmf; exact hB
    · rdf; exact h30
    · rdf; exact h68
    · rdf; exact hV.mono (by rw [next_slot hlim (by decide)])
  · exfalso
    obtain ⟨-, h30, -⟩ := hX.down
    rw [h30] at hc
    exact hc (cap_ok hk3)
  · obtain rfl := k0_of hk3 hc
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rdf, by rdf, .inl (by simp), hk3, ?_⟩, by nxf; omega⟩
    bmf; exact hX.down.1
  · obtain rfl := k0_of hk3 hc_5
    obtain ⟨hB, h30, h68, hV, hBl, hCh, hX0, h25, hCL⟩ := hX.down
    unfold RsPostB RsPost at hret1_16
    obtain ⟨⟨b2, f2, k2, -, -⟩, hn2, ht2⟩ := hret1_16
    have hn1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at hn1 hn2
    refine hPe _ _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, ?_, hk3,
      pmem_rs hlim b2 f2 k2 hret1_14.1 hk3 (by rdf; exact h30) (by rdf; exact h68)
        (by rdf; exact hV.mono (by nxf; omega)) (by rdf) (by hks) (by nxf; omega) (hBl.imp_right fun h => h.2) hCh,
      .inl rfl⟩, ⟨next_c4 hX0.1 (Nat.le_refl _) (Nat.zero_le 55) hn2, ?_, ?_, hX0.2.2.2⟩, ?_,
      fun j hj => absurd hj (by omega)⟩
    · show MachineState.getMem m1 (top + 18446744073709551352#64) = _
      rw [f2.hi (by tn) (by tn) (by tn)]; rdf
    · rw [ht2]; simp (disch := decide) only [tag_slot hC.tO hB hlim]; exact hX0.2.1
    · rw [f2.lo (by tn) (by tn) (by omega)]; rdf; exact hX0.2.2.1
    · rw [f2.lo (by tn) (by tn) (by omega)]; rdf; exact h25
  · exfalso; exact hc (by rw [k0_of hk3 hc_5])
  · show (env.next _).toNat + Runtime.AllocB.allocBudget _ _ ≤ env.heapEnd.toNat
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e4]
    omega
  · exfalso
    rw [hc] at hret2_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hret2_16
    omega
  · obtain ⟨hB, -, -, -, -, -⟩ := hX.down
    obtain ⟨b3, -⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret2_14 hret2_20
      hret2_15 keep2_1
    have hk64 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have g16 := hret2_16
    have g18 := hret2_18
    have g19 := hret2_19
    rw [e4] at g18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e4] at g19
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rdf, by rdf, ?_, hk3, by bmf; exact b3⟩, by nxf; omega⟩
    rdf
    refine .inr ⟨by omega, ?_, hret2_17⟩
    unfold Env.Live; nxf; rw [hk64]; omega
  · exfalso; exact hc_5 (by rw [k0_of' hk3 hc]; rfl)
  · obtain ⟨hB, h30, h68, hV, hBl, hCh, hX0, h25, hCL⟩ := hX.down
    have hk1 : k ≠ 0 := fun h => hc (by rw [h])
    obtain ⟨b3, k3⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret2_14 hret2_20
      hret2_15 keep2_1
    unfold RsPostB RsPost at hret4_16
    obtain ⟨⟨b5, f5, k5, -, e5⟩, hn5', ht5⟩ := hret4_16
    have g16 := hret2_16
    have g18 := hret2_18
    have g19 := hret2_19
    rw [e4] at g18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e4] at g19
    have n5 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n5 hn5'
    have n3 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n3
    have hBl' := (hBl.resolve_left hk1).2
    have hH3 : HKeep env m M m2 := fun a h1 h2 => by
      have ha : a.toNat < env.heapEnd.toNat := by omega
      rw [k3 a (.inl (by nxf; exact h2))]
      simp (disch := decide) only [rd_lo ha hlim]
    have hq3 := chOk_hk hH3 n3 hk3 (.inr hBl') hCh
    have hl3 := chLen_hk hH3 hk3 (.inr hBl') hCL
    refine hQ (M.getMem (top + 18446744073709551432#64)) (r2 .x10) _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl,
      ?_, ?_, rfl, by omega, hk3, pmem_rs hlim b5 f5 k5 hret4_14.1 hk3 ?_ ?_ ?_ (by rdf) (by hks') (by nxf; omega) hq3.1
        hq3.2, by have := hBl'.2.1; omega, by omega, hret2_17⟩,
      ⟨next_c4 hX0.1 g19 (by omega) hn5', ?_, ?_, hX0.2.2.2⟩, ?_,
      chLen_hk k5 hk3 (chOk_hk (by hks') (by nxf; omega) hk3 hq3.1 hq3.2).1 (chLen_hk (by hks') hk3 hq3.1 hl3)⟩
    · show MachineState.getMem m4 (top + 18446744073709551344#64) = _
      rw [e5]; rdf
    · show MachineState.getMem m4 (top + 18446744073709551352#64) = _
      rw [f5.hi (by tn) (by tn) (by tn)]; rdf
    · rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h30
    · rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h68
    · rdf; simp (disch := decide) only [kp_above keep2_1 hlim]; rdf; exact hV.mono (by nxf; omega)
    · rw [ht5]; simp (disch := decide) only [tag_slot hC.tO hB hlim]
      have hT := (tr_low hC.tO hB).1
      have hlT := hB.2.1.2.1.lt
      simp only [Layouts.Transcript.byteSize] at hlT
      rw [k3 _ (by rcases hT with h | h <;> (nxf; omega))]
      simp (disch := decide) only [tag_slot hC.tO hB hlim]; exact hX0.2.1
    · rw [f5.lo (by tn) (by tn) (by omega)]; rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact hX0.2.2.1
    · rw [f5.lo (by tn) (by tn) (by omega)]; rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h25

set_option rv_sym.heap true in
/-- **`poly_eval` over the products and the comparison with no abort** (instruction 273): to the claim's mismatch
    (441) or the values' part (287), the challenges' length back in `x25`. -/
theorem pe_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 416 + needP ≤ need) (hpe : PeW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (q : Word)
    (hG : ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PeInvB env ret top regs m N0 layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h20, h23, h26, hk3, hP, hpp⟩, hPX⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x26 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h9, h18, h19, h20, h23, h26⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hs00 := hP.1.1.2.2.1
  have hn0 := hP.1.1.1.1
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have hX := PLift.up (And.intro hP hPX)
  clear hP hPX h2 h8 h9 h18 h19 h20 h23 h26
  rv_introT hR
  rv_symT hp stop [882, 574] with [hL, hlim] using [hpe]
  all_goals
    have hx' := px_call hC.tO hlim hk3 hX.down.1 hret1_14 hret1_17 hret1_15 keep1_1 hret1_16 hX.down.2
    obtain ⟨b, h30, h68, hV, h8, hBl, hCh⟩ := pmem_none hlim hk3 hX.down.1 hret1_14 hret1_17 hret1_15 keep1_1
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 882 (by omega) _ _ ⟨rfl, rfl, b⟩
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 882 (by omega) _ _ ⟨rfl, rfl, b⟩
  · refine hG _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, ?_, hk3, b, h30, h68, ?_, hBl, hCh⟩, hx'.1, hX.down.2.2.1,
      hx'.2.2⟩
    · show M.getMem _ = _
      rw [← kp_above keep1_1 hlim (by decide)]; exact h8
    · show VecOk env m1 _ _ (M.getMem (top + 18446744073709551224#64))
      rw [← kp_above keep1_1 hlim (by decide)]; exact hV

/-- **The products' part with no abort** (instructions 202 to 287): from the children collected to the values'
    part, or an error's stores. -/
theorem prod_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needM needP : Nat} (hnA : 416 + needA ≤ need) (hnR : 416 + needR ≤ need)
    (hnM : 416 + needM ≤ need) (hnP : 416 + needP ≤ need) (hal : AlW env p L.alloc.idx needA)
    (hrs : RsW env p L.reserve.idx needR) (hem : MuW env p L.mul.idx needM) (hpe : PeW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (_hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (hG : ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GkrB.DInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ :=
  have hPe := fun q => pe_okB env p i L hp hL hnP hpe hstk h16 hW hC hfin layer N0 k q hG
  pr_okB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hfin layer N0 k hG
    (fun q pp R M h => pl_loopB env p i L hp hL hnM hem hstk h16 hW hC layer N0 k q pp hPe k R M ⟨0, by omega, h⟩) hPe

set_option rv_sym.heap true in
/-- **The products' part from `GkrBV.DInvB`**: with three children, `prod_okB` at `k = 3`; with the residual an
    error, the residual check (instruction 202) to the error's stores (425). -/
theorem prod_okBV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needM needP : Nat} (hnA : 416 + needA ≤ need) (hnR : 416 + needR ≤ need)
    (hnM : 416 + needM ≤ need) (hnP : 416 + needP ≤ need) (hal : AlW env p L.alloc.idx needA)
    (hrs : RsW env p L.reserve.idx needR) (hem : MuW env p L.mul.idx needM) (hpe : PeW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat)
    (hG : ∀ R M, GInvB env ret top regs m N0 layer 3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, DInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  rintro k R M ⟨hD, hk | hres⟩
  · subst hk
    exact prod_okB env p i L hp hL hnA hnR hnM hnP hal hrs hem hpe hstk h16 hW hC hCB hfin layer N0 3 hG R M hD
  · obtain ⟨⟨h2, h8, -, -, -, h19, -, -, ⟨hB, -⟩, -⟩, -⟩ := hD
    have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
    have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x19 = 18446744073709551615#64 :=
      ⟨h2, h8, h19⟩
    have hX := PLift.up hB
    clear hB h2 h8 h19
    rv_introT hR
    rv_symT hp stop [850, 408] with [hL, hlim]
    · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 850 (by omega) _ _ ⟨rfl, rfl, hX.down⟩
    · exact absurd hc hres

end Rv64mc.Proof.Bus.GkrBV

/-- info: 'Rv64mc.Proof.Bus.GkrBV.pr_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.pr_okB

/-- info: 'Rv64mc.Proof.Bus.GkrBV.pe_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.pe_okB

/-- info: 'Rv64mc.Proof.Bus.GkrBV.prod_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.prod_okB

/-- info: 'Rv64mc.Proof.Bus.GkrBV.prod_okBV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.prod_okBV
