/-
  Rv64mcFaithful.ProofF.Walk.P10V

  **`verify_stacked_opening`'s call from part P10** (labels 993 to 997): from `S993`, the transcript at `sp + 0xf8`,
  the root's copy at `sp + 0x260`, the stack's log, the rate from `sp + 0x90` and the stack claims' slice, the call,
  to label 998 (`C10`). The call's registers read as `vsoRegs` (`vsoRegs10`), its stop as `walk`'s (`vsoStop10`),
  `Fix8` for the stack claims' blocks (`Fix8.bS10`), and `C10` from its post (`c10_of10v`).

  ## Main results

  * `rate10`, `vsoRegs10`, `vsoStop10`, `Fix8.bS10`, `c10_of10v`, `seg10V`
-/

import Rv64mcFaithful.ProofF.Walk.P10V1

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Whir Rv64mc.ProofF.Whir.StackedOpening
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The rate at `sp + 0x90`** and the stack's log as the call's `a3` and `a2` read them. -/
theorem rate10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S993 V v k lv r M) :
    (M.getMem (V.sp + 144#64)).toNat = v.rate ∧ (BitVec.ofNat 64 v.l.stackLog).toNat = v.l.stackLog ∧
      v.l.stackLog < 2 ^ 64 := by
  have hr := hS.fix.md.rate
  rw [hO.sl_eq] at hr
  have hs64 : v.l.stackLog < 2 ^ 64 := by have := hS.model.k.p.c.g.b.a.stk.2; omega
  refine ⟨?_, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64], hs64⟩
  rw [show (144#64 : Word) = BitVec.ofNat 64 0x90 from rfl, hr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- **`verify_stacked_opening`'s run and panic at the call's registers** are theirs at `vsoRegs`: only `a2`, `a3`
are read. -/
theorem vsoRegs10 {t : Model.TState} {d : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)} {n q : Nat}
    {regs : Reg → Word} (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h12 : (regs .x12).toNat = n)
    (h13 : (regs .x13).toNat = q) :
    vsoRun t d cs regs = vsoRun t d cs (vsoRegs n q) ∧ (vsoFail t d cs regs ↔ vsoFail t d cs (vsoRegs n q)) := by
  constructor <;> simp only [vsoRun, vsoFail, h12, h13, Cut.vsoRegs_x12 hn, Cut.vsoRegs_x13 hq]

/-- **`verify_stacked_opening`'s stop is `walk`'s**: no `Room` for `vsoP` above `τ` leaves none for `walkP` above
the entry's, and its panic is `walkFail`'s past step 7. -/
theorem vsoStop10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S993 V v k lv r M) {τ : Nat}
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 11 + Cut.ocOpen v)
    {regs : Reg → Word} (h12 : regs .x12 = BitVec.ofNat 64 v.l.stackLog)
    (h13 : regs .x13 = M.getMem (V.sp + 144#64)) :
    ∀ fr st r' m', r' .x10 = 2 ∧
      (¬ Room V.env.alloc τ (vsoP (regs .x12).toNat (regs .x13).toNat v.scs) ∨ vsoFail v.t8 v.root v.scs regs) →
      rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩ := by
  obtain ⟨er, es, hs64⟩ := rate10 hO hS
  have e12 : (regs .x12).toNat = v.l.stackLog := by rw [h12, es]
  have e13 : (regs .x13).toNat = v.rate := by rw [h13, er]
  intro fr st r' m' hs hacc
  rcases hs.2 with hR' | hF
  · refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hR' ?_⟩ hacc
    -- Budget note: `verify_stacked_opening`'s stop (no `Room` for `vsoP stack_log rate scs` above `τ`) goes to
    -- `¬ Room` for `walkP` above the entry's `τ`, by `Cut.budget_call` at `j = 11` (`RunR.walkCosts_get11`).
    have h11 := hS.model.walkCosts_get11
    obtain ⟨-, -, hH⟩ := hS.stk.choose_spec
    have hb := Cut.budget_call hbud hH.charged (Cut.walkCosts_lt_length h11)
    rw [Cut.walkCosts_getElem h11] at hb
    rw [e12, e13]
    unfold Room at hR ⊢
    omega
  · -- Budget note: `verify_stacked_opening`'s panic (`vsoFail`) is `walkFail`'s past step 7
    -- (`RunR.walkFail_vso10`), at `vsoRegs` since only `a2`, `a3` are read.
    exact hO.hstop fr st r' m' ⟨hs.1, .inr (hS.model.walkFail_vso10
      ((vsoRegs10 hs64 (BitVec.isLt _) e12 e13).2.1 hF))⟩ hacc

/-- `Fix8` does not read the stack claims' blocks. -/
theorem Fix8.bS10 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState} (h : Fix8 V v k r M)
    (xS : List Hole) : Fix8 V v { k with bS := xS } r M :=
  let ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩ := h
  ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩

-- The assembly of `C10`: the call's frame as a segment's over every block in use, `Md` kept over `O10w`, the frame
-- words and blocks outside the transcript and the root kept, the heap past budget entry 11 at drift `0`.
/-- **Label 998 from `verify_stacked_opening`'s post**: the call's frame within `HeapW` over the transcript at
`sp + 0xf8` and the root's copy at `sp + 0x260`, owning nothing; `C10` with the stack claims' blocks. -/
theorem c10_of10v (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S993 V v k lv r M) {bufs : List Hole} (hSC : StackClaimsAtH M (V.sp + 856#64) v.scs (bufs ++ k.bO))
    (hcap : M.getMem (V.sp + 856#64) = BitVec.ofNat 64 (capTo (capTo 1 (Cut.nStack v)) (Cut.nStack v + 1)))
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) 11 (Cut.ocOpen v))
    {τ : Nat} (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 11 + Cut.ocOpen v)
    {regs ro r1 : Reg → Word} {M' : MachineState} {g' : LHeap} {lv' : List Hole}
    (e2 : regs .x2 = V.sp) (e10 : regs .x10 = V.sp + 248#64) (e11 : regs .x11 = V.sp + 608#64)
    (e12 : regs .x12 = BitVec.ofNat 64 v.l.stackLog) (e13 : regs .x13 = M.getMem (V.sp + 144#64))
    (hf : FrameW (HeapW V.env lv [] VsoOut regs M) M M') (hst : V.env.Static M') (hcd : M'.code = M.code)
    (hA' : AllocAt V.env.alloc M' g' lv') (hPR : PostRel lv [] τ 0 lv') (hlv : lv' = lv)
    (hpost : VsoPost V.env v.t8 V.pbs v.root v.scs regs M ro M')
    (h2 : r1 .x2 = V.sp) (h9 : r1 .x9 = r .x9) (h10 : r1 .x10 = ro .x10) (h19 : r1 .x19 = r .x19)
    (h22 : r1 .x22 = r .x22) (h23 : r1 .x23 = r .x23) (h24 : r1 .x24 = r .x24) :
    V.on Cut.C10 lv' r1 M' v { k with bS := bufs ++ k.bO } := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e608 := hO.sl_toNat (o := 608) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hf' : FrameW (WS V lv (VsoOut regs M)) M M' := ws_of9r e2 (fun b hb => ⟨hb, List.not_mem_nil⟩) hf
  have hout : ∀ a, VsoOut regs M a → V.sp.toNat + 0xf8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x280 :=
      fun a ha => by
        unfold VsoOut at ha
        rw [e10, e11, e248, e608] at ha
        simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Digest.byteSize] at ha
        omega
  have ks : ∀ o, o < 0x620 → (o + 8 ≤ 0xf8 ∨ 0x280 ≤ o) →
      M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o h1 h3 => by
    rw [hO.sl_eq]
    refine hf' _ (hO.mw_frame (by rw [hO.sl_toNat h1]; omega) fun ho => ?_)
    have := hout _ ho
    rw [hO.sl_toNat h1] at this
    omega
  have hown : ∀ b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs, b ∈ lv ∧ InHeapB V.env b := fun b hb =>
    ⟨heapAt_mem8 hH hb, (hH.fresh b hb).2⟩
  have bks : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) → BK M M' bs :=
    fun bs hs y hy => hf' y (hO.mw_blk9r (fun b hb => hown b (hs b hb)) (fun a ha => by have := hout a ha; omega)
      hy)
  have wk : ∀ o n, o + n ≤ 0x620 → 0x280 ≤ o → n % 8 = 0 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n :=
    fun o n h1 h3 h8 o' h4 h5 => by
      rw [Rv64mc.ProofF.Layout.addN]; exact ks _ (by omega) (by omega)
  obtain ⟨hmd, -, -⟩ := hO.fix10_keep (hS.fix.bS10 (bufs ++ k.bO)) hH
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hb)))) hf'
    (fun a ha => by have := hout a ha; unfold O10w; omega) (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact (hown b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ hb))))).1
      · exact heapAt_sub hH b hb) h2 hst hcd
  -- the heap past budget entry 11, drift `0`
  have hsp : Cut.spentTo V.bc V.pi V.pf 11 + 0 ≤ Cut.spentTo V.bc V.pi V.pf 12 := by
    rw [Cut.spentTo_succ hS.model.walkCosts_get11]
  have hH' := heapAt_ret10 (rest := k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs) (o := []) (own := []) (bufs := [])
    (by rw [List.append_nil]; exact hH) (List.Perm.refl _) hτ hbud hA' hPR (by rw [hlv]; simp) (by simp) hsp
  rw [List.append_nil] at hH'
  have hH2 := heapAt_perm6 hH' (own' := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++
    k.bK ++ (bufs ++ k.bO)) (by
      rw [List.perm_iff_count]; intro a
      simp only [Cut.Bk.toM, Cut.Bk.toB, List.count_append]
      omega)
  -- the point, the claims, the stack claims
  obtain ⟨hpe, hp340, hpc0⟩ := hS.point
  obtain ⟨c, e19, hlen, hc60, hKb⟩ := hS.slices
  obtain ⟨er, es, hs64⟩ := rate10 hO hS
  have hrun := vsoRegs10 (regs := regs) (q := v.rate) (t := v.t8) (d := v.root) (cs := v.scs) hs64 (BitVec.isLt _)
    (by rw [e12, es]) (by rw [e13, er])
  have e856 : Cut.sl V.R0 0x358 = V.sp + 856#64 := hO.sl_eq 0x358
  refine ⟨hmd, hS.model, hS.extF,
    ⟨evec_move hpe (wk _ _ (by decide) (by decide) (by decide)) (bks _ fun b hb =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))),
      by rw [ks 0x340 (by decide) (by decide)]; exact hp340,
      by rw [ks 0xc0 (by decide) (by decide), ks 0x348 (by decide) (by decide)]; exact hpc0⟩,
    claims_keep8 hS.claims (ks 0x328 (by decide) (by decide)) ?_ ?_ (bks _ fun b hb =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))),
    ⟨c, h19.trans e19, hlen, hc60, h22 ▸ hKb⟩,
    ⟨?_, by rw [ks 0x358 (by decide) (by decide), e856]; exact hcap⟩,
    ⟨h23.trans hS.regs.2.1, h24.trans hS.regs.2.2.1, h9.trans hS.regs.2.2.2.1⟩, hlv ▸ hH2, ?_⟩
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide) (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide) (by decide)
  · rw [e856]
    refine Rv64mc.ProofF.Multilinear.ExtendClaims.StackClaimsAtH.keep hSC ?_ (bks _ fun b hb => ?_)
    · rw [← e856]; exact wk _ _ (by decide) (by decide) (by decide)
    · rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_right _ hb
      · simp [Cut.Bk.toM, Cut.Bk.toB, hb]
  · unfold VsoPost at hpost
    rw [← hrun.1]
    rcases hk : vsoRun v.t8 v.root v.scs regs with _ | ⟨⟨⟩, t9⟩ <;> rw [hk] at hpost <;> dsimp only at hpost ⊢
    · exact ⟨h10 ▸ hpost.1, fun h => hpost.2 (hrun.2.2 h)⟩
    · obtain ⟨hok, htr, hpa⟩ := hpost
      rw [e10] at htr hpa
      exact ⟨h10 ▸ hok, etA ▸ htr, by rw [etA, hpa, ← etA]; exact hS.tr.proof⟩

set_option rv_sym.heap true in
/-- **Labels 993 to 997**: from `S993` through `verify_stacked_opening`, to label 998 (`C10`). -/
theorem seg10V (hO : Ok V L need) (hK : ∀ v, K10 V v) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S993 V v k lv r M) : At V 1986 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nV, hvso, hnV⟩ := hO.callees.vso
  have h2 : r .x2 = V.sp := hS.regs.1
  obtain ⟨bufs, hSC, hcap, hH⟩ := hS.stk
  obtain ⟨τ, hτ, hbud⟩ := hH.budget
  obtain ⟨cb, hpre⟩ := pre10 hO hS τ
  have hV := (hvso v.t8 V.pbs v.root v.scs cb lv [] τ).mono_pre
    (Pre' := fun regs m => regs .x2 = V.sp ∧ regs .x10 = V.sp + 248#64 ∧ regs .x11 = V.sp + 608#64 ∧
      regs .x12 = BitVec.ofNat 64 v.l.stackLog ∧ regs .x14 = M.getMem (V.sp + 864#64) ∧
      regs .x15 = BitVec.ofNat 64 (Cut.nStack v + 1) ∧ m = M) fun regs m ⟨e2, e10, e11, e12, e14, e15, hm⟩ => by
      subst hm
      exact ⟨⟨rfl, hpre regs e2 e10 e11 e12 e14 e15⟩, hτ⟩
  clear hvso
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  unfold At Layout.Frame.At
  have hR : r .x2 = V.sp ∧ r .x12 = BitVec.ofNat 64 v.l.stackLog ∧ r .x14 = M.getMem (V.sp + 864#64) ∧
      r .x15 = BitVec.ofNat 64 (Cut.nStack v + 1) := ⟨h2, hS.regs.2.2.2.2.1, hS.regs.2.2.2.2.2.1,
    hS.regs.2.2.2.2.2.2⟩
  rv_introT hR
  rv_symTH hp stop [1996] with [hL, hnV] using [hV]
  · exact hfr.static
  -- Budget note: the call's stop is `¬ Room` by `Cut.budget_call` at `j = 11` (`RunR.walkCosts_get11`), its
  -- `vsoFail` `walkFail` past step 7 (`vsoStop10`).
  · exact vsoStop10 hO hS hbud rfl rfl
  · obtain ⟨g', lv', hA', hPR, hlv, hpost⟩ := hret1_16
    exact hK v _ lv' _ m1 (c10_of10v hO hS hSC hcap hH hτ hbud rfl rfl rfl rfl rfl hret1_14 hret1_15 hret1_17 hA'
      hPR hlv hpost rfl rfl rfl rfl rfl rfl rfl)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.rate10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.rate10

/-- info: 'Rv64mc.ProofF.Walk.vsoRegs10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.vsoRegs10

/-- info: 'Rv64mc.ProofF.Walk.vsoStop10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.vsoStop10

/-- info: 'Rv64mc.ProofF.Walk.Fix8.bS10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Fix8.bS10

/-- info: 'Rv64mc.ProofF.Walk.c10_of10v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.c10_of10v

/-- info: 'Rv64mc.ProofF.Walk.seg10V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10V

end Rv64mc.ProofF.Walk
