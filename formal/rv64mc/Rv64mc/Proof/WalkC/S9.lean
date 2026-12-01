/-
  Rv64mc.Proof.WalkC.S9

  `walk`'s combined part `S9` (template labels 665 to 690) from this worker's stronger join `I665E` (`S9Defs`) to
  `I691C`: the out-of-domain claim pushed onto the stack claims, after `RawVec::grow_one` (65) when full. The skeleton
  is `WalkB.s9X` (`grow_one` through `WalkB.sealedGB`, the no-abort contract); `tail671E` is `WalkB.tail671X` with
  `F691C` added at its end (`f691_stores`).

  Each branch supplies `f691_stores` the stack claims at the memory before the stores, their weights' buffers off
  the store's slot, and that memory agreeing with `X665`'s `M0` where the transcript and the ghosts are known:

  * with room, the memory is `I665E`'s: the slot is in the buffer, which was allocated since `M0` (`X665`), and every
    weight's buffer is below `M0`'s `NEXT` or apart from the buffer (`X665`'s `ClaimsR`);
  * full, `grow_one` moves the claims' words to a fresh buffer above `NEXT` and keeps the heap below it but the
    header (`WalkB.GPostB`), so the claims move (`claimsAt_move`) and every weight's buffer, live before, is below
    the slot.

  ## Main results

  * `agree_frame`, `tail671E`, `s9E`
-/

import Rv64mc.Proof.WalkC.S9Fin

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr fw Hdr G Agree W3 Scl GPre GPost gne elt st_ok st_ok0 fin691c I665 I691)
open Rv64mc.Proof.WalkW (InvW Gh GhOk FrF RunEq Rest kOpen stackClaims lay rootA)
open Rv64mc.Proof.WalkB (I665X I691X TB LayM OodW k8 k9 cS9 wB cP66 tb_keepW fin691cX sealedGB GPreB GPostB not_hdr)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (SC weightOk_move)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **A call's frame writing only the stack claims' header** agrees with the heap below `NEXT` and the words at or
    above `top`. -/
theorem agree_frame {top : Word} {M X : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hf : env.Frame (sp top) (Hdr top) M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : Agree env top M X := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have nH : ∀ b : Word, Hdr top b → top.toNat - 152 ≤ b.toNat ∧ b.toNat < top.toNat - 128 := fun b h => by
    unfold Hdr InRange at h; rw [fw (k := 152) (by omega) rfl] at h; omega
  exact ⟨hf.1, fun b hb => hf.getMem_below_next hnx hb fun h => by have := nH b h; omega,
    fun b hb => hf.getMem_above (by rw [esp]; omega) (by rw [esp]; omega) fun h => by have := nH b h; omega⟩

/-- **From label 671 to `I691C`**: `WalkB.tail671X`'s stores, with the functional facts `f691_stores` reads: the
    stack claims at `X` (`len` of them, the vector's length word), their weights' buffers off the slot, and `X`
    agreeing with `N0`, where the transcript and the ghosts are known, below `N0`'s `NEXT` the buffer. -/
theorem tail671E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs R1 : Reg → Word} {m M0 X N0 : MachineState}
    {g : Gh} {q : Model.PlacementRust} {rw : Model.RingWeightRust} {rt : E}
    {cl : List LeanVM.Protocol.Verifier.ColumnClaim} {s : Model.SummaryRust} {tk : Model.TState}
    (g691 : Goes env p i Q ret top rest regs m 1382 (I691C bc pi pf))
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hWX : Windows env top X)
    (hC : Ctx env top regs m)
    (hG0 : G env ret top regs m M0) (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code)
    (hst : env.Static X) (hV : VecT env X (top + 18446744073709551464#64) 80)
    (hE : ∀ j, j < (R1 .x22).toNat →
      WeightT env X (sp top) (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)))
    (hn : (R1 .x22).toNat + 1 ≤ (vecCap X (top + 18446744073709551464#64)).toNat)
    (hfr : (env.next M0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)
    (hR2 : R1 .x2 = top + 18446744073709550352#64) (hR8 : R1 .x8 = regs .x10) (hTB : TB env top m k9 X)
    (hLX : LayM env M0 (lay top) fun l => OodW top X l ∧
      StackClaimsOk l.stackLog (vecPtr X (top + 18446744073709551464#64)) (R1 .x22).toNat X ∧
        (R1 .x22).toNat ≤ 161)
    (hRun : RunEq bc pi pf
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) tk)
    (hGh : GhOk bc g) (hT0 : TranscriptAt env N0 (tr top) tk) (hF0 : FrF env bc top N0 g)
    (hGN : G env ret top regs m N0) (hAg : Agree env top N0 X)
    (hFK : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = N0.getMem b)
    (hlc : (X.getMem (top + 18446744073709550448#64)).toNat ≤ (X.getMem (top + 18446744073709550432#64)).toNat)
    (hcc : (X.getMem (top + 18446744073709550432#64)).toNat * 16 < 2 ^ 63)
    (hCl : ClaimsAt env X (vecPtr X (sclE top)) ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)))
    (hlen : (R1 .x22).toNat = 1 + (cl.filterMap (Model.onStackRust g.layout)).length)
    (hR : ClaimsR X (vecPtr X (sclE top)) ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout))
      fun s l => s + l ≤ (vecPtr X (sclE top)).toNat + 80 * (R1 .x22).toNat ∨
        (vecPtr X (sclE top)).toNat + 80 * (R1 .x22).toNat + 80 ≤ s)
    (hdN : (env.next N0).toNat ≤ (vecPtr X (sclE top)).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1342, ret, top⟩ :: rest, R1, X⟩ := by
  have hlay := env.layout
  have e472 : top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 := by
    rw [BitVec.add_assoc]; rfl
  have hV' := hV
  obtain ⟨-, ⟨-, -, hb, hc63⟩, -⟩ := hV'
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq,
    ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hc63
  obtain ⟨hp1, hp2, hp3⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hp2
  rw [e472] at hp1 hp2 hp3
  have hnE : (env.next X).toNat ≤ env.heapEnd.toNat := hf.2.1
  have hhe := hWX.heapEnd_le
  have hP2 : (X.getMem (top + 18446744073709551472#64)).toNat + 80 * (R1 .x22).toNat + 80 ≤ 0x78000000 := by
    omega
  have hP2' : (X.getMem (top + 18446744073709551472#64)).toNat + 80 * (R1 .x22).toNat + 80 ≤
      (env.next X).toNat := by omega
  have ePtr : vecPtr X (sclE top) = X.getMem (top + 18446744073709551472#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, e472]
  have hdeq : X.getMem (top + 18446744073709551472#64) + (R1 .x22 <<< 6 + R1 .x22 <<< 4) =
      vecPtr X (sclE top) + BitVec.ofNat 64 (80 * (R1 .x22).toNat) := by
    have hd := elt (P := X.getMem (top + 18446744073709551472#64)) (L := R1 .x22) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [hd, ePtr, toNat_add_ofNat (by omega)]
  have hdT : (X.getMem (top + 18446744073709551472#64) + (R1 .x22 <<< 6 + R1 .x22 <<< 4)).toNat =
      (vecPtr X (sclE top)).toNat + 80 * (R1 .x22).toNat := by
    rw [hdeq, toNat_add_ofNat (by rw [ePtr]; omega)]
  rw [ePtr] at hdN
  clear hp2 hb hc63
  replace hG0 := fun (_ : True) => hG0
  replace hC := fun (_ : True) => hC
  replace hV := fun (_ : True) => hV
  replace hE := fun (_ : True) => hE
  replace hf := fun (_ : True) => hf
  replace hfr := fun (_ : True) => hfr
  replace hTB := fun (_ : True) => hTB
  replace hLX := fun (_ : True) => hLX
  replace hRun := fun (_ : True) => hRun
  replace hT0 := fun (_ : True) => hT0
  replace hF0 := fun (_ : True) => hF0
  replace hGN := fun (_ : True) => hGN
  replace hAg := fun (_ : True) => hAg
  replace hFK := fun (_ : True) => hFK
  replace hCl := fun (_ : True) => hCl
  replace hR := fun (_ : True) => hR
  replace hdeq := fun (_ : True) => hdeq
  replace hdT := fun (_ : True) => hdT
  rv_introT hR2
  rv_symT hp stop [1382] with [hlim]
  rotate_right
  · refine g691 _ _ ⟨fin691cX hlim (hC trivial) (hG0 trivial) (hf trivial) hc hst (hV trivial) (hE trivial) hn
      (hfr trivial) (hdeq trivial) rfl rfl rfl rfl rfl hR8 ?_ rfl rfl (hTB trivial) (hLX trivial) ?_,
      f691_stores hlim hal (hC trivial) (hRun trivial) hGh (hT0 trivial) (hF0 trivial) (hGN trivial)
        (hAg trivial) (hFK trivial) hlc hcc hnE (hCl trivial) hlen (by rw [hdT trivial]; exact hR trivial)
        (hdT trivial) (by rw [hdT trivial]; rw [ePtr]; omega) (by rw [hdT trivial]; rw [ePtr]; omega)
        (hdeq trivial) rfl rfl rfl rfl rfl rfl ?_ rfl⟩
    · rw [Runtime.VecHdrT.vecPtr_eq, e472]; rfl
    · rw [Tactic.rf_get_x12]
    · rw [Runtime.VecHdrT.vecPtr_eq, e472]; rfl
  · exact (st_ok0 hp1 hP2 hp3).1
  · exact (st_ok0 hp1 hP2 hp3).2
  · exact (st_ok (k := 8) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 8) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 16) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 16) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 24) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 24) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 64) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 64) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 72) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 72) hp1 hP2 hp3 (by decide) (by decide)).2

end Rv64mc.Proof.WalkC

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr fw Hdr G Agree I665 GPre GPost)
open Rv64mc.Proof.WalkW (InvW Gh GhOk FrF RunEq kOpen stackClaims lay)
open Rv64mc.Proof.WalkB (I665X TB LayM OodW k8 k9 cS9 wB cP66 tb_keepW sealedGB GPreB GPostB not_hdr)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (SC weightOk_move)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **`S9` from `I665E` to `I691C`**: the out-of-domain claim pushed onto the stack claims functionally and with no
    abort, after `grow_one` when full. -/
theorem s9E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hg : HoldsT env p L.rawVecTStackWeightEE_GrowOne.idx needG
      (GrowOnePreB env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.StackClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.StackClaim.byteSize regs m) GrowOut) :
    PartC env p i need 1330 I665E [(1382, I691C), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB _ _ houts R M hI
  have g691 : Goes env p i Q ret top rest regs m 1382 (I691C bc pi pf) := houts (1382, I691C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  obtain ⟨⟨hIX, -⟩, g, q, rw, rt, cl, s, tk, N0, hRun, hGh, hT0, hF0, hGN, hfN, hroomN, hClM, hlenM, hRM⟩ := hI
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -, hW3M, hV, hS, -⟩, hTB, M0, hG0, hf0, hfr0, hLM⟩ := hIX
  have hl161 : (vecLen M (top + 18446744073709551464#64)).toNat ≤ 161 := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hLM; exact h
  have hfit : (env.next M).toNat + cS9 ≤ env.heapEnd.toNat := by
    have h1 := hTB.2.2
    have h2 := hCB.fit
    have ew : wB = k8 + cS9 + cP66 := rfl
    rw [ew] at h2
    linarith
  have hs := sealedGB hg hlim hV hS hl161 hfit
  have hk9 : ∀ x : Nat, x ≤ (env.next m).toNat + k8 → x + cS9 ≤ (env.next m).toNat + k9 := fun x h => by
    rw [show k9 = k8 + cS9 from rfl, ← Nat.add_assoc]; exact Nat.add_le_add_right h _
  have hTB9 : TB env top m k9 M := ⟨hTB.1, hTB.2.1, le_trans (Nat.le_add_right _ _) (hk9 _ hTB.2.2)⟩
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have hnN : (env.next N0).toNat ≤ env.heapEnd.toNat := hGN.1.1.1.2.1
  have hAgN : Agree env top N0 M := agree_frame hlim hfN hnN
  have hFKN : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → M.getMem b = N0.getMem b :=
    fun b h1 h2 => hfN.getMem_above (by rw [esp]; omega) (by rw [esp]; exact h1) h2
  have hvo := hW3M.2.2.1
  replace hG0 := fun (_ : True) => hG0
  replace hC := fun (_ : True) => hC
  replace hV := fun (_ : True) => hV
  replace hS := fun (_ : True) => hS
  replace hf0 := fun (_ : True) => hf0
  replace hfr0 := fun (_ : True) => hfr0
  replace hB := fun (_ : True) => hB
  replace hTB := fun (_ : True) => hTB
  replace hTB9 := fun (_ : True) => hTB9
  replace hLM := fun (_ : True) => hLM
  replace hk9 := fun (_ : True) => hk9
  replace hRun := fun (_ : True) => hRun
  replace hT0 := fun (_ : True) => hT0
  replace hF0 := fun (_ : True) => hF0
  replace hGN := fun (_ : True) => hGN
  replace hfN := fun (_ : True) => hfN
  replace hroomN := fun (_ : True) => hroomN
  replace hClM := fun (_ : True) => hClM
  replace hlenM := fun (_ : True) => hlenM
  replace hRM := fun (_ : True) => hRM
  replace hAgN := fun (_ : True) => hAgN
  replace hFKN := fun (_ : True) => hFKN
  replace hvo := fun (_ : True) => hvo
  clear hR houts hCB hfit hl161 hW3M
  rv_introT hR'
  rv_symT hp stop [1342] with [hL, hlim] using [hs]
  all_goals
    have hB := hB trivial
    have hG0 := hG0 trivial
    have hS := hS trivial
    have hf0 := hf0 trivial
    have hcM : M.code = M0.code := hB.1.2.1.trans hG0.1.1.2.1.symm
    have hlenE : vecLen M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551480#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    have hcapE : vecCap M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) :=
      Runtime.VecHdrT.vecCap_eq _ _
    have hlc := hS.2.1
    rw [hlenE, hcapE] at hlc
  · obtain ⟨l, bc', a1, a2, a3, hO, hsc, h161⟩ := hLM trivial
    unfold SC at hsc
    rw [hlenE] at hsc h161
    have hne : (M.getMem (top + 18446744073709551480#64)).toNat ≠
        (M.getMem (top + 18446744073709551464#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hroom : (vecLen M (sclE top)).toNat < (vecCap M (sclE top)).toNat := by
      show (vecLen M (top + 18446744073709551464#64)).toNat < _
      rw [hlenE, hcapE]; omega
    have hpN := hroomN trivial hroom
    have hlen1 := hlenM trivial
    rw [show sclE top = top + 18446744073709551464#64 from rfl, hlenE] at hlen1
    refine tail671E p i L hp g691 hlim hal (hW.after hB.1.2.1 hB.1.1.1) (hC trivial) hG0 hf0 hcM hst (hV trivial)
      (fun j hj => hS.2.2.2 j (by rw [hlenE]; exact hj)) ?_ ((hfr0 trivial) ?_) rfl h8 (hTB9 trivial)
      ⟨l, bc', a1, a2, a3, hO, hsc, h161⟩ (hRun trivial) hGh (hT0 trivial) (hF0 trivial) (hGN trivial)
      (hAgN trivial) (hFKN trivial) (hvo trivial).2.1 (hvo trivial).2.2 (hClM trivial) hlen1 ?_ hpN
    · show (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤ _
      rw [hcapE]; omega
    · rw [hlenE, hcapE]; omega
    · have hcap : (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤
          (vecCap M (sclE top)).toNat := by
        show _ ≤ (vecCap M (top + 18446744073709551464#64)).toNat
        rw [hcapE]; omega
      have hpN' : (env.next N0).toNat ≤ (vecPtr M (top + 18446744073709551464#64)).toNat := hpN
      have hcap' : (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤
          (vecCap M (top + 18446744073709551464#64)).toNat := hcap
      have hRM' : ClaimsR M (vecPtr M (top + 18446744073709551464#64))
          ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)) fun s l =>
            s + l ≤ (env.next N0).toNat ∨ s + l ≤ (vecPtr M (top + 18446744073709551464#64)).toNat ∨
              (vecPtr M (top + 18446744073709551464#64)).toNat +
                80 * (vecCap M (top + 18446744073709551464#64)).toNat ≤ s := hRM trivial
      have hR2 : ClaimsR M (vecPtr M (top + 18446744073709551464#64))
          ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)) fun s l =>
            s + l ≤ (vecPtr M (top + 18446744073709551464#64)).toNat +
                80 * (M.getMem (top + 18446744073709551480#64)).toNat ∨
              (vecPtr M (top + 18446744073709551464#64)).toNat +
                80 * (M.getMem (top + 18446744073709551480#64)).toNat + 80 ≤ s :=
        claimsR_imp hRM' hRM' fun s l h _ => by omega
      exact hR2
  · unfold GPreB GPre; exact ⟨⟨rfl, rfl, rfl⟩, hc⟩
  · unfold GPostB GPost at hret1_16
    obtain ⟨⟨hV1, -, hcap1, hfr1, hw1⟩, hwc, hnb⟩ := hret1_16
    have h12 : 1264 ≤ top.toNat := by omega
    have e50 : (top + 18446744073709550432#64).toNat = top.toNat - 1184 := fw (by omega) rfl
    have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
    have hf1 : env.Frame (sp top) (Hdr top) M0 m1 :=
      Env.Frame.trans hf0 hret1_14 (Nat.le_refl _) fun a h => .inr (.inr (.inr h))
    have hab : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → m1.getMem b = M.getMem b :=
      fun b h1 h2 => hret1_14.getMem_above (by rw [esp]; omega) (by rw [esp]; exact h1) h2
    have hTB1 : TB env top m k9 m1 := tb_keepW hlim (hC trivial) hB.2.2.2
      (fun b hb => hret1_14.getMem_below_next hnx (by omega) fun h => by
        unfold Hdr InRange at h; rw [fw (k := 152) (by omega) rfl] at h; omega)
      hab hret1_14.1 (hTB trivial) (le_trans hnb ((hk9 trivial) _ (hTB trivial).2.2))
    obtain ⟨l, bc', a1, a2, a3, hO, hsc, h161⟩ := hLM trivial
    unfold SC at hsc
    rw [hlenE] at hsc h161
    have hAgM : Agree env top M m1 := agree_frame hlim hret1_14 hnx
    have k50 := hab _ (by rw [e50]; omega) (not_hdr h12 (.inl (by rw [e50]; omega)))
    have k60 := hab _ (by rw [e60]; omega) (not_hdr h12 (.inl (by rw [e60]; omega)))
    have hlen1 := hlenM trivial
    rw [show sclE top = top + 18446744073709551464#64 from rfl, hlenE] at hlen1
    -- the claims moved to the new buffer
    have hPl := (hClM trivial).1
    unfold Env.Live at hPl
    have hV1' := hV1
    obtain ⟨-, ⟨-, -, hb1, -⟩, -⟩ := hV1'
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq m1,
      ← Runtime.VecHdrT.vecCap_eq m1 (top + 18446744073709551464#64)] at hb1
    obtain ⟨-, hq2, -⟩ := hb1.resolve_left (by omega)
    unfold Env.Live at hq2
    rw [hcapE] at hcap1
    have hwP : ∀ c, c < 80 * ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)).length →
        c % 8 = 0 → m1.getMem (vecPtr m1 (sclE top) + BitVec.ofNat 64 c) =
          M.getMem (vecPtr M (sclE top) + BitVec.ofNat 64 c) := fun c hc8 hc0 => by
      have h := hwc (c / 80) (by rw [hlenE]; simp only [List.length_cons] at hc8; omega) (c % 80)
        (Nat.mod_lt _ (by omega)) (by omega)
      rwa [Runtime.ExtendDesugaredF.div_mod80] at h
    have hCl1 : ClaimsAt env m1 (vecPtr m1 (sclE top))
        ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)) := by
      refine claimsAt_move (hClM trivial) hwP (claimsR_imp (claimsR_of_at (hClM trivial))
        (claimsR_of_at (hClM trivial)) fun s l h _ b hb1 hb2 => hret1_14.getMem_below_next hnx (by omega)
          fun h' => by unfold Hdr InRange at h'; rw [fw (k := 152) (by omega) rfl] at h'; omega) hret1_14.1 ?_
      unfold Env.Live
      simp only [Layouts.StackClaim.byteSize, List.length_cons] at hPl ⊢
      have : (M.getMem (top + 18446744073709551480#64)).toNat ≤ (M.getMem (top + 18446744073709551464#64)).toNat :=
        hlc
      show (vecPtr m1 (top + 18446744073709551464#64)).toNat + _ ≤ _
      omega
    have hfr1' : (env.next M).toNat ≤ (vecPtr m1 (sclE top)).toNat := hfr1
    have hR3 : ClaimsR m1 (vecPtr m1 (sclE top))
        ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)) fun s l =>
          s + l ≤ (vecPtr m1 (sclE top)).toNat + 80 * (M.getMem (top + 18446744073709551480#64)).toNat ∨
            (vecPtr m1 (sclE top)).toNat + 80 * (M.getMem (top + 18446744073709551480#64)).toNat + 80 ≤ s :=
      claimsR_move (claimsR_imp (claimsR_of_at (hClM trivial)) (claimsR_of_at (hClM trivial))
        fun s l h _ => .inl (by omega)) hwP
    have hdN1 : (env.next N0).toNat ≤ (vecPtr m1 (sclE top)).toNat := by have := (hfN trivial).1; omega
    refine tail671E p i L hp g691 hlim hal (hW.after (hret1_17.trans hB.1.2.1) (by
        have := hB.1.1.1; have := hret1_14.1; omega)) (hC trivial) hG0 hf1 (hret1_17.trans hcM) hret1_15 hV1
      (fun j hj => hw1 j (by rw [hlenE]; exact hj)) ?_ (by have := hf0.1; have := hret1_14.1; omega) rfl h8 hTB1
      ⟨l, bc', a1, a2, a3, ?_, fun j hj => ?_, h161⟩ (hRun trivial) hGh (hT0 trivial) (hF0 trivial) (hGN trivial)
      ((hAgN trivial).trans hAgM) (fun b h1 h2 => (hab b h1 h2).trans (hFKN trivial b h1 h2))
      (by rw [k50, k60]; exact (hvo trivial).2.1) (by rw [k50]; exact (hvo trivial).2.2) hCl1 hlen1
      hR3 hdN1
    · show (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤ _
      rw [hc]; exact hcap1
    · unfold OodW at hO ⊢
      rw [hab _ (by rw [e60]; omega) (not_hdr h12 (.inl (by rw [e60]; omega)))]
      exact hO
    · refine weightOk_move (hsc j hj) fun c hc' hc8 => ?_
      simp only [Layouts.StackClaim.byteSize]
      rw [add_add, add_add]
      exact hwc j (by rw [hlenE]; exact hj) c hc' hc8

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s9E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s9E
