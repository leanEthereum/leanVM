/-
  Rv64mc.Proof.WalkC.S8

  `walk`'s combined part `S8` (template labels 661 to 664): from `I661E`, `extend_desugared` (64) of the stack claims
  (`sp + 0x458`) by the column claims' iterator (`sp + 0x2c0`), to `I665E`, functionally and with no abort.

  The call's contract (`sealedC`) is `WalkB.sealedB`'s no-abort one joined (`HoldsT.and_post`) with track P13a's
  `ExtendDesugaredF.FnTA` (finding F8: `extend_desugared`'s second functional contract) at the ghost layout and the
  column claims, its precondition `Fun` from `I661E` (`fun_at`), its postcondition the pushed elements after the ring
  claim (`PostV`) and their points apart from the returned buffer (`PostA`), sealed (`CallPostC`).

  After the call (`fin665E`), the call's frame writes of `walk`'s only the stack claims' header, so the memory agrees
  with `I661`'s on the heap below its `NEXT` and at or above `top` (`agree_frame`): the transcript, the ghosts and the
  ring claim's weight's buffers are kept; the ring claim's words are in place in the buffer, which may have moved
  (`claimsAt_move`), and the pushed claims follow it (`ExtendDesugaredF.claimsAt_append`). `X665` takes `I661`'s memory
  as `M0`: the ring claim's buffers lie below its `NEXT`, each pushed point apart from the returned buffer.

  ## Main definitions

  * `VS`, `CallPostC`

  ## Main results

  * `postV_at`, `postA_at`, `sealedC`, `fin665E`, `s8C`
-/

import Rv64mc.Proof.WalkC.S8Fun
import Rv64mc.Proof.Runtime.ExtendDesugaredFA
import Rv64mc.Proof.WalkC.S9
import Rv64mc.Proof.WalkB.S8
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr fw Hdr G Agree CallPre CallPost I661 preW_at)
open Rv64mc.Proof.WalkW (Gh GhOk FrF Rest RunEq kOpen stackClaims F665 slot sclA lay)
open Rv64mc.Proof.WalkB (I661B I665X ItFit CallPostB sealedB fin665B fin665X cS8 wB k7 k8 cS9 cP66)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0)
open Rv64mc.Proof.Runtime.ExtendDesugaredF (PostV PostA FnTA)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-! ## The call -/

/-- **The values at the return** from `M1`, the vector at `sclA`: the pushed elements after the entry's (`PostV`),
    their points apart from the returned buffer (`PostA`). -/
def VS (env : Env) (l : Model.LayoutRust) (cs : List ColumnClaim) (top : Word) (M1 M' : MachineState) : Prop :=
  PostV env l cs (fun _ => sclA top) M1 M' ∧ PostA l cs (fun _ => sclA top) M1 M'

/-- What `I665E` needs of `extend_desugared`'s return from `M1`: `CallPostB` and `VS`. -/
@[irreducible] def CallPostC (env : Env) (top : Word) (M1 : MachineState) (l : Model.LayoutRust)
    (cs : List ColumnClaim) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  CallPostB env top M1 regs m r' M' ∧ VS env l cs top M1 M'

theorem postV_at {l : Model.LayoutRust} {cs : List ColumnClaim} {r : Reg → Word} {a : Word} {m m' : MachineState}
    (h : PostV env l cs r m m') (e : r .x10 = a) : PostV env l cs (fun _ => a) m m' := by
  unfold PostV at h ⊢; rw [e] at h; exact h

theorem postA_at {l : Model.LayoutRust} {cs : List ColumnClaim} {r : Reg → Word} {a : Word} {m m' : MachineState}
    (h : PostA l cs r m m') (e : r .x10 = a) : PostA l cs (fun _ => a) m m' := by
  unfold PostA at h ⊢; rw [e] at h; exact h

/-- **`extend_desugared`'s combined contract at the one call**: `sealedB`'s and F8's at the layout `l` and the claims
    `cs`, whose `Fun` holds at `M1`: `CallPre` to `CallPostC`, writing only the stack claims' header. -/
theorem sealedC {p : Lprog (Op Reg) Reg} {j needE : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} {l : Model.LayoutRust} {cs : List ColumnClaim}
    (hext : HoldsT env p j needE (Runtime.ExtendDesugaredB.PreB env)
      (fun regs m r' m' => Runtime.ExtendDesugaredB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.ExtendDesugaredB.edBudget regs m)
      Runtime.ExtendDesugaredT.Out)
    (hF8 : FnTA env p j needE)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hI : I661 env ret top regs m R M1) (hIt : ItFit top M1)
    (hAw : Runtime.ExtendDesugaredT.Away M1 (sclA top) (M1.getMem (lay top + 104#64))
      (24 * (M1.getMem (lay top + 112#64)).toNat))
    (hfit : (env.next M1).toNat + cS8 ≤ env.heapEnd.toNat)
    (hFun : ∀ r : Reg → Word, r .x10 = sclA top → r .x11 = slot top →
      Runtime.ExtendDesugaredF.Fun env l cs r M1) :
    HoldsT env p j needE (CallPre top M1) (CallPostC env top M1 l cs) (fun _ _ b => Hdr top b) := by
  have hB := sealedB hext hlim htop hal hI hIt hAw hfit
  have hF : HoldsT env p j needE (CallPre top M1) (fun _ _ _ M' => VS env l cs top M1 M')
      Runtime.ExtendDesugaredT.Out AbortStop := by
    refine Isa.TContract.mono (hF8 l cs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
    · unfold CallPre at hcp
      obtain ⟨e2, e10, e11, eM⟩ := hcp
      subst eM
      exact ⟨preW_at hlim htop hal hI e2 e10 e11, hFun r e10 e11⟩
    · obtain ⟨⟨-, -, -, -, hcp, -⟩, -⟩ := hp
      unfold CallPre at hcp
      obtain ⟨-, e10, -, eM⟩ := hcp
      subst eM
      obtain ⟨⟨hab, hfr, hst, -, hV, hA⟩, hc⟩ := hq
      exact ⟨⟨hab, hfr, hst, postV_at hV e10, postA_at hA e10⟩, hc⟩
  refine Isa.TContract.mono (hB.and_post hF) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨hab, hfr, hst, hP, hV⟩, hc⟩ => ⟨⟨hab, hfr, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  unfold CallPostC
  exact ⟨hP, hV⟩

/-! ## After the call -/

/-- **`F665` and `X665` after the call** from `I661B`'s memory `M` with `F661E`'s facts, `M` as `X665`'s `M0`. -/
theorem fin665E {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top : Word}
    {regs R : Reg → Word} {m M X : MachineState} {g : Gh} {q : Model.PlacementRust} {rw : Model.RingWeightRust}
    {rt : E} {cl : List ColumnClaim} {s : Model.SummaryRust} {tk : Model.TState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hC : Ctx env top regs m)
    (hI : I661B env ret top regs m R M)
    (hRest : Rest env bc pi pf top M
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) tk)
    (hGh : GhOk bc g) (hF : FrF env bc top M g)
    (hR1 : ClaimsAt env M (vecPtr M (sclA top)) [(.placedRing q rw, rt)])
    (hf : env.Frame (sp top) (Hdr top) M X) (hV : VecT env X (sclA top) 80)
    (hroom : (vecLen X (sclA top)).toNat < (vecCap X (sclA top)).toNat →
      (env.next M).toNat ≤ (vecPtr X (sclA top)).toNat)
    (hVS : VS env g.layout cl top M X) :
    F665 env bc pi pf top X ∧ X665 env bc pi pf ret top regs m X := by
  have hlay := env.layout
  have h12 : 1264 ≤ top.toNat := by omega
  have hG : G env ret top regs m M := ⟨hI.1.1.2.2.1, hI.1.1.2.2.2, hI.1.2.1, hI.1.2.2.1⟩
  have hB0 := hG.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB0.1.1.2.1
  have hnm0 : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
  have hlen1 : vecLen M (sclA top) = 1#64 := hI.1.2.2.2.1.2.2.1
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have hAg : Agree env top M X := agree_frame hlim hf hnx
  have hFK : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M.getMem b :=
    fun b h1 h2 => hf.getMem_above (by rw [esp]; omega) (by rw [esp]; exact h1) h2
  have notH : ∀ b : Word, b.toNat < top.toNat - 152 ∨ top.toNat - 128 ≤ b.toNat → ¬ Hdr top b :=
    fun b hb h => by unfold Hdr InRange at h; rw [fw (k := 152) (by omega) rfl] at h; omega
  -- the ghosts and the transcript
  obtain ⟨lm, hLW⟩ := hG.2.2.1.1
  have hbc : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hb := hC.bc
  have hF' : FrF env bc top X g :=
    frF_keepE hF hAg (fun b hb => hFK b (by unfold FrWE at hb; omega) (notH b (by unfold FrWE at hb; omega)))
      h12 (by omega) hbc hb.2.1 (owned_mono hb.2.2.1 hnm0)
  have hT' : TranscriptAt env X (tr top) tk :=
    WalkW.S2P.trAt_keep hRest.2 hAg (fun b h1 h2 => hFK b (by omega) (notH b (.inl (by omega)))) h12 hB0.2.2.2
      (owned_mono hC.pO hnm0)
  -- the claims
  obtain ⟨⟨hlenV, hwV, hCV⟩, hPA⟩ := hVS
  unfold PostA at hPA
  have e1 : (1#64 : Word).toNat = 1 := rfl
  simp only [hlen1, e1] at hlenV hwV hCV hPA
  set P := cl.filterMap (Model.onStackRust g.layout) with hP
  have hnX := (env.next X).isLt
  have hbl := Runtime.ExtendDesugaredF.buf_live hV (by omega)
  have hw : ∀ c, c < 80 * [((Model.StackWeightRust.placedRing q rw), rt)].length → c % 8 = 0 →
      X.getMem (vecPtr X (sclA top) + BitVec.ofNat 64 c) = M.getMem (vecPtr M (sclA top) + BitVec.ofNat 64 c) :=
    fun c hc h8 => hwV c (by simpa using hc) h8
  have hL0 := claimsR_of_at hR1
  have hRing : ClaimsAt env X (vecPtr X (sclA top)) [(.placedRing q rw, rt)] := by
    refine claimsAt_move hR1 hw (claimsR_imp hL0 hL0 fun s n h _ b h1 h2 => hAg.below b (by omega)) hAg.next ?_
    unfold Env.Live; simp only [Layouts.StackClaim.byteSize, List.length_singleton]; omega
  have hAll : ClaimsAt env X (vecPtr X (sclA top)) ((.placedRing q rw, rt) :: P) :=
    Runtime.ExtendDesugaredF.claimsAt_append (P0 := [(.placedRing q rw, rt)]) hRing (by simpa using hCV)
  have hlen' : (vecLen X (sclA top)).toNat = 1 + P.length := hlenV
  have hR0 := claimsR_move hL0 hw
  refine ⟨⟨g, q, rw, rt, cl, s, tk, ⟨hRest.1, hT'⟩, hGh, hF', hAll, hlen'⟩,
    g, q, rw, rt, cl, s, tk, M, hRest.1, hGh, hRest.2, hF, hG, hf, hroom, hAll, hlen', fun k hk => ?_⟩
  revert hk
  rw [← hP]
  intro hk
  cases k with
  | zero => exact wR_imp (hR0 0 (by simp)) (hR0 0 (by simp)) fun s n h _ => .inl h
  | succ k =>
    have hk' : k < P.length := by simp only [List.length_cons] at hk; omega
    simp only [List.getElem_cons_succ]
    obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 (List.getElem_mem hk')
    unfold Model.onStackRust at hc
    obtain ⟨pl, -, hpe⟩ := Option.map_eq_some_iff.1 hc
    have hx : P[k].1 = .eq (pl.stackPoint c.point g.layout.stackLog) := (congrArg Prod.fst hpe).symm
    have ha := hPA k hk' _ hx
    have en : Layouts.StackClaim.byteSize * (k + 1) + Layouts.StackClaim.f0 =
        80 * 1 + (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0) := by
      simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f0]; omega
    have ea : vecPtr X (sclA top) + BitVec.ofNat 64 (Layouts.StackClaim.byteSize * (k + 1) +
        Layouts.StackClaim.f0) = vecPtr X (sclA top) + BitVec.ofNat 64 (80 * 1) +
          BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0) := by
      rw [add_add, en]
    rw [hx]
    simp only [WR]
    rw [ea]
    exact .inr ha

/-! ## The part -/

/-- **`S8` combined**: `extend_desugared` of the stack claims functionally and with no abort, from `I661E` to
    `I665E`, over `extend_desugared`'s no-abort contract (`BoolB3b2.extendStackWeightsW`'s statement) and F8. -/
theorem s8C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 1264 + needE ≤ need)
    (hext : HoldsT env p L.extendDesugaredFilterMapH564fde45.idx needE (Runtime.ExtendDesugaredB.PreB env)
      (fun regs m r' m' => Runtime.ExtendDesugaredB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.ExtendDesugaredB.edBudget regs m)
      Runtime.ExtendDesugaredT.Out)
    (hF8 : FnTA env p L.extendDesugaredFilterMapH564fde45.idx needE) :
    PartC env p i need 1322 I661E [(1330, I665E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB _ _ houts R M hI
  have g665 : Goes env p i Q ret top rest regs m 1330 (I665E bc pi pf) := houts (1330, I665E) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  obtain ⟨hIB, g, q, rw, rt, cl, s, tk, hRest, hGh, hF, hR1, n, hCC, hend, hAwP⟩ := hI
  have hfit : (env.next M).toNat + cS8 ≤ env.heapEnd.toNat := by
    have h1 := hIB.2.1.2.2
    have h2 := hCB.fit
    have ew : wB = k7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at h2
    linarith
  obtain ⟨l', bc', hBL', hOk', -, -, hIt, -, hAw⟩ := hIB.2.2
  obtain ⟨-, -, -, -, -, -, h72, -⟩ := hIB.1.2.2.2.2
  have hlen1 : vecLen M (sclA top) = 1#64 := hIB.1.2.2.2.1.2.2.1
  have hs := sealedC (l := g.layout) (cs := cl) hext hF8 hlim htop hal hIB.1 hIt hAw hfit fun r e10 e11 =>
    fun_at e10 e11 hF hGh hCC hend hAwP h72 ⟨l', bc', hBL', hOk'⟩ hIt hAw hlen1
  have hG : G env ret top regs m M := ⟨hIB.1.1.2.2.1, hIB.1.1.2.2.2, hIB.1.2.1, hIB.1.2.2.1⟩
  have hFn := fun (_ : True) => And.intro hRest (And.intro hGh (And.intro hF hR1))
  have hIB' := hIB
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -⟩, -⟩ := hIB
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  replace hG := fun (_ : True) => hG
  replace hC := fun (_ : True) => hC
  replace hIB' := fun (_ : True) => hIB'
  clear hR houts hB hfit hCB hIt hAw hRest hGh hF hR1 hCC hend hAwP hBL' hOk' h72 hlen1
  rv_introT hR'
  rv_symT hp stop [1330] with [hL, hlim] using [hs]
  · unfold CallPre; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hG1 := G.keep hlim (hC trivial) (hG trivial) hret1_14 hret1_17 hret1_15
    unfold CallPostC at hret1_16
    obtain ⟨hPB, hVS⟩ := hret1_16
    have hfin := (fin665B hlim (hC trivial) (hIB' trivial) hret1_14 hPB).1
    have hlay := fin665X hlim (hIB' trivial) hret1_14 hPB
    have hPB' := hPB
    unfold CallPostB CallPost at hPB'
    obtain ⟨⟨hV', hfr', hel⟩, -⟩ := hPB'
    obtain ⟨hRest, hGh, hF, hR1⟩ := hFn trivial
    have hE := fin665E hlim hal (hC trivial) (hIB' trivial) hRest hGh hF hR1 hret1_14 hV' hfr' hVS
    obtain ⟨hB1, hP1, hL1, hW31⟩ := hG1
    exact g665 _ _
      ⟨⟨⟨⟨⟨rfl, h8, hB1, hP1⟩, hL1, hW31, hV', WalkT.scl_of hV' hel, M, hG trivial, hret1_14, hfr'⟩, hfin,
        M, hG trivial, hret1_14, hfr', hlay⟩, hE.1⟩, hE.2⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s8C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s8C
