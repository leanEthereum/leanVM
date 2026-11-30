/-
  Rv64mc.Proof.WalkC.P48

  `walk`'s combined part `P48C` (template labels 129 to 137 and 232 to 235, pc 258 from `I129C` to `I138C` at pc 276
  or `X236C` at pc 472): one run of `WalkB.p48Y`'s code carrying `WalkW.p48W`'s functional facts. At the one call
  (`sealed48C`) `verify_bus_balance` (48) runs under three of its contracts, joined by `HoldsT.and_post`: `p48Y`'s
  (`WalkB.sealed48Y`, its no-abort one with the heap use, read off `BusP8P10a.verifyBusBalanceWS`'s `PostBS`, and its
  third total one `specTC`), `p48W`'s functional one (`WalkW.sealed48W`, `BusBalW.FnTB`), and `PostBS`'s `PostS`, the
  result's claims' points apart from their buffer, which `I138C` carries. The part ends at the strengthened
  `I138D` (`p48D`): the third total contract's `ClaimsFresh` puts the claims' buffer at or above `NEXT` at the call,
  so the `Layout` built before is kept by every memory `RelB` to the return (`lk_of_fresh`) and the out-of-domain
  point's buffer ends below it (`LKO`); `p48C` follows.

  ## Main definitions

  * `WS48`, `Post48C`, `P48D`

  ## Main results

  * `sealed48C`, `lk_of_fresh`, `p48D`, `p48C`
-/

import Rv64mc.Proof.WalkC.S3Defs
import Rv64mc.Proof.WalkB.P48Y
import Rv64mc.Proof.WalkW.P48

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI BusColsOk)
open Rv64mc.Proof.WalkT (Inv Goes Ctx BaseM sp tr I129 X236 CallPre48 outs3)
open Rv64mc.Proof.WalkW (kBus RunEq Post48W BF)
open Rv64mc.Proof.WalkB (CtxB I129B CallPost48X WC48 lay)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `verify_bus_balance` with no abort, its claims apart from their buffer, and its heap use
    (`BusP8P10a.verifyBusBalanceWS`). -/
abbrev WS48 (env : Env) (p : Lprog (Op Reg) Reg) (j n : Nat) : Prop :=
  HoldsT env p j n (Bus.BusBalB.PreB env)
    (fun regs m r' m' => Bus.BusBalBS.PostBS env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Bus.BusBalB.bbB)
    Bus.BusBalT.Out

/-- What `I138C` and `X236C` need of the return: `p48Y`'s `CallPost48X`, `p48W`'s `Post48W`, and unless `Err` the
    result's claims' points apart from their buffer, and the claims' buffer empty or at or above `NEXT` at the call
    (`ClaimsFresh`). -/
@[irreducible] def Post48C (env : Env) (ret top : Word) (regs : Reg → Word) (m M1 : MachineState)
    (l' l : Model.LayoutRust) (bc' bc : Model.BytecodeRust) (t : Model.TState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  ((CallPost48X env ret top regs m M1 l' bc' r M r' M' ∧ Post48W env ret top regs m M1 l bc t r M r' M') ∧
    (M'.getMem (WalkW.slot top) ≠ 18446744073709551615#64 →
      Bus.BusBalBS.SepAt M' (WalkW.slot top) (vecLen M' (WalkW.slot top)).toNat)) ∧
    (M'.getMem (WalkW.slot top) ≠ 18446744073709551615#64 → (M'.getMem (WalkW.slot top)).toNat = 0 ∨
      (env.next M1).toNat ≤ (M'.getMem (top + 18446744073709551064#64)).toNat)

/-- **`verify_bus_balance`'s contracts at the one call**, from `I129Y`'s memory `M1`, its Model layout `l'` (of
    bytecode `bc'`) and `F129`'s layout `l` and transcript `t`: `CallPre48` to `Post48C`. -/
theorem sealed48C {p : Lprog (Op Reg) Reg} {j need48 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} {l' l : Model.LayoutRust} {bc' bc : Model.BytecodeRust} {t : Model.TState}
    (h48S : WS48 env p j need48) (h48T : Bus.BusBalT.specTC env p j need48) (h48F : Bus.BusBalW.FnTB env p j need48)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hI : I129B env ret top regs m R M1)
    (hBL' : BuiltLayoutAt env M1 (lay top) l' bc') (hOk : LayoutOkI l') (hRo : Bus.BusBalB.RowsOk l')
    (hBC : BusColsOk l') (hBL : BuiltLayoutAt env M1 (lay top) l bc) (hTA : TranscriptAt env M1 (tr top) t)
    (hF : WalkW.CtxF bc)
    (hX : Bus.BusBalW.IdxBound l.push ∧ Bus.BusBalW.IdxBound l.pull ∧ Bus.BusBalW.IdxBound l.count) :
    HoldsT env p j need48 (CallPre48 top M1) (Post48C env ret top regs m M1 l' l bc' bc t) Bus.BusBalT.Out := by
  have hC48 : WC48 env p j need48 := Isa.TContract.mono h48S (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨hBC, _⟩, hw⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, ⟨hBC, hw⟩⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  have hY := WalkB.sealed48Y hC48 h48T hlim htop hal hC hCB hI hBL' hOk hRo hBC
  have hW := WalkW.sealed48W h48F hlim htop hal hC hI.1 hBL hTA hF hX
  have hS : HoldsT env p j need48 (CallPre48 top M1)
      (fun _ _ _ M' => M'.getMem (WalkW.slot top) ≠ 18446744073709551615#64 →
        Bus.BusBalBS.SepAt M' (WalkW.slot top) (vecLen M' (WalkW.slot top)).toNat) Bus.BusBalT.Out := by
    refine Isa.TContract.mono h48S (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
    · unfold CallPre48 at hcp
      obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
      subst eM
      exact WalkB.pre48B hlim htop hal hC hCB hI hBL' hOk hRo e2 e10 e11 e12
    · obtain ⟨⟨⟨-, -⟩, -, -, -, hcp, -⟩, -⟩ := hp
      unfold CallPre48 at hcp
      obtain ⟨-, e10, -, -, -⟩ := hcp
      obtain ⟨⟨hab, hf, hst, ⟨⟨-, hPS⟩, -⟩⟩, hc⟩ := hq
      refine ⟨⟨hab, hf, hst, ?_⟩, hc⟩
      unfold Bus.BusBalBS.PostS at hPS
      rw [e10] at hPS
      exact hPS
  have hT : HoldsT env p j need48 (CallPre48 top M1)
      (fun _ _ _ M' => M'.getMem (WalkW.slot top) ≠ 18446744073709551615#64 →
        (M'.getMem (WalkW.slot top)).toNat = 0 ∨
          (env.next M1).toNat ≤ (M'.getMem (top + 18446744073709551064#64)).toNat) Bus.BusBalT.Out
      (Stop := AbortStop) := by
    refine Isa.TContract.mono h48T (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
    · unfold CallPre48 at hcp
      obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
      subst eM
      exact (WalkB.pre48B hlim htop hal hC hCB hI hBL' hOk hRo e2 e10 e11 e12).1
    · obtain ⟨⟨⟨-, -⟩, -, -, -, hcp, -⟩, -⟩ := hp
      unfold CallPre48 at hcp
      obtain ⟨-, e10, -, -, eM⟩ := hcp
      subst eM
      obtain ⟨⟨hab, hf, hst, ⟨-, hCF⟩⟩, hc⟩ := hq
      refine ⟨⟨hab, hf, hst, fun hne => ?_⟩, hc⟩
      unfold Bus.BusBalT.ClaimsFresh at hCF
      rw [e10] at hCF
      have ec : vecCap M'' (WalkW.slot top) = M''.getMem (WalkW.slot top) := by
        simp only [vecCap, Layouts.Vec.cap, WalkW.slot, BitVec.add_zero]
      have ep : vecPtr M'' (WalkW.slot top) = M''.getMem (top + 18446744073709551064#64) := by
        simp only [vecPtr, Layouts.Vec.ptr, WalkW.slot, BitVec.add_assoc]; rfl
      rw [ec, ep] at hCF
      exact (hCF hne).imp id fun h => h.1
  have h := ((hY.and_post hW).and_post (hS.mono_stop fun _ _ _ _ _ h => h.elim)).and_post hT
  exact Isa.TContract.mono h (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold Post48C; exact hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)

/-- **The `Layout` built before the claims' buffer is kept** by every memory `RelB` to a later one: the buffer empty
    or at or above `NEXT` at `M1`, where the `Layout` is `l` (`WalkB.H5B.of_fresh`'s argument for any layout). -/
theorem lk_of_fresh {top : Word} {regs : Reg → Word} {m M1 M : MachineState} {c q : Word} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hC : Ctx env top regs m) (hlim : 1264 ≤ top.toNat)
    (hB : BuiltLayoutAt env M1 (lay top) l bc) (hbc : M1.getMem (lay top + 144#64) = regs .x11)
    (hnm : (env.next m).toNat ≤ (env.next M1).toNat) (hA : WalkT.Agree env top M1 M) (hk : Keeps M1 M (lay top) 192)
    (hq : c.toNat = 0 ∨ (env.next M1).toNat ≤ q.toNat) :
    ∀ X, WalkB.RelB env top M X c q → BuiltLayoutAt env X (lay top) l bc := by
  have ea := WalkB.lay_toNat hlim
  have hb := hC.bc
  have hbo := hb.2.2.1.2
  simp only [Layouts.Bytecode.byteSize] at hbo
  have hbO := hb.2.2.1
  intro X ⟨x1, x2, x3, x4⟩
  have hK : HeapKept env M1 X := ⟨hA.next.trans x1, fun b hb' =>
    (x2 b (by have := hA.next; omega) (by rcases hq with h | h <;> omega)).trans (hA.below b hb')⟩
  have hab : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M1.getMem b := fun b hb' =>
    (x3 b hb').trans (hA.above b hb')
  refine WalkB.builtLayoutAt_keep hB hK (by rw [ea]; omega) (hk.trans x4) ?_ ?_ ?_
  · show (M1.getMem (lay top + 144#64)).toNat % 8 = 0
    rw [hbc]; exact hb.2.1
  · show (M1.getMem (lay top + 144#64)).toNat + 64 < 2 ^ 64
    rw [hbc]; exact hbo
  · show Keeps M1 X (M1.getMem (lay top + 144#64)) 64
    rw [hbc]
    intro b hb'
    unfold InRange at hb'
    rcases hbO.1 with h | h
    · exact hK.2 b (by simp only [Layouts.Bytecode.byteSize] at h; omega)
    · exact hab b (by omega)

/-- `P48D`: `P48C` to the strengthened `I138D`. -/
def P48D (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 258 I129C [(276, I138D), (472, X236C)]

/-- **`P48C`**: `verify_bus_balance` with no abort, functionally, from `I129C`; then `Ok` to `I138C` (with the
    claims' points apart from their buffer) or the error stored into the result to `X236C`. -/
theorem p48D (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need48 : Nat} (hn : 1264 + need48 ≤ need) (h48S : WS48 env p L.verifyBusBalance.idx need48)
    (h48T : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48)
    (h48F : Bus.BusBalW.FnTB env p L.verifyBusBalance.idx need48) : P48D env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB _ hCF houts R M hI
  have g138 : Goes env p i Q ret top rest regs m 276 (I138D bc pi pf) := houts (276, I138D) (by simp)
  have g236 : Goes env p i Q ret top rest regs m 472 (X236C bc pi pf) := houts (472, X236C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  obtain ⟨hIY, g, tk, ⟨hRun, hTA⟩, hGh, hBL, hD, h18', hES, h27, h25⟩ := hI
  unfold kBus at hRun
  obtain ⟨l', bc', hBL', hOk, hRo, h20, hBC⟩ := hIY.2.2.2.1
  have hs := sealed48C h48S h48T h48F hlim htop hal hC hCB
    ⟨hIY.1, hIY.2.1, hIY.2.2.1, WalkB.S2H.layM_imp hIY.2.2.2.1 fun _ _ _ _ h => h.1⟩ hBL' hOk hRo hBC hBL hTA hCF
    (WalkW.idxBound_of_built hGh.1.choose_spec)
  obtain ⟨⟨⟨hR, h8, hB, -⟩, h22, h18a, h18b, hLS0, hbc0, hV⟩, -, -, -, h19⟩ := hIY
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm0 : True → (env.next m).toNat ≤ (env.next M).toNat := fun _ => hB.1.1.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = 18446744073709551615#64 :=
    ⟨hR, h8, h19⟩
  have hwS := hC.wS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  replace h18a := fun (_ : True) => h18a
  replace h18b := fun (_ : True) => h18b
  replace h20 := fun (_ : True) => h20
  replace hOk := fun (_ : True) => hOk
  replace hRo := fun (_ : True) => hRo
  have hV' := fun (_ : True) => hV
  have hF := PLift.up (And.intro hRun (And.intro hGh (And.intro hBL (And.intro hD (And.intro h18'
    (And.intro hES (And.intro h27 (And.intro h25 (And.intro hLS0 hbc0)))))))))
  clear hR h8 h19 hwS hV houts hB hRun hGh hBL hD h18' hES h27 h25 hTA hLS0 hbc0 hBC hBL' hCB
  rv_introT hRR
  rv_symT hp stop [276, 472] with [hL, hlim] using [hs]
  · unfold CallPre48; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    unfold Post48C at hret1_16
    obtain ⟨⟨⟨hPX, hPW⟩, hSep⟩, hFr⟩ := hret1_16
    unfold CallPost48X at hPX
    obtain ⟨hP48, hokX⟩ := hPX
    unfold WalkT.CallPost48 at hP48
    obtain ⟨hB1, hP1, hLS1, hn1, hok⟩ := hP48
    unfold Post48W at hPW
    obtain ⟨-, -, -, hA1, hK1, hK2, -, hBF⟩ := hPW
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    obtain ⟨hRun, hGh, hBL, hD, h18', hES, h27, h25, hLS0, hbc0⟩ := hF.down
  · have hnone : (Model.verifyBusBalanceRust g.layout bc).run tk = none := by
      cases hr : (Model.verifyBusBalanceRust g.layout bc).run tk with
      | none => rfl
      | some q =>
        obtain ⟨bus, t'⟩ := q
        unfold BF at hBF
        rw [hr] at hBF
        have h1 := hBF.1.1
        simp only [Layouts.ResultBusResult.tagOffset, Layouts.ResultBusResult.Err.tag, BitVec.add_zero] at h1
        exact absurd hc h1
    obtain ⟨lm, hl⟩ := hLS1.1
    exact g236 _ _ ⟨⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩,
      WalkW.S2P.retW_err3 (RunEq.bind_none hRun hnone)⟩
  · obtain ⟨hR1, hCF1⟩ := hok hc
    obtain ⟨hTB1, hBL1, hBX, h5⟩ := hokX hc
    cases hr : (Model.verifyBusBalanceRust g.layout bc).run tk with
    | none =>
      unfold BF at hBF
      rw [hr] at hBF
      exact absurd hBF hc
    | some q =>
      obtain ⟨bus, t'⟩ := q
      unfold BF at hBF
      rw [hr] at hBF
      obtain ⟨hRB, hT1⟩ := hBF
      obtain ⟨lm0, hLW0⟩ := hLS0.1
      have hH : HeapKept env M m1 := ⟨hA1.next, hA1.below⟩
      obtain ⟨⟨hlen, hel⟩, hlv⟩ := hES
      have hlv' : env.Live M (R .x21) (Layouts.E.byteSize * (g.oodPoint.map Model.limbs).length) := by
        rw [List.length_map]; exact hlv
      have hk : Keeps M m1 (lay top) 192 := fun b hb => by
        unfold InRange at hb
        rw [WalkB.lay_toNat (by omega)] at hb
        exact hK1 b (by omega) (by omega)
      have hq := hFr hc
      have hLK := lk_of_fresh hC (by omega) hBL hLW0.2.2.2.2.2.2.1 (hnm0 trivial) hA1 hk hq
      have hOA : (m1.getMem (WalkW.slot top)).toNat = 0 ∨
          (R .x21).toNat + 16 * g.oodPoint.length ≤ (m1.getMem (top + 18446744073709551064#64)).toNat := by
        unfold Env.Live at hlv
        simp only [Layouts.E.byteSize] at hlv
        rcases hq with h | h
        · exact .inl h
        · exact .inr (by omega)
      exact g138 _ _ ⟨⟨⟨⟨⟨rfl, rfl, hB1, hP1⟩, h22, h18a trivial, h18b trivial, hLS1, (hV' trivial).mono hn1, rfl,
        rfl, rfl, hc, hR1⟩, hTB1, l', bc', hBL1, hOk trivial, hRo trivial, h20 trivial, hBX⟩, hCF1, h5⟩,
        ⟨g, bus, t', ⟨⟨RunEq.bind_some hRun hr, hT1⟩, hGh,
          ⟨WalkW.S2P.lay_keep hBL hA1 hK1 (by omega) hbc0 hLW0.2.2.2.2.2.2.1, WalkW.S2P.root_keep hD hK2 (by omega) hal,
            h18', ⟨⟨hlen, keepEList hH hel hlv'⟩, hH.live hlv⟩, h27, h25⟩, ⟨tk, t', hr⟩, hRB⟩, hLK, hOA⟩, hSep hc⟩

/-- **`P48C`** from `p48D`: `I138D` gives `I138C`. -/
theorem p48C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need48 : Nat} (hn : 1264 + need48 ≤ need) (h48S : WS48 env p L.verifyBusBalance.idx need48)
    (h48T : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48)
    (h48F : Bus.BusBalW.FnTB env p L.verifyBusBalance.idx need48) : P48C env p i need :=
  fun bc pi pf _ _ _ _ _ _ hstk hal hW h2 hC hCB hA hF houts =>
    p48D p i L hp hL hn h48S h48T h48F bc pi pf hstk hal hW h2 hC hCB hA hF fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact fun R M h => houts (276, I138C) (by simp) R M h.toC
      · exact houts (472, X236C) (by simp)

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.p48D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.p48D

/-- info: 'Rv64mc.Proof.WalkC.p48C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.p48C
