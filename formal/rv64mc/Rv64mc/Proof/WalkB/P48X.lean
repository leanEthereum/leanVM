/-
  Rv64mc.Proof.WalkB.P48X

  `walk`'s part `P48X` (pc 258 to `I138X` at pc 276, or pc 472) with no abort: `WalkT.p48s`'s run around
  `verify_bus_balance` (48), the call through three contracts combined (`both48`, by `HoldsT.and_post`): the no-abort
  one with the point's and totals' lengths (`H48X`), the claims fitting the layout (`H48C`) and the third total one
  (`BusBalT.specTC`, the claims fresh). At the call (`pre48B`) `BusBalB.PreB` comes from `I129B`: `WalkT.pre48`, the
  ground state and the stream from `TB`, the layout from `LayM` (`BuiltLayoutAt.bus`), the bytecode's positions from
  `BcB` at the callee's lower stack top (`posW_lower`), the heap holding `bbB` from `TB` within `k2`. After it
  (`post48X`), `sealed48`'s facts, and unless `Err`: `TB` within `k48`, the same Model layout kept, the result
  `BusX`, and `H5B` of the claims' buffer (`H5B.of_fresh`, the buffer at or above `NEXT` at the call by
  `ClaimsFresh`).

  ## Main definitions

  * `CallPost48X`

  ## Main results

  * `both48`, `posW_lower`, `pre48B`, `post48X`, `sealed48X`, `p48X`
-/

import Rv64mc.Proof.WalkB.S2
import Rv64mc.Proof.WalkB.DefsX
import Rv64mc.Proof.WalkB.KeepsNext
import Rv64mc.Proof.WalkT.P48s
import Rv64mc.Proof.Bus.BusBalT.TotalC
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Proof.WalkT (Inv Goes Ctx BaseM sp tr I129 X236 CallPre48 CallPost48 pre48 outs3 mem_call)
open Rv64mc.Proof.WalkB.S2H (tb_mk)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`verify_bus_balance`'s three contracts in one**, under its no-abort precondition. -/
theorem both48 {p : Lprog (Op Reg) Reg} {j n : Nat} (h48X : H48X env p j n) (h48C : H48C env p j n)
    (h48T : Bus.BusBalT.specTC env p j n) :
    HoldsT env p j n (Bus.BusBalB.PreB env)
      (fun r M r' M' => (((Bus.BusBalB.PostB env r M r' M' ∧ PostXX48 env r M M') ∧
        (env.next M').toNat ≤ (env.next M).toNat + Bus.BusBalB.bbB) ∧ Claims48 r M') ∧
        Bus.BusBalT.PostTC env r M r' M')
      Bus.BusBalT.Out := by
  have hT : HoldsT env p j n (Bus.BusBalT.PreTB env) (Bus.BusBalT.PostTC env) Bus.BusBalT.Out
      (Stop := AbortStop) := h48T
  have hC : HoldsT env p j n (Bus.BusBalB.PreB env) (fun r _ _ M' => Claims48 r M') Bus.BusBalT.Out := h48C
  have hX : HoldsT env p j n (Bus.BusBalB.PreB env)
      (fun r M r' M' => (Bus.BusBalB.PostB env r M r' M' ∧ PostXX48 env r M M') ∧
        (env.next M').toNat ≤ (env.next M).toNat + Bus.BusBalB.bbB) Bus.BusBalT.Out := h48X
  exact (hX.and_post (hC.mono_stop fun _ _ _ _ _ h => h.elim)).and_post (hT.pre_mono fun _ _ h => h.1)

/-- **`PosW` at a lower stack top.** -/
theorem posW_lower {M : MachineState} {top top' a : Word} {i n b : Nat}
    (h : Field.ESumBlocksB.PosW env M top a i n b) (ht : top'.toNat ≤ top.toNat) :
    Field.ESumBlocksB.PosW env M top' a i n b := fun j h1 h2 => by
  obtain ⟨hp, ho⟩ := h j h1 h2
  exact ⟨hp, fun e he => ⟨(ho e he).1.imp id fun h' => by omega, (ho e he).2⟩⟩

theorem k48_le : k2 + Bus.BusBalB.bbB ≤ wB := by
  show k2 + Bus.BusBalB.bbB ≤ k2 + Bus.BusBalB.bbB + cS3 + cS4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66
  omega

theorem fit48 {a n H : Nat} (h1 : a ≤ n + k2) (h2 : n + wB ≤ H) : a + Bus.BusBalB.bbB ≤ H := by
  have h3 := k48_le
  generalize k2 = x at *
  generalize Bus.BusBalB.bbB = y at *
  generalize wB = z at *
  omega

theorem nx48 {a b n : Nat} (h1 : b ≤ a + Bus.BusBalB.bbB) (h2 : a ≤ n + k2) : b ≤ n + k48 := by
  show b ≤ n + (k2 + Bus.BusBalB.bbB)
  generalize k2 = x at *
  generalize Bus.BusBalB.bbB = y at *
  omega

/-- **`verify_bus_balance`'s no-abort precondition at the call**, from `I129B` and its Model layout `l`. -/
theorem pre48B {ret top : Word} {regs R r : Reg → Word} {m M : MachineState} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hI : I129B env ret top regs m R M) (hBL : BuiltLayoutAt env M (lay top) l bc) (hOk : LayoutOkI l)
    (hRo : Bus.BusBalB.RowsOk l) (e2 : r .x2 = sp top) (e10 : r .x10 = slot top)
    (e11 : r .x11 = lay top) (e12 : r .x12 = tr top) : Bus.BusBalB.PreB env r M := by
  have hT := pre48 hlim htop hal hC hI.1 e2 e10 e11 e12
  obtain ⟨hI1, ⟨hg, hsp, hnk⟩, ⟨-, hpos⟩, -⟩ := hI
  obtain ⟨-, -, -, -, ⟨⟨lm, hLW⟩, -, -⟩, -, -⟩ := hI1
  have h144 : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have ebc : Bus.BusBalB.bcA r M = regs .x11 := by unfold Bus.BusBalB.bcA; rw [e11]; exact h144
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine ⟨hT, ⟨hT.2, ?_, ?_, ⟨l, bc, ?_, hOk, hRo⟩, ?_, ?_⟩⟩
  · rw [e12]; exact hg
  · rw [e12]; exact hsp
  · rw [e11]; exact hBL.bus
  · rw [ebc, e2]; exact posW_lower hpos (by omega)
  · exact fit48 hnk hCB.fit

/-- What `I138X` and `X236` need of the return: `CallPost48`, and unless `Err` `TB` within `k48`, the Model layout
    `l` kept, the result `BusX`, `H5B` of the claims' buffer. -/
@[irreducible] def CallPost48X (env : Env) (ret top : Word) (regs : Reg → Word) (m M1 : MachineState)
    (l : Model.LayoutRust) (bc : Model.BytecodeRust) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  CallPost48 env ret top regs m M1 r M r' M' ∧
    (M'.getMem (slot top) ≠ 18446744073709551615#64 →
      TB env top m k48 M' ∧ BuiltLayoutAt env M' (lay top) l bc ∧ BusX env M' (slot top) (lay top) l ∧
        H5B env top M' (M'.getMem (top + 18446744073709551056#64)) (M'.getMem (top + 18446744073709551064#64)))

/-- **`verify_bus_balance`'s three contracts at the one call**, from `I129B`'s memory `M1` and its Model layout `l`:
    `CallPre48` to `CallPost48X`. -/
theorem sealed48X {p : Lprog (Op Reg) Reg} {j need48 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust} (h48X : H48X env p j need48)
    (h48C : H48C env p j need48) (h48T : Bus.BusBalT.specTC env p j need48)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hI : I129B env ret top regs m R M1)
    (hBL : BuiltLayoutAt env M1 (lay top) l bc) (hOk : LayoutOkI l) (hRo : Bus.BusBalB.RowsOk l) :
    HoldsT env p j need48 (CallPre48 top M1) (CallPost48X env ret top regs m M1 l bc) Bus.BusBalT.Out := by
  refine Isa.TContract.mono (both48 h48X h48C h48T)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre48 at hcp
    obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
    subst eM
    exact pre48B hlim htop hal hC hCB hI hBL hOk hRo e2 e10 e11 e12
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre48 at hcp
    obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hf, hst, ⟨⟨⟨⟨⟨-, hPX⟩, hXX⟩, hnx⟩, hCl⟩, ⟨hT, hO, h328, hRes⟩, hCF⟩⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hf, hst, ?_⟩, hc⟩
    unfold Bus.BusBalB.PostX at hPX
    unfold PostXX48 at hXX
    unfold Claims48 at hCl
    rw [e12] at hT h328 hPX
    rw [e2, e12] at hO
    rw [e10] at hRes hCF hPX hXX hCl
    rw [e11] at hXX hCl
    obtain ⟨hI1, ⟨-, hsp, hnk⟩, -, -⟩ := hI
    obtain ⟨⟨-, -, hB, hpM⟩, -, -, -, hLS, -, -⟩ := hI1
    have hbc : M1.getMem (lay top + 144#64) = regs .x11 := hLS.1.choose_spec.2.2.2.2.2.2.1
    have hlay := env.layout
    have esl : (top + 18446744073709551056#64).toNat + 560 = top.toNat := by tn
    have etr : (tr top).toNat + 1112 = top.toNat := by tn
    have ea : (lay top).toNat = top.toNat - 752 := lay_toNat (by omega)
    have htl := top.isLt
    have ho : ∀ a, Bus.BusBalT.Out r M1 a → top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 440 < top.toNat ∧
        (a.toNat + 752 < top.toNat ∨ top.toNat ≤ a.toNat + 560) := fun a ha => by
      unfold Bus.BusBalT.Out InRange at ha
      rw [e10, e12] at ha
      simp only [Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at ha
      rcases ha with h | h | h
      · omega
      · omega
      · rw [h, toNat_add_ofNat (a := tr top) (k := 336) (by omega)]; omega
    have hout : ∀ a, Bus.BusBalT.Out r M1 a → top.toNat ≤ a.toNat + 1264 ∧ a.toNat + 104 < top.toNat :=
      fun a ha => by have := ho a ha; omega
    obtain ⟨hB', hA⟩ := BaseM.call hB hf hout hc hst hlim hT hO h328
    obtain ⟨-, -, hr⟩ := mem_call hB.1 hf hout hc hst hlim
    have hl : ∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat → M''.getMem b = M1.getMem b :=
      fun b h1 h2 => hr b (by omega) fun h => by have := ho b h; omega
    have hk : Keeps M1 M'' (lay top) 192 := fun b hb => by
      unfold InRange at hb; rw [ea] at hb; exact hl b (by omega) (by omega)
    have hpO : env.Owned M1 top (regs .x13) Layouts.Proof.byteSize :=
      ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
    have hnm : (env.next m).toNat ≤ (env.next M1).toNat := hB.1.1.1
    unfold CallPost48X CallPost48
    refine ⟨⟨hB', WalkT.OpeningsT.keep hpM hpO hA, hLS.keep hA (by omega) hl, hA.next, fun hne => ⟨hRes hne, M1,
      hB.1.1.1, hLS, hpM, hA, hl, ?_⟩⟩, fun hne => ?_⟩
    · have h := hCF hne
      simp only [vecCap_eq, vecPtr_eq, vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h
      exact h
    · have hb := hC.bc
      have hbo := hb.2.2.1.2
      simp only [Layouts.Bytecode.byteSize] at hbo
      have hbO := hb.2.2.1
      have hBL' : BuiltLayoutAt env M'' (lay top) l bc := by
        refine builtLayoutAt_keep hBL ⟨hA.next, hA.below⟩ (by rw [ea]; omega) hk ?_ ?_ ?_
        · show (M1.getMem (lay top + 144#64)).toNat % 8 = 0
          rw [hbc]; exact hb.2.1
        · show (M1.getMem (lay top + 144#64)).toNat + 64 < 2 ^ 64
          rw [hbc]; exact hbo
        · show Keeps M1 M'' (M1.getMem (lay top + 144#64)) 64
          rw [hbc]
          intro b hb'
          unfold InRange at hb'
          rcases hbO.1 with h | h
          · exact hA.below b (by simp only [Layouts.Bytecode.byteSize] at h; omega)
          · exact hA.above b (by omega)
      have hPX' := hPX hne
      have hXX' := hXX hne
      have hCl' := hCl hne
      have hq : (M''.getMem (top + 18446744073709551056#64)).toNat = 0 ∨
          (env.next M1).toNat ≤ (M''.getMem (top + 18446744073709551064#64)).toNat := by
        have h := hCF hne
        simp only [vecCap_eq, vecPtr_eq, vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h
        exact h.imp id fun h' => h'.1
      refine ⟨tb_mk hsp hA hB.2.2.2 hpO h328 hPX'.1 (nx48 hnx hnk), hBL',
        ⟨hPX'.2, hXX'.1 l bc hBL.bus, hXX'.2, hCl'⟩,
        H5B.of_fresh hC (by omega) hBL hOk hRo hbc hnm hA hk hq⟩

/-- **`P48X`**: `verify_bus_balance` with no abort, then `Ok` to `I138X` or the error stored into the result to
    `X236`. -/
theorem p48X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need48 : Nat} (hn : 1264 + need48 ≤ need) (h48X : H48X env p L.verifyBusBalance.idx need48)
    (h48C : H48C env p L.verifyBusBalance.idx need48)
    (h48T : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48) : P48X env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g138 : Goes env p i Q ret top rest regs m 276 I138X := houts (276, I138X) (by simp)
  have g236 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  obtain ⟨l, bc, hBL, hOk, hRo, h20⟩ := hI.1.2.2.2
  have hs := sealed48X h48X h48C h48T hlim htop hal hC hCB hI.1 hBL hOk hRo
  obtain ⟨⟨⟨⟨hR, h8, hB, -⟩, h22, h18a, h18b, -, -, hV⟩, -, -, -⟩, h19⟩ := hI
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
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
  clear hR h8 h19 hwS hV houts hB hBL hCB
  rv_introT hRR
  rv_symT hp stop [276, 472] with [hL, hlim] using [hs]
  · unfold CallPre48; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    unfold CallPost48X at hret1_16
    obtain ⟨hP48, hokX⟩ := hret1_16
    unfold CallPost48 at hP48
    obtain ⟨hB1, hP1, hLS1, hn1, hok⟩ := hP48
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g236 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
  · obtain ⟨hR1, hCF⟩ := hok hc
    obtain ⟨hTB1, hBL1, hBX, h5⟩ := hokX hc
    exact g138 _ _ ⟨⟨⟨⟨rfl, rfl, hB1, hP1⟩, h22, h18a trivial, h18b trivial, hLS1, (hV' trivial).mono hn1, rfl,
      rfl, rfl, hc, hR1⟩, hTB1, l, bc, hBL1, hOk trivial, hRo trivial, h20 trivial, hBX⟩, hCF, h5⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.p48X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.p48X
