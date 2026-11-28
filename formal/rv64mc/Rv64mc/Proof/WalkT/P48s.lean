/-
  Rv64mc.Proof.WalkT.P48s

  `walk`'s part `P48s` (`p48s`, template labels 129 to 137 and 232 to 235): from `I129a`, `verify_bus_balance` (48)
  into the callees' slot (`sp + 0x2c0`) from the `Layout` (`sp + 0x200`) and the transcript, then its result's first
  three words loaded and either `Ok` to `I138s` or the error stored into the result to `X236`. The call goes through
  `sealed48`, which restates 48's third contract `BusBalT.specTC` at this one site: its precondition `PreTB` from
  `I129` and the entry's `Ctx` (`pre48`; the result apart from the proof by the proof `Owned` at `top`, the bytecode
  apart from the slot and the transcript by `BcT`), its postcondition carried to `BaseM`, the openings, the `Layout`,
  the result's `BusResW` and `CF` (from `ClaimsFresh`, with 48's entry memory as `CF`'s `M0`).

  ## Main definitions

  * `CallPre48`, `CallPost48`

  ## Main results

  * `pre48`, `sealed48`, `p48s`
-/

import Rv64mc.Proof.WalkT.CutsA
import Rv64mc.Proof.WalkT.S1
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `verify_bus_balance`'s arguments at the one call, sealed: the stack pointer, the slot, the `Layout`, the
    transcript, the memory `M1`. -/
@[irreducible] def CallPre48 (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = top + 18446744073709550864#64 ∧
    r .x12 = tr top ∧ M' = M1

/-- What `I138s` and `X236` need of the return: `BaseM`, the openings, the `Layout`, `NEXT` no lower than at the
    call, and unless `Err` the result `BusResW` and the claims fresh (`CF`). -/
@[irreducible] def CallPost48 (env : Env) (ret top : Word) (regs : Reg → Word) (m M1 : MachineState)
    (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) : Prop :=
  BaseM env ret top regs m M' ∧ OpeningsT env M' (regs .x13) ∧ LayS env top regs M' ∧
    (env.next M1).toNat ≤ (env.next M').toNat ∧
    (M'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      BusResW env M' (top + 18446744073709551056#64) ∧ CF env top regs m M')

/-- **`verify_bus_balance`'s `PreTB` at the call**, from `I129` and the entry's `Ctx`. -/
theorem pre48 {ret top : Word} {regs R r : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I129 env ret top regs m R M) (e2 : r .x2 = sp top)
    (e10 : r .x10 = top + 18446744073709551056#64) (e11 : r .x11 = top + 18446744073709550864#64)
    (e12 : r .x12 = tr top) : Bus.BusBalT.PreTB env r M := by
  obtain ⟨⟨-, -, hB, -⟩, -, -, -, ⟨⟨lm, hLW⟩, -, -⟩, hbc, -⟩ := hI
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have esl : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have ela : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  obtain ⟨hbw, hba, hbo, hbv, hbb⟩ := hbc
  unfold InWin at hbw
  have hbo1 := hbo.1
  simp only [Layouts.Bytecode.byteSize] at hbw hbo1
  have h144 : M.getMem (top + 18446744073709550864#64 + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hP1 := hC.pO.1
  simp only [Layouts.Proof.byteSize] at hP1
  unfold Bus.BusBalT.PreTB Bus.BusBalT.BcApart
  rw [e2]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals
    (try rw [e10]); (try rw [e11]); (try rw [e12]); (try rw [h144])
  · exact hB.2.1
  · exact hB.2.2.1
  · rw [esp, etr]; omega
  · unfold InWin; rw [esl]; omega
  · rw [esl]; omega
  · rw [esp, esl]; omega
  · unfold Apart; simp only [Layouts.Transcript.byteSize]; rw [esl, etr]; omega
  · rw [hB.2.2.2]; unfold Apart; simp only [Layouts.Proof.byteSize]; rw [esl]; rcases hP1 with h | h <;> omega
  · unfold Apart; rw [esl, ela]; omega
  · unfold Apart; simp only [Layouts.Transcript.byteSize]; rw [ela, etr]; omega
  · refine ⟨.inr ⟨by rw [ela]; omega, by rw [ela]; omega⟩, by rw [ela]; omega, ⟨.inr (by rw [esp, ela]; omega),
      by rw [ela]; omega⟩, ⟨hLW.1.1, fun i hi => ?_⟩, ⟨hLW.2.1.1, hLW.2.1.2⟩, ⟨hLW.2.2.1.1, hLW.2.2.1.2⟩,
      ⟨hLW.2.2.2.1.1, hLW.2.2.2.1.2⟩, ?_⟩
    · rw [hLW.1.2.2.1] at hi
      exact (hLW.1.2.2.2 i (by simpa using hi)).1
    · rw [h144]
      refine ⟨?_, hba, ⟨?_, by have := hbo.2; simp only [Layouts.Bytecode.byteSize] at this; omega⟩, hbv, hbb⟩
      · unfold InWin
        rcases hbw with h | h
        · exact .inl ⟨h.1, by omega⟩
        · exact .inr ⟨h.1, by omega⟩
      · rcases hbo1 with h | h
        · exact .inl (by omega)
        · exact .inr (by rw [esp]; omega)
  · unfold Apart; rw [esl]; rcases hbo1 with h | h <;> omega
  · unfold Apart; simp only [Layouts.Transcript.byteSize]; rw [etr]; rcases hbo1 with h | h <;> omega

/-- **`verify_bus_balance`'s third contract at the one call**, from `I129`'s memory `M1`: `CallPre48` to
    `CallPost48`. -/
theorem sealed48 {p : Lprog (Op Reg) Reg} {j need48 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h48 : Bus.BusBalT.specTC env p j need48)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I129 env ret top regs m R M1) :
    HoldsT env p j need48 (CallPre48 top M1) (CallPost48 env ret top regs m M1) Bus.BusBalT.Out
      (Stop := AbortStop) := by
  refine Isa.TContract.mono h48 (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre48 at hcp
    obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
    subst eM
    exact pre48 hlim htop hal hC hI e2 e10 e11 e12
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre48 at hcp
    obtain ⟨e2, e10, -, e12, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hf, hst, hP⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hT, hO, h328, hRes⟩, hCF⟩ := hP
    rw [e12] at hT h328
    rw [e2, e12] at hO
    rw [e10] at hRes hCF
    obtain ⟨⟨-, -, hB, hpM⟩, -, -, -, hLS, -, -⟩ := hI
    have hlay := env.layout
    have esl : (top + 18446744073709551056#64).toNat + 560 = top.toNat := by tn
    have etr : (tr top).toNat + 1112 = top.toNat := by tn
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
    have hpO : env.Owned M1 top (regs .x13) Layouts.Proof.byteSize :=
      ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
    unfold CallPost48
    refine ⟨hB', OpeningsT.keep hpM hpO hA, hLS.keep hA (by omega) hl, hA.next, fun hne => ⟨hRes hne, M1,
      hB.1.1.1, hLS, hpM, hA, hl, ?_⟩⟩
    have h := hCF hne
    simp only [vecCap_eq, vecPtr_eq, vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h

/-- **`P48s`**: `verify_bus_balance`, then `Ok` to `I138s` or the error stored into the result to `X236`. -/
theorem p48s (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need48 : Nat} (hn : 1264 + need48 ≤ need)
    (h48 : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48) : P48s env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g138 : Goes env p i Q ret top rest regs m 276 I138s := houts (276, I138s) (by simp)
  have g236 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  have hs := sealed48 h48 hlim htop hal hC hI.1
  obtain ⟨⟨⟨hR, h8, hB, -⟩, h22, h18a, h18b, -, -, hV⟩, h19⟩ := hI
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
  have hV' := fun (_ : True) => hV
  clear hR h8 h19 hwS hV houts hB
  rv_introT hRR
  rv_symT hp stop [276, 472] with [hL, hlim] using [hs]
  · unfold CallPre48; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    unfold CallPost48 at hret1_16
    obtain ⟨hB1, hP1, hLS1, hn1, hok⟩ := hret1_16
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g236 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
  · obtain ⟨hR1, hCF⟩ := hok hc
    exact g138 _ _ ⟨⟨⟨rfl, rfl, hB1, hP1⟩, h22, h18a trivial, h18b trivial, hLS1, (hV' trivial).mono hn1, rfl,
      rfl, rfl, hc, hR1⟩, hCF⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.p48s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.p48s
