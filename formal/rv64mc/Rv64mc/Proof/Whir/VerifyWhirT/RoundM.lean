/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundM

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>`, fourth part (template steps 164 to 212,
  program counters 328 to 426): two `Sponge::sample`s and four `E::mul`s, with three scratch spills between them,
  keeping `SM` (`sm_sample`, `sm_none`, `sm_slot`).

  ## Main results

  * `sm_slot`, `sm_none`, `sm_sample`, `mul_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundS
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Field.EMulT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`SM` across a store** into the scratch words `[top - 440, top - 416)`. -/
theorem sm_slot {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState} {lv r : Nat}
    (h : SM env ret top regs m lv r M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlo : top.toNat - 440 ≤ a.toNat) (hhi : a.toNat + 424 ≤ top.toNat) :
    SM env ret top regs m lv r (M.setMem a v) := by
  have hlay := env.layout
  have hLv := h.2.2.2.2.2.2
  obtain ⟨b1, n1⟩ := base_slot hLv.base hO0 hlim hnx ((Nat.sub_le_sub_left (by decide) _).trans hlo) (by omega)
    (a := a) (v := v)
  have hlt : a.toNat < top.toNat - 416 := Nat.lt_sub_of_add_lt (by omega)
  refine sm_keep h b1 (by rw [n1]) (by omega) (fun b h1 h2 h3 => MachineState.getMem_setMem_ne
    (Tactic.ne_of_toNat fun e => h3 ⟨e ▸ hlo, e ▸ hlt⟩)) (fun b h1 h2 => MachineState.getMem_setMem_ne
    (Tactic.ne_of_toNat ?_))
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  have hnM := hLv.base.1.1.2.1
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb; omega

/-- **`SM` across a call writing nothing** from `sp`. -/
theorem sm_none {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    (h : SM env ret top regs m lv r M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (htr : top.toNat ≤ (regs .x10).toNat)
    (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → X.getMem a = M.getMem a) :
    SM env ret top regs m lv r X := by
  have hT := tr_frame h.2.2.2.2.2.2.base hO0 (by tn) (by omega) hf fun _ h => h.elim
  exact sm_call h hO0 hlim htr hro hf hc hs (fun _ h => h.elim) (fun a ha _ => hk a ha) hT.1 hT.2

/-- **`SM` across `Sponge::sample`** of the transcript's sponge, from `sp`. -/
theorem sm_sample {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    {out' : Word → Prop} (h : SM env ret top regs m lv r M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (htr : top.toNat ≤ (regs .x10).toNat)
    (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (regs .x10) Layouts.Sponge.byteSize a)
    (hS : Transcript.SpongeReprT.SpongeT env X (regs .x10))
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550912#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a) :
    SM env ret top regs m lv r X := by
  have hlay := env.layout
  have hB := h.2.2.2.2.2.2.base
  obtain ⟨-, hT, ⟨-, hOq, hOq'⟩, -⟩ := hB
  have hap := hT.2.2.1
  have hwq := hT.2.1
  unfold Apart at hap
  unfold InWin at hwq
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hap hOq hOq' hwq
  have hsz : Layouts.Sponge.byteSize = 328 := rfl
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have nq : ∀ c : Nat, c ≤ 16 → X.getMem (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) =
      M.getMem (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) := fun c hc => by
    have e : (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat = (M.getMem (regs .x10 + 328#64)).toNat + c :=
      toNat_add_ofNat (by omega)
    refine hk2 _ (by rw [e, e704]; omega) fun ho => ?_
    have := hout _ ho
    unfold InRange at this
    rw [e, hsz] at this
    omega
  have e328 : (regs .x10 + 328#64).toNat = (regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have n328 : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64) :=
    hk2 _ (by rw [e328, e704]; omega) fun ho => by
      have := hout _ ho; unfold InRange at this; rw [e328, hsz] at this; omega
  exact sm_call h hO0 hlim htr hro hf hc hs (fun a ha => by
      have := hout a ha; unfold InRange at this ⊢; rw [hsz] at this; simp only [Layouts.Transcript.byteSize]; omega)
    hk (hT.of_sponge hS n328 (nq 8 (by omega)) (nq 16 (by omega))) n328

set_option rv_sym.heap true in
/-- **The challenge and the round's products** (steps 164 to 212): from `SInv` to step 213 with `SM`. -/
theorem mul_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 704 + needS ≤ need) (hnM : 704 + needM ≤ need)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hmu : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv r : Nat}
    (hok : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ SM env ret top regs m lv r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 426, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hS⟩
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up hS
  clear hS
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [426] with [hL, hlim] using [hsa, hmu]
  have hS := hX.down
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have S1 := sm_sample hS hO0 hlim htr hro hret1_14 hret1_20 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_1 keep1_2
  have S2 := sm_sample S1 hO0 hlim htr hro hret2_14 hret2_20 hret2_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret2_16, hret2_17, hret2_18, hret2_19⟩ keep2_1 keep2_2
  have S3 := sm_none (sm_slot S2 hO0 hlim hnx (by tn) (by tn)) hO0 hlim htr hro hret3_14 hret3_18 hret3_15 keep3_1
  have S4 := sm_none (sm_slot (sm_slot S3 hO0 hlim hnx (by tn) (by tn)) hO0 hlim hnx (by tn) (by tn)) hO0 hlim htr
    hro hret4_14 hret4_18 hret4_15 keep4_1
  have S5 := sm_none S4 hO0 hlim htr hro hret5_14 hret5_18 hret5_15 keep5_1
  have S6 := sm_none S5 hO0 hlim htr hro hret6_14 hret6_18 hret6_15 keep6_1
  exact hok _ _ ⟨rfl, S6⟩

end Rv64mc.Proof.Whir.VerifyWhirT
