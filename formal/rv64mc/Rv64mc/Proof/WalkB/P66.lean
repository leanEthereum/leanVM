/-
  Rv64mc.Proof.WalkB.P66

  `walk`'s part around `verify_stacked_opening` (66) with no abort accepted (template labels 691 to 701), from
  `I691X`: `I691B` with `a2` (loaded at label 689 from the `Layout`'s `stack_log` word, `sp + 0x2a8`, and not
  written from label 691 to the call) the layout's `stack_log`, the `log_n` the callee's `PreB` reads its claims'
  weights against. `I691B` does not state `a2`, so `P66B` itself is not proved from it here: `p66X` is `P66B`'s
  statement from `I691X`, and `p66B_of` gives `P66B` wherever `I691B` implies `I691X`.

  The call goes through `sealed66B`, `WalkT.sealed66` over the no-abort contract
  (`BoolB2a7.verifyStackedOpeningW`'s statement): its precondition `VerifyStackedOpeningB.PreB` is `WalkT.preT_at`'s
  `PreT`, the stream `Placed` (`TB`), `StackClaimsOk` at `a2` and the claims `Placed` (`I691X`'s `LayM`), and `Fits
  svBudget` (`cP66_ok`, at most `162` claims, `NEXT` within `k9`); its postcondition is `WalkT.CallPost66`, carried
  as in `WalkT.p66`.

  ## Main definitions

  * `I691X`, `CallPre66B`

  ## Main results

  * `sealed66B`, `p66X`, `p66B_of`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.P66

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **`I691B` with `a2` the layout's `stack_log`** (pc 1382): the claims' slice (pointer `s5`, count `s6`, at most
    `162`) fitting a point of `a2` variables, empty or `Placed`. -/
def I691X : Inv := fun env ret top regs m R M =>
  I691 env ret top regs m R M ∧ TB env top m k9 M ∧
    LayM env M (lay top) fun l => (R .x22).toNat ≤ 162 ∧ StackClaimsOk l.stackLog (R .x21) (R .x22).toNat M ∧
      ((R .x22).toNat = 0 ∨ Placed env M (R .x21) (80 * (R .x22).toNat)) ∧ (R .x12).toNat = l.stackLog

/-- `verify_stacked_opening`'s arguments at the one call, sealed: `CallPre66` and `a2`. -/
@[irreducible] def CallPre66B (top q n s : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  CallPre66 top q n M1 r M' ∧ r .x12 = s

/-- **`verify_stacked_opening`'s no-abort contract at the one call**, from `I691X`'s memory `M1`, the heap holding
    `cP66`: `CallPre66B` to `CallPost66`. -/
theorem sealed66B {p : Lprog (Op Reg) Reg} {j need66 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState}
    (h66 : HoldsT env p j need66 (Whir.VerifyStackedOpeningB.PreB env)
      (fun regs m r' m' => Whir.VerifyStackedOpeningT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.VerifyStackedOpeningB.svBudget regs m)
      Whir.VerifyStackedOpeningT.Out)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I691X env ret top regs m R M1)
    (hfit : (env.next M1).toNat + cP66 ≤ env.heapEnd.toNat) :
    HoldsT env p j need66 (CallPre66B top (R .x21) (R .x22) (R .x12) M1) (CallPost66 env ret top regs m)
      Whir.VerifyStackedOpeningT.Out := by
  refine Isa.TContract.mono h66 (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre66B CallPre66 at hcp
    obtain ⟨⟨e2, e10, e11, e14, e15, eM⟩, e12⟩ := hcp
    subst eM
    obtain ⟨hI0, hTB, l, bc, -, -, -, h22, hsc, hpl, hx12⟩ := hI
    refine ⟨preT_at hlim htop hal hC hI0 e2 e10 e11 e14 e15, by rw [e10]; exact hTB.2.1, fun _ => ?_, ?_, ?_⟩
    · rw [e12, e14, e15, hx12]; exact hsc
    · have hb := cP66_ok (regs := r) (m := M') (by rw [e15]; omega)
      unfold Fits
      exact le_trans (Nat.add_le_add_left hb _) hfit
    · rw [e14, e15]; exact hpl
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre66B CallPre66 at hcp
    obtain ⟨⟨e2, e10, e11, -, -, eM⟩, -⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, ⟨hT, hO, hP⟩, -⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hfr, hst, ?_⟩, hc⟩
    have hf : env.Frame (sp top) (O66 top) M1 M'' := by
      unfold Whir.VerifyStackedOpeningT.Out at hfr; rw [e10, e11] at hfr; exact hfr
    rw [e10] at hT hP
    rw [e2, e10] at hO
    obtain ⟨⟨⟨-, -, hB, -⟩, hL, hW, -⟩, -⟩ := hI
    unfold CallPost66
    exact post_keep hlim hB hL hW hf hc hst hT hO hP

/-- The result's word at offset `c`. -/
private theorem inR {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

private theorem inR0 {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

/-- **`P66` with no abort, from `I691X`**: `verify_stacked_opening`, then `Ok` to `I702` or the error stored into
    the result to `X712`. -/
theorem p66X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need66 : Nat} (hn : 1264 + need66 ≤ need)
    (h66 : HoldsT env p L.verifyStackedOpening.idx need66 (Whir.VerifyStackedOpeningB.PreB env)
      (fun regs m r' m' => Whir.VerifyStackedOpeningT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.VerifyStackedOpeningB.svBudget regs m)
      Whir.VerifyStackedOpeningT.Out) :
    PartB env p i need 1382 I691X [(1404, I702), (1424, X712)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g702 : Goes env p i Q ret top rest regs m 1404 I702 := houts (1404, I702) (by simp)
  have g712 : Goes env p i Q ret top rest regs m 1424 X712 := houts (1424, X712) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hfit : (env.next M).toNat + cP66 ≤ env.heapEnd.toNat := by
    have h1 := hI.2.1.2.2
    have h2 := hCB.fit
    have ew : wB = k9 + cP66 := rfl
    rw [ew] at h2
    linarith
  have hs := sealed66B h66 hlim htop hal hC hI hfit
  clear hfit hCB
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -, -, -, h23⟩, -⟩ := hI
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  have hRl : (regs .x10).toNat + 80 < 2 ^ 64 := by have := hC.wS.lt; simp at this; omega
  have hw8 : InWin env (R .x8) 80 := h8 ▸ hC.wS
  have ha8 : (R .x8).toNat % 8 = 0 := h8 ▸ hC.aS
  unfold InWin at hw8
  have hC0 := fun (_ : True) => hC
  clear hR houts hB hC
  rv_introT hR'
  rv_symT hp stop [1404, 1424] with [hL, hlim] using [hs]
  · unfold CallPre66B CallPre66; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · unfold CallPost66 at hret1_16
    obtain ⟨hB1, hL1, hW31⟩ := hret1_16
    exact g702 _ _ ⟨rfl, h8, hB1, hL1, hW31, h23⟩
  · unfold CallPost66 at hret1_16
    obtain ⟨hB1, ⟨⟨lm, hLay1⟩, -⟩, hW31⟩ := hret1_16
    have hQ1 : QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    have hS := (hC0 trivial).hS
    refine g712 _ _ (x712_of hlim ?_ rfl hLay1 hW31.2.2.2.2 hret1_14.2.1)
    refine qs_store hlim hS ?_ (by rw [h8]; exact inR0)
    refine qs_store hlim hS ?_ (by rw [h8]; exact inR (by decide) hRl)
    refine qs_store hlim hS ?_ (by rw [h8]; exact inR (by decide) hRl)
    exact hQ1

/-- **`P66B` from `p66X`**, wherever `I691B` gives `I691X`. -/
theorem p66B_of {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : PartB env p i need 1382 I691X [(1404, I702), (1424, X712)])
    (hX : ∀ ret top regs m R M, I691B env ret top regs m R M → I691X env ret top regs m R M) :
    P66B env p i need := fun hstk hal hW h2 hC hCB houts R M hI =>
  h hstk hal hW h2 hC hCB houts R M (hX _ _ _ _ _ _ hI)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.p66X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.p66X
