/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.MidB

  `verify_stacked_opening` (66) with values from `powers`' return to the exit (steps 71 to 89,
  `VerifyStackedOpeningB.midBB`'s run): `dot(scales, values)` with its value (`DotF`: the no-abort form with
  `DotOwn.specOwn`), the target; `verify_whir` (74) by its functional contract `VerifyWhirW.FnB`, sealed (`CallVF`,
  `PostVF`), its `VerifyWhirB.PreB` as `midBB` proves it and its `StackedOpening.WhirPreAl` by `whirPreAl_of`; the
  exit with `SPost` from 74's `WhirPost` (`sPost_of_whir`).

  ## Main definitions

  * `DotQ`, `DotF`, `CallVF`, `PostVF`

  ## Main results

  * `dotF_of`, `callVF`, `midBF`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.WhirPre
import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Exit
import Rv64mc.Proof.Whir.VerifyWhirB.MidG

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM MInv PInv tr_sample base_call tr_frame base_slot own_next
  callV_of)
open Rv64mc.Proof.Whir.VerifyStackedOpeningB (PreB PInvB sp_base66 sc_base66)
open Rv64mc.Proof.Whir.VerifyWhirB (vwN qsOf)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

/-- `dot`'s value at the slices `xs`, `ys`, sealed. -/
@[irreducible] def DotQ (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Multilinear.DotOwn.PreOwn env xs ys regs m → Spec.Multilinear.Dot.Post xs ys regs m r' m'

/-- `dot` with no abort over slices `OwnSlice` of one length (`DotB.sliceB`'s form) and its value at `xs`, `ys`. -/
def DotF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (xs ys : List E) : Prop :=
  HoldsT env p i need (Multilinear.DotSliceSafeT.PreO env)
    (fun regs m r' m' => (True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) ∧ DotQ env xs ys regs m r' m')

theorem dotF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : HoldsT env p i need (Multilinear.DotSliceSafeT.PreO env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hp : Multilinear.DotOwn.specOwn env p i need) (xs ys : List E) : DotF env p i need xs ys := by
  unfold DotF DotQ; exact imp_post h (hp xs ys)

/-- `verify_whir`'s functional precondition, sealed so that the executor leaves it whole at the call. -/
@[irreducible] def CallVF (env : Env) (t : Model.TState) (target : E) (root : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (scales : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyWhirW.PreF env t target root cs scales regs m

/-- `verify_whir`'s functional postcondition, sealed likewise. -/
@[irreducible] def PostVF (env : Env) (t : Model.TState) (target : E) (root : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (scales : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  VerifyWhirW.PostF env t target root cs scales regs m r' m'

theorem callVF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : VerifyWhirW.FnB env p i need)
    (t : Model.TState) (target : E) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (scales : List E) :
    HoldsT env p i need (CallVF env t target root cs scales) (PostVF env t target root cs scales)
      VerifyWhirT.Out := by
  unfold CallVF PostVF; exact h t target root cs scales

set_option rv_sym.heap true in
/-- **`dot` and `verify_whir` with values** (steps 71 to 88), then the exit: `midBB`'s run, `dot`'s value the
    target, `verify_whir`'s functional contract (`VerifyWhirW.FnB`) at the sampled transcript, the target, the root,
    the claims and the scales (`whirPreAl_of`), its result `SPost`'s (`sPost_of_whir`). -/
theorem midBF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nD nV : Nat} (hnD : 128 + nD ≤ need) (hnV : 128 + nV ≤ need)
    (hdot : ∀ xs ys, DotF env p L.dot.idx nD xs ys)
    (hvw : VerifyWhirW.FnB env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    (hk : ∀ r' m', HoldsT.post env (PostS env t root cs) VerifyStackedOpeningT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hre : regs .x2 = top)
    (hpre : PreB env regs m) (hpa : StackedOpening.PreAl env t root cs regs m)
    (hlen : (regs .x15).toNat = cs.length) {q : Word} :
    ∀ R M, PInvF env ret top regs m t cs q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hI, hg, h512, hfit⟩, hXF⟩
  have hXL := PLift.up hXF
  have hpaL := PLift.up hpa
  have hdot' := hdot (scalesOf t cs.length) (valsOf cs)
  have hvw' := callVF hvw (t1Of t) (targetOf t cs) root cs (scalesOf t cs.length)
  clear hXF hpa hdot hvw
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, hB, hq, hl, hs⟩ := hI
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBs := hB.1.2.2.1
  have hBL := PLift.up hB
  have hP' := PLift.up hpre
  have hX := PLift.up (And.intro hg hfit)
  clear hB hpre hg hfit
  obtain ⟨-, -, -, hp', hl'⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 M
  rw [hl', show (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 from rfl] at hl
  rw [hp', show (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 from rfl] at hs
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 (And.intro r12 r13)))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  rv_introT hR
  rv_symT hp stop [178] with [hL, hlim, hl] using [hdot', hvw']
  all_goals
    have hpre := hP'.down
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.1.2.2.1
    have hro : top.toNat ≤ (regs .x11).toNat := hre ▸ hpre.1.2.2.2.2.2.2.1
    have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.1.2.1
    have t512 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t520 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t528 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨b1, n1⟩ := base_slot hBL.down hO hlim hnx (a := top + 18446744073709551512#64) (v := regs .x14)
      (by omega) (by omega)
    obtain ⟨b2, n2⟩ := base_slot b1 hO hlim hnx (a := top + 18446744073709551520#64) (v := regs .x15)
      (by omega) (by omega)
    obtain ⟨b3, n3⟩ := base_slot b2 hO hlim hnx (a := top + 18446744073709551528#64)
      (v := top + 18446744073709551488#64) (by omega) (by omega)
    obtain ⟨hT1, hP1⟩ := tr_frame b3 hO (by omega) (by omega) hret1_14 fun a h => h.elim
    obtain ⟨B3, -⟩ := base_call b3 hlim htr hro hret1_14 hret1_18 hret1_15 (fun a h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT1 hP1
  · have rd : ∀ c : Word, top + 18446744073709551488#64 ≤ top + c → m1.getMem (top + c) =
        (((M.setMem (top + 18446744073709551512#64) (regs Reg.x14)).setMem (top + 18446744073709551520#64)
          (regs Reg.x15)).setMem (top + 18446744073709551528#64) (top + 18446744073709551488#64)).getMem (top + c) :=
      fun c h => keep1_1 _ h
    have t496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have w0 : m1.getMem (top + 18446744073709551512#64) = regs .x14 := by
      rw [rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    have w8 : m1.getMem (top + 18446744073709551512#64 + 8#64) = regs .x15 := by
      rw [BitVec.add_assoc, show (18446744073709551512#64 : Word) + 8#64 = 18446744073709551520#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    have w16 : m1.getMem (top + 18446744073709551512#64 + 16#64) = top + 18446744073709551488#64 := by
      rw [BitVec.add_assoc, show (18446744073709551512#64 : Word) + 16#64 = 18446744073709551528#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      rw [MachineState.getMem_setMem_eq]
    have w2 : m1.getMem (top + 18446744073709551488#64 + 16#64) = regs .x15 := by
      rw [BitVec.add_assoc, show (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact hl
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have h := hret1_14.1
      rw [n3, n2, n1] at h
      exact h
    have w3 : OwnSlice env m1 (top + 18446744073709551488#64) (m1.getMem (top + 18446744073709551488#64 + 8#64))
        (regs .x15).toNat := by
      rw [BitVec.add_assoc, show (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact own_next hs hn1 (by omega)
    have hc := callV_of B3 hpre.1 hre hnx hlim hW.top_le hal (r := updReg (Tactic.rf (r1 Reg.x0) L.s6.hi
      (top + 18446744073709551488#64) (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (regs Reg.x11)
      (regs Reg.x13) (regs Reg.x10) (regs Reg.x12) (regs Reg.x13) (r1 Reg.x10) (r1 Reg.x11) (regs Reg.x11)
      (top + 18446744073709551512#64) (r1 Reg.x17) (regs Reg.x12) (regs Reg.x10) (regs Reg.x15) (regs Reg.x14) q
      (regs Reg.x15) (top + 18446744073709551488#64) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (r1 Reg.x28)
      (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31)) Reg.x1 (L.base + 356#64)) rfl rfl rfl rfl w0 w8 w16 w2 w3
    unfold VerifyStackedOpeningT.CallV at hc
    obtain ⟨hg, hfit⟩ := hX.down
    unfold CallVF VerifyWhirW.PreF
    refine ⟨?_, ?W⟩
    case W =>
      have hpa := hpaL.down
      obtain ⟨hK, hSp, hEL, hLv, hEV⟩ := hXL.down
      have hBe' : (env.next m).toNat ≤ (env.next M).toNat := hK.1
      have nA : ∀ c : Word, env.stackLimit.toNat ≤ c.toNat → c ≠ env.nextAddr := fun c hc e => by
        rw [e] at hc; omega
      have hKs : ∀ {m0 : MachineState}, (env.next m0).toNat ≤ (env.next M).toNat → ∀ {k : Nat},
          Kp env top m0 M (regs .x10) k → Kp env top m0 m1 (regs .x10) k := fun {m0} h0 {k} hk0 =>
        (((hk0.store (by omega) (by omega) (nA _ (by omega))).store (by omega) (by omega)
          (nA _ (by omega))).store (by omega) (by omega) (nA _ (by omega))).frame hret1_14 (by omega) (by omega)
          fun b hb => hb.elim
      have hKMd : Kp env top M (((M.setMem (top + 18446744073709551512#64) (regs Reg.x14)).setMem
          (top + 18446744073709551520#64) (regs Reg.x15)).setMem (top + 18446744073709551528#64)
          (top + 18446744073709551488#64)) (regs .x10) 0 :=
        ((Kp.refl.store (by omega) (by omega) (nA _ (by omega))).store (by omega) (by omega)
          (nA _ (by omega))).store (by omega) (by omega) (nA _ (by omega))
      have hHMd := hKMd.heap (fun b hb => by unfold InRange at hb; omega) (by omega)
      have hK1 := hKs hBe' hK
      have hKM := hKs (Nat.le_refl _) (Kp.refl (k := 0))
      have hHM := hKM.heap (fun b hb => by unfold InRange at hb; omega) (by omega)
      have hSa : SpongeAt M (regs .x10) (t1Of t).sponge := by simpa using hSp
      have hS1 : SpongeAt m1 (regs .x10) (t1Of t).sponge :=
        hSa.keep (by
            have hTf := hpa.1.1.2.1
            unfold InFrame at hTf; simp only [Layouts.Transcript.byteSize] at hTf
            simp only [Layouts.Sponge.byteSize]; omega)
          (kp_keeps hKM fun b hb => ⟨fun h => by unfold InRange at h; omega,
            .inr (by unfold InRange at hb; omega)⟩)
      obtain ⟨ptr, cap, hv, hlp⟩ := hEV
      have ep : M.getMem (top + 18446744073709551496#64) = ptr := by rw [← hv.ptr_eq, hp']; rfl
      have el : M.getMem (top + 18446744073709551504#64) =
          BitVec.ofNat 64 ((scalesOf t cs.length).map Model.limbs).length := by rw [← hv.len_eq, hl']; rfl
      have hn15 : regs .x15 = BitVec.ofNat 64 cs.length := hpa.1.1.2.2.2.2.2.1
      have hd := hret1_17
      unfold DotQ Multilinear.DotOwn.PreOwn Spec.Multilinear.Dot.Post at hd
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hd
      have hsl : (scalesOf t cs.length).length = (regs .x15).toNat := by rw [scalesOf_length, hlen]
      have hvl : (valsOf cs).length = (regs .x15).toNat := by rw [List.length_map, hlen]
      obtain ⟨d1, d2⟩ := hd ⟨⟨by rw [el], by rw [ep]; exact keepEList hHMd hv.elems (by simpa using hlp)⟩,
        ⟨by rw [hn15, List.length_map, List.length_map], keepEList hHMd hEL (by simpa using hLv)⟩,
        by rw [hsl]; exact own_next hs hHMd.1 (by omega), by rw [hvl]; exact own_next hq hHMd.1 (by omega)⟩
        (targetOf t cs) (Model.dotRust_eq (by rw [scalesOf_length, List.length_map]))
      have hsv : RingWeight.EVecAt env m1 (top + 18446744073709551488#64) (scalesOf t cs.length) := by
        refine evec_keep hHM ⟨ptr, cap, hv, hlp⟩ (by simp only [Layouts.Vec.byteSize]; omega) fun b hb => ?_
        unfold InRange at hb
        simp only [Layouts.Vec.byteSize] at hb
        rw [keep1_1 b (Tactic.le_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (fun e => by rw [e] at hb; omega),
          MachineState.getMem_setMem_ne (fun e => by rw [e] at hb; omega),
          MachineState.getMem_setMem_ne (fun e => by rw [e] at hb; omega)]
      exact whirPreAl_of hpa hpre.1 hre hK1 (by simpa using hS1) hnx hlim rfl rfl rfl d1 d2 rfl w0 w8 w16 hsv
    unfold VerifyWhirB.PreB
    refine ⟨hc, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      (try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, VerifyWhirB.LOf, VerifyWhirB.nOf])
    · exact sp_base66 B3 hpre.1 hre hnx (by omega) hpre.2.1
    · unfold Ground at hg ⊢
      rw [keep1_1 _ (Tactic.le_of_toNat (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hg
    · rw [w0, w8]
      exact sc_base66 B3 hpre.1 hre hnx (by omega) (hpre.2.2.1 h512)
    · unfold Fits VerifyWhirB.vwBudget
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, VerifyWhirB.LOf, VerifyWhirB.nOf]
      rw [w8]
      have := hret1_16
      omega
  · have hpv := hret2_16
    unfold PostVF VerifyWhirW.PostF VerifyWhirT.PostT at hpv
    obtain ⟨⟨hT2, -, hP2⟩, hWP⟩ := hpv
    obtain ⟨B4, -⟩ := base_call B3 hlim htr hro hret2_14 hret2_17 hret2_15 (fun a h => .inr h) keep2_1 hT2 hP2
    exact exit_okF env p i L hp hk hstk (by omega) hal hW hre _ _ ⟨⟨⟨rfl, rfl, rfl, rfl⟩, B4⟩,
      sPost_of_whir (m := m1) (by omega) hWP rfl rfl rfl⟩

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
