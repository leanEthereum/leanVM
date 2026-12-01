/-
  Rv64mc.Proof.Keccak.VerifyLayerW.Head

  The first parts of `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`), against
  `Spec.Keccak.VerifyLayer`: `VerifyLayerT/Head.lean`'s parts re-run with the transcript's value and what is left of
  `Model.verifyLayerRust` (`Rest`). The return (`ret_okW`) gives `VerifyLayer.Post` from the memory it returns with;
  `Err` of `next_scalars` (`e148W`) where the run fails; the product's `next_scalars(47)` (`p40W`, through its total
  and first contracts combined, `HoldsT.of_holds_out`), its `Ok` the product's values with the run's rest
  `afterProduct`; the branch on `checked()` (`p58W`), its unchecked side the rest `afterCheck`.

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `VL`

  ## Main results

  * `ret_okW`, `e148W`, `p40W`, `p58W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT
import Rv64mc.Proof.Keccak.VerifyLayerW.Model
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- The functional precondition: the safety one and the first contract's. -/
def PreF (env : Env) (t : Model.TState) (c : KeccakClaim) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Keccak.VerifyLayer.Pre env t c regs m

/-- The functional postcondition: the safety one and the first contract's. -/
def PostF (env : Env) (t : Model.TState) (c : KeccakClaim) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Keccak.VerifyLayer.Post env t c regs m r' m'

/-- **The functional total contract of `verify_layer`**, for every transcript state and claim. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c, HoldsT env p i need (PreF env t c) (PostF env t c) Out AbortStop

/-- The run the contract is about, at the entry's registers. -/
abbrev VL (regs : Reg → Word) (c : KeccakClaim) : Model.TM KeccakClaim :=
  Model.verifyLayerRust ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The return with values**: `ret_ok`'s epilogue, `VerifyLayer.Post` of the memory it returns with. -/
theorem ret_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {c : KeccakClaim}
    (hk : ∀ r' m', HoldsT.post env (PostF env t c) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 720 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10))) ∧
      Spec.Keccak.VerifyLayer.Post env t c regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hc⟩, hV⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  · exact hT.1.2.2.2
  · simp only [Spec.Keccak.VerifyLayer.Post, Layouts.ResultKeccakClaim.tagOffset,
      BitVec.add_zero] at hV
    exact hV

set_option rv_sym.heap true in
/-- **`Err` of `next_scalars` with values** (instruction 74): the run fails, and the result holds `Err`. -/
theorem e148W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10))) ∧
      Spec.Keccak.VerifyLayer.Post env t c regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x13 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M) ∧ (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩, ?_⟩
  on_goal 2 => simp only [Spec.Keccak.VerifyLayer.Post, hnone, Layouts.ResultKeccakClaim.tagOffset, BitVec.add_zero]
  all_goals rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega)
    (by omega)) (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- **The product's `next_scalars(47)` with values** (instruction 23), then the branch on its tag: `Err`, where the
    run fails (`run_none`), or the product `pr` in `a1` (its length in `a0`), the transcript after it, and the rest
    `afterProduct pr` (`run_some`). -/
theorem p40W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 720 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hIF : InFrame top (regs .x11) Layouts.Transcript.byteSize)
    (herr : ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
      R .x13 = 18446744073709551615#64) ∧ BaseM env ret top regs m M) ∧ (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ HdrV env M (R .x12) (R .x11) (R .x10)) ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧
        EListAt M (R .x11) (pr.map Model.limbs) ∧ R .x10 = BitVec.ofNat 64 pr.length ∧ pr.length = 47) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ERegs top regs R ∧ BaseM env ret top regs m M) ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hn := hns.of_holds_out (hnsP t)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_symT hp stop [148, 58] with [hL, hlim] using [hn]
  · exact hB.2.1.1.2.2.2
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hC hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    rw [show (47#64).toNat = 47 from rfl] at hret1_31
  · have hnone : (Model.TM.nextScalars 47).run t = none := by
      rcases hr : (Model.TM.nextScalars 47).run t with _ | ⟨xs, t1⟩
      · rfl
      · rw [hr] at hret1_31
        obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hret1_31
        have hcap := hv.cap_eq
        rw [Runtime.VecHdrT.vecCap_eq, hc] at hcap
        have := hv.cap_lt
        have := congrArg BitVec.toNat hcap
        simp at this; omega
    exact herr _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, run_none hnone⟩
  · have hv := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc)
    simp only [BitVec.reduceAdd] at hv
    rcases hr : (Model.TM.nextScalars 47).run t with _ | ⟨xs, t1⟩
    · rw [hr] at hret1_31
      simp only [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, BitVec.add_zero] at hret1_31
      exact absurd hret1_31 hc
    · rw [hr] at hret1_31
      obtain ⟨⟨ptr, cap, hvA, -⟩, hT1⟩ := hret1_31
      have hp8 := hvA.ptr_eq
      have hl8 := hvA.len_eq
      rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hp8
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl8
      simp only [BitVec.reduceAdd] at hp8 hl8
      refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hv⟩, xs, t1, ⟨run_some hr, hT1⟩, ?_, ?_,
        Model.Returns.nextScalars 47 t xs t1 hr⟩
      · simp only [Tactic.rf]; rw [hp8]; exact hvA.elems
      · simp only [Tactic.rf]; rw [hl8, List.length_map]

/-- A transcript's proof owned is safe from the same stack top. -/
theorem proofSafe_of_owned {env : Env} {M : MachineState} {top a : Word} (h : OwnedT env M top a) :
    ProofSafe env M top a := h.2.1

/-- **A list of `E`s in a vector's buffer is kept** by a memory agreeing below the stack's limit. -/
theorem elist_keep_low {env : Env} {M M' : MachineState} {c q : Word} {es : List (Word × Word)}
    (h : EListAt M q es) (hb : BufT env M c q 16) (hl : es.length ≤ c.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hk : ∀ b : Word, b.toNat < env.stackLimit.toNat → M'.getMem b = M.getMem b) : EListAt M' q es := by
  have := env.layout
  rcases hb with h0 | ⟨-, hlv, -⟩
  · have he : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst he
    exact ⟨h.1, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · unfold Env.Live at hlv
    exact h.keep fun b hb => hk b (by unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; omega)

/-- The `checked` byte read as the code tests it. -/
theorem checked_byte {b : Bool} : (BitVec.zeroExtend 64 (boolByte b) = 0#64) ↔ b = false := by
  cases b <;> decide

/-- The product's header in the frame (`sp + 0x28`) holds `pr`: its elements at the pointer (`sp + 0x30`), its
    length (`sp + 0x38`). -/
def PrV (top : Word) (M : MachineState) (pr : List E) : Prop :=
  EListAt M (M.getMem (top + 18446744073709550944#64)) (pr.map Model.limbs) ∧
    M.getMem (top + 18446744073709550952#64) = BitVec.ofNat 64 pr.length ∧ pr.length = 47

set_option rv_sym.heap true in
/-- **The product's header into the frame, with values** (instructions 29 to 32), then the branch on
    `transcript.checked()`: the checked side (instruction 34) with the rest `afterProduct pr` and `checked`, the
    unchecked one (153) with the rest `afterCheck pr` (`afterProduct_unchecked`). -/
theorem p58W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {c : KeccakClaim} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hIF0 : top.toNat ≤ (regs .x11).toNat)
    (hchk : ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M) ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
        PrV top M pr) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩)
    (hun : ∀ R M, G1 env ret top regs m R M ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterCheck c pr) t1 ∧ PrV top M pr) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ HdrV env M (R .x12) (R .x11) (R .x10)) ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧
        EListAt M (R .x11) (pr.map Model.limbs) ∧ R .x10 = BitVec.ofNat 64 pr.length ∧ pr.length = 47) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hv⟩, pr, t1, ⟨hrun, hT⟩, hE, hlen, h47⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlT := hB.2.1.2.1.lt
  have hwT := hB.2.1.2.1
  have hck := hT.checked
  rv_introT hR
  have hX := PLift.up (And.intro hB hv)
  clear hB hv
  have hVals : True → TranscriptAt env M (regs .x11) t1 ∧ EListAt M (R .x11) (pr.map Model.limbs) := fun _ => ⟨hT, hE⟩
  clear hT hE
  rv_symT hp stop [306, 68] with [hlim]
  have e352 : regs .x11 + BitVec.ofNat 64 Layouts.Transcript.checked = regs .x11 + 352#64 := rfl
  rw [e352] at hck
  all_goals
    obtain ⟨hB, hb, hcap, hl⟩ := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709550936#64) (v := R .x12) hB hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709550944#64) (v := R .x11) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709550952#64) (v := R .x10) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hV : ProdV env top (((M.setMem (top + 18446744073709550936#64) (R .x12)).setMem
        (top + 18446744073709550944#64) (R .x11)).setMem (top + 18446744073709550952#64) (R .x10)) := by
      have := Transcript.NextScalarsT.vecT_stores (a := top + 18446744073709550936#64)
        (Or.inr ⟨by tn, by have := hW.top_le; tn⟩) (by tn) hb hcap hl
      simpa only [ProdV, BitVec.reduceAdd, BitVec.add_assoc] using this
    obtain ⟨hT, hE⟩ := hVals trivial
    have e936 : (top + 18446744073709550936#64).toNat = top.toNat - 680 := by tn
    have e944 : (top + 18446744073709550944#64).toNat = top.toNat - 672 := by tn
    have e952 : (top + 18446744073709550952#64).toNat = top.toNat - 664 := by tn
    have hkS : ∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat →
        (((M.setMem (top + 18446744073709550936#64) (R .x12)).setMem (top + 18446744073709550944#64)
          (R .x11)).setMem (top + 18446744073709550952#64) (R .x10)).getMem b = M.getMem b := fun b hb => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hT3 := hT.stack hC.tO.1.2 hIF0 (proofSafe_of_owned hB.2.2.1) hnM hkS
    have hP3 : PrV top (((M.setMem (top + 18446744073709550936#64) (R .x12)).setMem
        (top + 18446744073709550944#64) (R .x11)).setMem (top + 18446744073709550952#64) (R .x10)) pr := by
      refine ⟨?_, by rw [MachineState.getMem_setMem_eq, hlen], h47⟩
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact elist_keep_low hE hb (by
        have h1 := hE.1; simp only [List.length_map, Layouts.E.byteSize] at h1 ⊢
        rw [hlen, BitVec.toNat_ofNat] at hl; omega) hnM
        fun b hb => hkS b (.inl hb)
  · have hf : t1.checked = false := by rw [← checked_byte, ← hck]; exact hc
    exact hun _ _ ⟨⟨rfl, rfl, rfl, rfl, b3, hV⟩, pr, t1, ⟨hrun.trans (afterProduct_unchecked hf), hT3⟩, hP3⟩
  · have ht : t1.checked = true := by
      cases h : t1.checked
      · exact absurd (by rw [hck, h]; rfl) hc
      · rfl
    exact hchk _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, b3, hV⟩, pr, t1, ⟨hrun, hT3⟩, ht, hP3⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.ret_okW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.ret_okW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e148W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e148W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p40W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p40W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p58W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p58W
