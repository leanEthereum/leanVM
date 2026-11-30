/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsB1

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) from the first grind (instruction 153), where the
  checked and unchecked branches join with the rest `afterCheck pr`, to `kappa`'s sum (178): `VerifyLayerT.PartsB`'s
  parts re-run with values. `grinding_bits(46)` (`p306W`, its count by `GrindingBitsT`), `grind_check` (`p314W`,
  through its functional contract `GcF`: where the run fails `Err` into the result, `e328W`), the sample and
  `instance_weights(s)` (`p336W`, through `SmF` and `InstanceWeightsW.FnT`: `mu` at `sp + 0x40`, `s` in `s5`, `s6`).

  ## Main definitions

  * `V306`, `V336`, `V356`

  ## Main results

  * `heap_call`, `proofSafe_sp`, `tr_call`, `e328W`, `p306W`, `p314W`, `p336W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.RunB
import Rv64mc.Proof.Transcript.SumcheckW
import Rv64mc.Proof.Keccak.InstanceWeightsW

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF GcS GcQ gcS gcQ gcW bits_word bits_lt)
open Rv64mc.Proof.Transcript.SumcheckW (SmF SmS SmQ smS smQ smW sm_pre)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **A call from `sp` keeps the heap** when what it writes lies in the frame or above. -/
theorem heap_call {env : Env} {M X : MachineState} {top : Word} {out' : Word → Prop}
    (hf : env.Frame (top + 18446744073709550896#64) out' M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hout : ∀ a, out' a → top.toNat - 720 ≤ a.toNat) :
    HeapKept env M X :=
  HeapKept.of_frame hf hnx fun b hb => by have := env.layout; have := hout b hb; omega

/-- A transcript's proof safe from `top` is safe from any lower stack top. -/
theorem proofSafe_sp {env : Env} {M : MachineState} {top sp a : Word} (h : ProofSafe env M top a)
    (hs : sp.toNat ≤ top.toNat) : ProofSafe env M sp a :=
  h.imp_right fun h' => le_trans hs h'

/-- **The transcript across a call from `sp`** writing only the frame: kept below `NEXT` and from `top` on. -/
theorem tr_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    {tk : Model.TState} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTk : TranscriptAt env M (regs .x11) tk) (hf : env.Frame (top + 18446744073709550896#64) out' M X)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → top.toNat - 720 ≤ a.toNat ∧ a.toNat < top.toNat) : TranscriptAt env X (regs .x11) tk := by
  have hh := heap_call hf hB.1.1.2.1 hlim fun a h => (hout a h).1
  refine tr_keep hTk hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hh.1 fun b hb => ?_
  rcases hb with hb | hb
  · exact hh.2 b hb
  · exact rd b (by omega) fun h => by have := (hout b h).2; omega

/-- The values at the first grind: the rest `afterCheck pr` from `t1`, the product. -/
def V306 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim) :
    Prop :=
  ∃ pr t1, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterCheck c pr) t1 ∧ PrV top M pr

/-- The values after `grind_check`: the rest `afterGrind pr` from `t2`, the product. -/
def V336 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim) :
    Prop :=
  ∃ pr t2, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterGrind c pr) t2 ∧ PrV top M pr

/-- The values after the sample: the rest `afterSample pr s` from `t3`, the product, `s` in `s5` and `a1`. -/
def V344 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ pr t3 s, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterSample c pr s) t3 ∧ PrV top M pr ∧
    R .x21 = (Model.limbs s).1 ∧ R .x11 = (Model.limbs s).2

/-- The values after `instance_weights(s)`: the rest `afterSample pr s` from `t3`, the product, `s` in `s5`, `s6`,
    `mu` at `sp + 0x40`. -/
def V356 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ pr t3 s, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterSample c pr s) t3 ∧ PrV top M pr ∧
    R .x21 = (Model.limbs s).1 ∧ R .x22 = (Model.limbs s).2 ∧
    MuW env M (top + 18446744073709550960#64) (Model.instanceWeightsRust s)

/-- `instance_weights`' first contract's precondition, sealed. -/
@[irreducible] def IwS (env : Env) (s : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Keccak.InstanceWeights.Pre env s regs m
/-- `instance_weights`' first contract's postcondition, sealed. -/
@[irreducible] def IwQ (env : Env) (s : E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Keccak.InstanceWeights.Post env s regs m r' m'

theorem iwS {env : Env} {s : E} {regs : Reg → Word} {m : MachineState} :
    IwS env s regs m ↔ Spec.Keccak.InstanceWeights.Pre env s regs m := by unfold IwS; rfl
theorem iwQ {env : Env} {s : E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    IwQ env s regs m r' m' ↔ Spec.Keccak.InstanceWeights.Post env s regs m r' m' := by unfold IwQ; rfl

theorem iwW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : InstanceWeightsW.FnT env p i need) (s : E) :
    HoldsT env p i need (fun regs m => InstanceWeightsT.PreT env regs m ∧ IwS env s regs m)
      (fun regs m r' m' => InstanceWeightsT.PostT env regs m r' m' ∧ IwQ env s regs m r' m')
      Spec.Keccak.InstanceWeights.Out (Stop := AbortStop) := by
  unfold IwS IwQ; exact h s

set_option rv_sym.heap true in
/-- **An `Err` with values** (instruction 164): the run fails, and the result holds `Err`. -/
theorem e328W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10))) ∧
      Spec.Keccak.VerifyLayer.Post env t c regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x8 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M) ∧ (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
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
/-- **`grinding_bits(46)` with values** (instructions 153 to 156): its count in `a0`. -/
theorem p306W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 720 + needB ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, (G1 env ret top regs m R M ∧
      R .x10 = BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 46#64))) ∧ V306 env top regs M t c →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1 env ret top regs m R M ∧ V306 env top regs M t c →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hB, hV⟩, pr, t1, hrest, hPr⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hrest hPr)))
  clear hB hV hrest hPr
  rv_symT hp stop [314] with [hL, hlim] using [hgb]
  obtain ⟨hB, hV, hrest, hPr⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩, rfl⟩,
    pr, t1, ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 (fun a h _ => rd a h) fun _ h => h.elim⟩,
    prv_keep hPr (prv_live hPr hV) hh.2 (rd _ (by tn)) (rd _ (by tn))⟩

/-- A word the transcript's sponge or stream offset covers lies at or above `top`. -/
theorem tr_out_ge {env : Env} {m : MachineState} {top T a : Word} (hO : OwnedT env m top T)
    (hT : top.toNat ≤ T.toNat)
    (h : InRange T Layouts.Sponge.byteSize a ∨ a = T + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    top.toNat ≤ a.toNat := by
  have h1 := hO.1.2
  simp only [Layouts.Transcript.byteSize] at h1
  rcases h with h | h
  · unfold InRange at h; omega
  · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega

-- The executor through `grind_check`'s functional contract, then the transcript and the product read back on both
-- branches: above the default budget.
set_option maxHeartbeats 740000 in
set_option rv_sym.heap true in
/-- **`grind_check` with values** (instructions 157 to 161) through its functional contract, then the branch on its
    result: `Err` (164) where the run fails, or the sample (168) with the rest `afterGrind pr` from its next state. -/
theorem p314W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 720 + needG ≤ need) (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (herr : ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
      R .x8 = 18446744073709551615#64) ∧ BaseM env ret top regs m M) ∧ (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, H1 env ret top regs m R M ∧ V336 env top regs M t c →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (G1 env ret top regs m R M ∧
      R .x10 = BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 46#64))) ∧ V306 env top regs M t c →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h10⟩, pr, t1, hrest, hPr⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hbits : ((R .x10 <<< 32) >>> 32).toNat = Model.grindingBitsRust (BitVec.ofNat 128 46) := by
    rw [h10]; exact bits_word 46#64
  have hlt : ((R .x10 <<< 32) >>> 32).toNat < 2 ^ 32 := bits_lt _
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hgA := fun (_ : True) => And.intro hrest.2 (And.intro (proofSafe_sp (proofSafe_of_owned hB.2.2.1)
    (by omega : (top + 18446744073709550896#64).toNat ≤ top.toNat)) hlt)
  rv_introT hR
  have hX := PLift.up (And.intro hV (And.intro hrest (And.intro hPr hbits)))
  clear hV hrest hPr hbits h10 hlt
  rv_symT hp stop [328, 336] with [hL, hlim] using [gcW hgc t1]
  · exact hB.2.1.1.2.2.2
  · obtain ⟨hTr, hPS, hlt⟩ := hgA trivial
    rw [gcS]
    simp only [GrindCheck.Pre, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact ⟨hTr, ⟨by omega, hC.tO.1.2⟩, hPS, hlt⟩
  all_goals
    obtain ⟨hV, hrest, hPr, hbits⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      exact .inr (.inr ha)) keep1_1 hT1.1
    have hq := hret1_30
    rw [gcQ] at hq
    simp only [GrindCheck.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      Layouts.ResultUnit.Ok.tag, hbits] at hq
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hh := heap_call hret1_14 hnM hlim fun a ha => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      have := tr_out_ge hC.tO hT ha; omega
    have hnot : ∀ a : Word, top.toNat - 720 ≤ a.toNat → a.toNat < top.toNat →
        ¬ (InRange (regs .x11) Layouts.Sponge.byteSize a ∨
          a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) := fun a h1 h2 h =>
      frame_not_tr hC.tO hlim hnx h1 h2 h
    have hPr1 := prv_keep hPr (prv_live hPr hV) hh.2
      (rd (top + 18446744073709550944#64) (by tn) fun h => hnot (top + 18446744073709550944#64) (by tn) (by tn)
        (gc_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h))
      (rd (top + 18446744073709550952#64) (by tn) fun h => hnot (top + 18446744073709550952#64) (by tn) (by tn)
        (gc_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h))
    have hV1 : ProdV env top m1 := vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide)
      (by omega) hret1_14.1 rd fun a h1 h2 h => hnot a (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
        (by omega) (gc_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h)
    simp only [StateT.run] at hq
  all_goals
    rcases hg : Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46)) t1 with _ | ⟨⟨⟩, t2⟩ <;>
      rw [hg] at hq
  · exact absurd hc hq
  · exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩, pr, t2,
      ⟨hrest.1.trans (run_gc_some (by rw [StateT.run, hg])), hq.2⟩, hPr1⟩
  · exact herr _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, hrest.1.trans (run_gc_none (by rw [StateT.run, hg]))⟩
  · exact absurd hq.1 hc

set_option rv_sym.heap true in
/-- **The sample with values** (instructions 168 to 171) through `SmF`: `s` in `s5` and `a1`, the transcript's sponge
    sampled, the rest `afterSample pr s`. -/
theorem p336W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need) (hsa : SmF env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, H1 env ret top regs m R M ∧ V344 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 344, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, H1 env ret top regs m R M ∧ V336 env top regs M t c →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, pr, t2, hrest, hPr⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsT := hB.2.1.1
  have hoS := hB.2.2.1.sponge
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hsP := sm_pre hrest.2 (top := top + 18446744073709550896#64) (by omega) hC.tO.1.2
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hrest hPr)))
  clear hB hV hrest hPr
  rv_symT hp stop [344] with [hL, hlim] using [smW hsa t2.sponge]
  · exact hsT.2.2.2
  · exact hsP _ (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
  obtain ⟨hB, hV, hrest, hPr⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_21 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
    exact .inr (.inr (.inl ha))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  have hq := hret1_20
  rw [smQ] at hq
  simp only [Sample.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hh := heap_call hret1_14 hnM hlim fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
    have := tr_out_ge hC.tO hT (.inl ha); omega
  have hnot : ∀ a : Word, top.toNat - 720 ≤ a.toNat → a.toNat < top.toNat →
      ¬ InRange (regs .x11) Layouts.Sponge.byteSize a := fun a h1 h2 h =>
    frame_not_tr hC.tO hlim hnx h1 h2 (.inl h)
  have hT3 := hrest.2.through (top := top) (s := t2.sponge.sample.2) (by rw [BitVec.add_zero]; exact hq.2.2)
    hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hh.1 hnM (by omega) fun b hb hb' => by
      rcases hb' with hb' | hb'
      · exact hh.2 b hb'
      · exact rd b (by omega) fun h => hb (by
          simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h25] using h)
  have hPr1 := prv_keep hPr (prv_live hPr hV) hh.2
    (rd (top + 18446744073709550944#64) (by tn) fun h => hnot (top + 18446744073709550944#64) (by tn) (by tn) (by
      simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h25] using h))
    (rd (top + 18446744073709550952#64) (by tn) fun h => hnot (top + 18446744073709550952#64) (by tn) (by tn) (by
      simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h25] using h))
  have hV1 : ProdV env top m1 := vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide)
    (by omega) hret1_14.1 rd fun a h1 h2 h => hnot a (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
      (by omega) (by
        simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h25] using h)
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩, pr, _, t2.sponge.sample.1,
    ⟨hrest.1.trans run_sample, hT3⟩, hPr1, hq.1, hq.2.1⟩

set_option rv_sym.heap true in
/-- **`instance_weights(s)` with values** (instructions 172 to 177) through `InstanceWeightsW.FnT`: `mu` at
    `sp + 0x40`. -/
theorem p344W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI : Nat} (hnI : 720 + needI ≤ need)
    (hiw : InstanceWeightsW.FnT env p L.instanceWeights.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, HM env ret top regs m R M ∧ V356 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 356, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, H1 env ret top regs m R M ∧ V344 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 344, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, pr, t3, s, hrest, hPr, h21, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hrest hPr)))
  have hS := fun (_ : True) => And.intro h21 h11
  clear hB hV hrest hPr h21 h11
  rv_symT hp stop [356] with [hL, hlim] using [iwW hiw s]
  · obtain ⟨h21, h11⟩ := hS trivial
    rw [iwS]
    simp only [Spec.Keccak.InstanceWeights.Pre, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    refine ⟨h21, h11, ?_, ?_⟩
    · rv_closeT
    · rv_closeT
  obtain ⟨hB, hV, hrest, hPr⟩ := hX.down
  have hio : ∀ r a, Spec.Keccak.InstanceWeights.Out r M a → r .x10 = top + 18446744073709550960#64 →
      (top.toNat - 656 ≤ a.toNat ∧ a.toNat < top.toNat - 656 + 24) ∧
        (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := fun r a ha h10 => by
    unfold Spec.Keccak.InstanceWeights.Out at ha
    rw [h10] at ha
    exact slot_in (by decide) (by decide) (by decide) (by omega) ha
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (hio _ a ha (by rg)).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (hio _ a ha (by rg)).2)
  have hh := heap_call hret1_14 hnM hlim fun a ha => (hio _ a ha (by rg)).2.1
  have hV1 : ProdV env top m1 := by
    refine vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    have := (hio _ a h (by rg)).1
    omega
  have hq := hret1_24
  rw [iwQ] at hq
  simp only [Spec.Keccak.InstanceWeights.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  obtain ⟨ptr, cap, hv, hfr⟩ := hq
  have hlen := hv.len_le
  simp only [List.length_map] at hlen
  refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, pr, t3, s,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 rd fun a ha => ⟨(hio _ a ha (by rg)).2.1, by
      have := (hio _ a ha (by rg)).2.2; omega⟩⟩,
    prv_keep hPr (prv_live hPr hV) hh.2
      (rd (top + 18446744073709550944#64) (by tn) fun h => by
        have := (hio _ _ h (by rg)).1
        have e : (top + 18446744073709550944#64).toNat = top.toNat - 672 := by tn
        omega)
      (rd (top + 18446744073709550952#64) (by tn) fun h => by
        have := (hio _ _ h (by rg)).1
        have e : (top + 18446744073709550952#64).toNat = top.toNat - 664 := by tn
        omega), (hS trivial).1, (hS trivial).2, ⟨ptr, cap, hv, ?_⟩⟩
  · unfold Env.Fresh at hfr; unfold Env.Live
    simp only [List.length_map, Layouts.E.byteSize] at hfr ⊢
    omega

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e328W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e328W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p306W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p306W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p314W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p314W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p336W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p336W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p344W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p344W
