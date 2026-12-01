/-
  Rv64mc.Proof.Keccak.OpenB

  `verifier::keccak::open(transcript, shape, claim, first, count, value)` never aborts (`specB`): from `PreB`
  (`OpenT.PreT`, no ground challenge waiting, the stream `Placed`, `8 < depth ≤ 12` so `slot_bits = 6`, `4 ≤
  log_steps` with the claim's point of `log_steps - 3` elements, the claim's weights `1600`, `first + count ≤ 2`,
  `Fits` of `opBudget`) it returns with `PostB` (`OpenT.PostT`; unless `Err`, the slot's challenges of `6` elements
  and no ground challenge waiting), writing at most `OpenT.Out` besides what it allocates. The facts are what the
  code's two bounds checks and its slice check read and what `verify_keccak` reads after it.

  `totalB` composes the parts after the prologue (`OpenB.Head`, `OpenB.Head2`, `OpenB.Fin`, the loop nest
  `OpenB.Loop`); the prologue's ladder on `depth` reaches the call with `slot_bits = 6` only. `preB_lower` and
  `within` give its heap use.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `totalB`, `claim_placed`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Keccak.OpenB.Fin

namespace Rv64mc.Proof.Keccak.OpenB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Keccak.OpenT (Ctx CntW)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- **The precondition with no abort**: `OpenT.PreT`, no ground challenge waiting, the stream `Placed`, `8 < depth ≤
    12` (`a3`, so `slot_bits = 6`), `4 ≤ log_steps` (`a2`) with the claim's point of `log_steps - 3` elements, the
    claim's weights `1600`, `first + count ≤ 2` (`a5`, `a6`), `Fits` of `opBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  OpenT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧ StreamPlaced env m (regs .x11) ∧
    8 < (regs .x13).toNat ∧ (regs .x13).toNat ≤ 12 ∧ 4 ≤ (regs .x12).toNat ∧
    (m.getMem (regs .x14 + 40#64)).toNat + 3 = (regs .x12).toNat ∧ (m.getMem (regs .x14 + 64#64)).toNat = 1600 ∧
    (regs .x15).toNat + (regs .x16).toNat ≤ 2 ∧ Fits env opBudget regs m

/-- **`keccak::open` with no abort**: `PreB` to `PostB`, writing at most `OpenT.Out` besides what it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) OpenT.Out

set_option rv_sym.heap true in
/-- **`keccak::open` never aborts** under `PreB`: the prologue (the slot's bits `6`), then the parts. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE needC needF needK needS needP needM needY : Nat}
    (hnE : 1296 + needE ≤ need) (hnC : 1296 + needC ≤ need) (hnF : 1296 + needF ≤ need)
    (hnK : 1296 + needK ≤ need) (hnS : 1296 + needS ≤ need) (hnP : 1296 + needP ≤ need)
    (hnM : 1296 + needM ≤ need) (hnY : 1296 + needY ≤ need)
    (hfe : FeoW env p L.fromElemGlobal.idx needE) (hsc : ScW env p L.sumcheck.idx needC)
    (hsf : Aborts env p L.sliceIndexFail.idx needF) (hek : EkW env p L.eqKernel.idx needK)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY) :
    specB env p i need := by
  rv_autoT hp stop [90] with [hL, (by omega : env.stackLimit.toNat + 1296 ≤ top.toNat)]
  -- the slot's bits: only `8 < depth ≤ 12` (the third path, `a2 = 6`) is reached
  pick_goal 3
  · have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
      hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
      ⟨hpre_25, hpre_26, ⟨hpre_27, ⟨hpre_28, hpre_29, hpre_30, hpre_31⟩, hpre_32⟩,
        ⟨hpre_33, ⟨hpre_34, hpre_35, hpre_36, hpre_37⟩, hpre_38⟩,
        ⟨hpre_39, ⟨hpre_40, hpre_41, hpre_42, hpre_43⟩, hpre_44⟩⟩,
      ⟨hpre_45, hpre_46⟩, hpre_47, hpre_48⟩
    clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18
      hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31
      hpre_32 hpre_33 hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40 hpre_41 hpre_42 hpre_43 hpre_44
      hpre_45 hpre_46 hpre_47 hpre_48
    have hn : 1296 ≤ need := by omega
    have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
    have hCB : CtxB env regs m :=
      ⟨hpre_50, hpre_51, hpre_52, hpre_53, hpre_54, hpre_55, hpre_56, by unfold opBudget at hpre_57; exact hpre_57⟩
    clear hpre_50 hpre_51 hpre_52 hpre_53 hpre_54 hpre_55 hpre_56 hpre_57
    have hk' : ∀ r' m', HoldsT.post env (OpenT.PostT env) OpenT.Out ret top regs m r' m' → PostX regs m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ :=
      fun r' m' ⟨⟨ha, hf, hs, hP⟩, hc⟩ hx => hk r' m' ⟨⟨ha, hf, hs, hP, hx⟩, hc⟩
    have hret := ret_okB env p i L hp hk' hpre_3 hn hpre_58 hpre_59 hpre_2
    have hfin := p326B env p i L hp hL hnY hmc hpre_3 hpre_58 hpre_59 hC
      (p338B env p i L hp hlim hpre_58 hpre_59 hC hret)
    have hout := outerB env p i L hp hL hnM hnP hmul hpb hstop hpre_3 hpre_58 hpre_59 hC hfin
    have h90 := p90B env p i L hp hL hnE hfe hpre_3 hpre_58 hpre_59 hC hCB
      (p98B env p i L hp hL hnC hsc hpre_3 hpre_58 hpre_59 hC hCB (e360B env p i L hp hlim hpre_59 hC hret)
        (p126B env p i L hp hL hnF hsf hstop hpre_3 hpre_58 hpre_59 hC hCB
          (p136B env p i L hp hL hnK hek hpre_3 hpre_58 hpre_59 hC hCB
            (p158B env p i L hp hL hnK hek hpre_3 hpre_58 hpre_59 hC hCB
              (p172B env p i L hp hL hnS hms hpre_3 hpre_58 hpre_59 hC
                (p182B env p i L hp hlim hpre_58 hpre_59 hC hfin
                  (p194B env p i L hp hlim hpre_58 hpre_59 hC hCB fun R M h => hout _ R M ⟨_, h, rfl⟩)))))))
    have hx11 : (regs .x11).toNat + 1296 < top.toNat ∨ top.toNat ≤ (regs .x11).toNat := by
      have hlay := env.layout
      have h1 := hC.tO.1.1
      simp only [Layouts.Transcript.byteSize] at h1
      omega
    have htop : 1296 ≤ top.toNat := by omega
    refine h90 _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
    iterate 10 · rv_closeT
    · simp only [Runtime.SavedT.Saved]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
    · simp (disch := decide) only [CntW, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rfl
    · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := first | decide | exact htop | exact hx11) only [OpenT.getMem_setMem_frame]
      exact hpre_49
    · simp (disch := first | exact hlim | decide) only [OpenT.next_setMem_frame]
      exact le_refl _
  all_goals
    exfalso
    first
    | (have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
    | (have := BitVec.le_def.1 hc_3; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)

/-- A header of `24` bytes at `c + k` (`k + 24 ≤ 88`) of a claim `Placed` with it. -/
theorem claim_placed {env : Env} {m : MachineState} {c : Word} {k : Nat} (h : Runtime.WinB.Placed env m c 88)
    (h88 : c.toNat + 88 < 2 ^ 64) (hk : k + 24 ≤ 88) :
    Runtime.WinB.Placed env m (c + BitVec.ofNat 64 k) Layouts.Vec.byteSize := by
  have e : (c + BitVec.ofNat 64 k).toNat = c.toNat + k := toNat_add_ofNat (by omega)
  unfold Runtime.WinB.Placed at h ⊢
  simp only [Layouts.Vec.byteSize]
  omega

/-- `PreB` at the heap end `hE = NEXT + opBudget`: the transcript, the result and the claim owned, so `Placed`
    (`TranscriptAtT.lower`, `InWin.lower`, `VecT.lower`); the other conjuncts read no heap end. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + opBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hw, ha, hos, hA1, hA2, ⟨hcw, hca, hv0, hv24, hv48⟩, hoc, hA3, hA4⟩, hg,
    hsp, h1, h2, h3, h4, h5, h6, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have pc := Multilinear.OwnSliceB.placed_of_owned hoc hlim
  have p0 : Runtime.WinB.Placed env m (regs .x14) Layouts.Vec.byteSize := by
    have := claim_placed (k := 0) pc hoc.2 (by decide)
    rwa [BitVec.add_zero] at this
  refine ⟨⟨Transcript.TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hos, hA1, hA2,
    ⟨Runtime.WinB.InWin.lower hcw pc hn hge, hca, Runtime.WinB.VecT.lower hv0 p0 hn hge,
      Runtime.WinB.VecT.lower hv24 (claim_placed (k := 24) pc hoc.2 (by decide)) hn hge,
      Runtime.WinB.VecT.lower hv48 (claim_placed (k := 48) pc hoc.2 (by decide)) hn hge⟩, hoc, hA3, hA4⟩,
    hg, hsp, h1, h2, h3, h4, h5, h6, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`keccak::open`'s heap use**: `NEXT` at most `opBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + opBudget regs m)
      OpenT.Out :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Keccak.OpenB

/-- info: 'Rv64mc.Proof.Keccak.OpenB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenB.totalB
