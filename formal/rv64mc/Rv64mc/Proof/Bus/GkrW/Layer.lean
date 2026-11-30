/-
  Rv64mc.Proof.Bus.GkrW.Layer

  The mirror's layer as the head and the children of `verify_gkr_grand_products` run it, and what the functional
  parts share of memory.

  * `RestL layer k tj`: `k` then the rest of the layer loop, run from `tj`; split at a bind (`restL_bind`).
  * The head: the grind of `0` bits keeps the state (`gb_zero`), so the loop's step is the sample then
    `afterSample` (`head_run`); `sumcheck` then `afterSumcheck` (`afterSample_run`).
  * The children: `chRest j cs`, the `j` children still to read after `cs`, then `afterChildren` (`chRest_three`,
    `chRest_succ`).
  * Memory: the entry's heap and proof kept by every memory `BaseM` reaches (`anchorG`), the transcript rebuilt from
    its words and the entry's proof (`trK`), the proof safe from a call below the frame (`psG`).

  ## Main definitions

  * `RestL`, `chRest`, `Ent`

  ## Main results

  * `restL_bind`, `gb_zero`, `head_run`, `afterSample_run`, `chRest_three`, `chRest_succ`, `sumcheck_proof`,
    `nextScalars_proof'`, `anchorG`, `trK`, `psG`
-/

import Rv64mc.Proof.Bus.GkrW.Defs
import Rv64mc.Proof.Transcript.SumcheckW.Calls

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Model

/-! ## The mirror -/

/-- `k`, then the rest of the layer loop from what it returns, run from `tj`. -/
def RestL (layer : ℕ) (k : TM (List E × List E)) (tj : TState) : Option ((List E × List E) × TState) :=
  (k >>= fun r => gkrLoopRust (layer - stepOf layer) r.1 r.2).run tj

theorem restL_bind {α : Type} {layer : ℕ} (k1 : TM α) (k2 : α → TM (List E × List E)) (tj : TState) :
    RestL layer (k1 >>= k2) tj = match k1.run tj with
      | none => none
      | some (a, t') => RestL layer (k2 a) t' := by
  simp only [RestL, StateT.run, bind, StateT.bind]
  cases k1 tj with
  | none => rfl
  | some r => rfl

/-- The head's grind is of `0` bits. -/
theorem gb_zero : grindingBitsRust (BitVec.ofNat 128 (3 - 1)) = 0 := by
  rw [grindingBitsRust_ofNat (by norm_num)]
  unfold LeanVM.Protocol.Compile.grindingBits LeanVM.Protocol.Compile.securityBits
  split
  · rfl
  · have : (3 - 1 - 1).log2 < 3 := (Nat.log2_lt (by decide)).2 (by decide)
    omega

/-- **The loop's step from its head**: the grind keeps the state, the combiner is the sponge's sample. -/
theorem head_run {layer : ℕ} (hl : 0 < layer) (vs pt : List E) (tj : TState) :
    (gkrLoopRust layer vs pt).run tj =
      RestL layer (afterSample layer vs pt tj.sponge.sample.1) { tj with sponge := tj.sponge.sample.2 } := by
  rw [gkrLoop_pos hl, gkrStep_eq, gb_zero]
  rfl

/-- **`sumcheck`, then the rest of the layer.** -/
theorem afterSample_run (layer : ℕ) (vs pt : List E) (cb : E) (ts : TState) :
    RestL layer (afterSample layer vs pt cb) ts =
      match (TM.sumcheck (polyEvalRust vs cb) ((1 <<< stepOf layer) + 1) (pt.map some)).run ts with
      | none => none
      | some ((x, cl), t2) => RestL layer (afterSumcheck layer cb cl x) t2 := by
  unfold afterSample
  rw [restL_bind]
  rcases (TM.sumcheck (polyEvalRust vs cb) ((1 <<< stepOf layer) + 1) (pt.map some)).run ts with _ | ⟨⟨x, cl⟩, t2⟩
  · rfl
  · rfl

/-- The `j` children still to read after `cs`, then `afterChildren`. -/
def chRest (layer : ℕ) (cb cl : E) (x : List E) : ℕ → List (List E) → TM (List E × List E)
  | 0, cs => afterChildren layer cb cl x cs
  | j + 1, cs => TM.nextScalars (1 <<< stepOf layer) >>= fun c => chRest layer cb cl x j (cs ++ [c])

theorem chRest_three (layer : ℕ) (cb cl : E) (x : List E) :
    afterSumcheck layer cb cl x = chRest layer cb cl x 3 [] := rfl

theorem chRest_succ (layer : ℕ) (cb cl : E) (x : List E) (j : ℕ) (cs : List (List E)) (tk : TState) :
    RestL layer (chRest layer cb cl x (j + 1) cs) tk =
      match (TM.nextScalars (1 <<< stepOf layer)).run tk with
      | none => none
      | some (c, t') => RestL layer (chRest layer cb cl x j (cs ++ [c])) t' := by
  show RestL layer (TM.nextScalars (1 <<< stepOf layer) >>= fun c => chRest layer cb cl x j (cs ++ [c])) tk = _
  rw [restL_bind]
  rcases (TM.nextScalars (1 <<< stepOf layer)).run tk with _ | ⟨c, t'⟩ <;> rfl

theorem nextScalars_proof' {n : ℕ} {t t' : TState} {xs : List E} (h : (TM.nextScalars n).run t = some (xs, t')) :
    t'.proof = t.proof :=
  Transcript.SumcheckW.nextScalars_proof n h

/-- **`sumcheck` keeps the proof** the transcript reads. -/
theorem sumcheck_proof {c : ℕ} {eqs : List (Option E)} {claim : E} {t t' : TState} {r : List E × E}
    (h : (TM.sumcheck claim c eqs).run t = some (r, t')) : t'.proof = t.proof := by
  rw [Transcript.SumcheckW.rest_zero] at h
  suffices ∀ n j pts cl tj, eqs.length - j = n → Transcript.SumcheckW.Rest c eqs j pts cl tj = some (r, t') →
      t'.proof = tj.proof from this _ 0 [] claim t rfl h
  intro n
  induction n with
  | zero =>
    intro j pts cl tj hn h
    rw [Transcript.SumcheckW.rest_end (by omega)] at h
    cases h; rfl
  | succ n ih =>
    intro j pts cl tj hn h
    have hj : j < eqs.length := by omega
    cases h1 : (TM.sumcheckRoundPoly c cl eqs[j]).run tj with
    | none => rw [Transcript.SumcheckW.rest_err hj h1] at h; cases h
    | some r1 =>
      obtain ⟨poly, t1⟩ := r1
      rw [Transcript.SumcheckW.rest_step hj h1] at h
      rw [ih _ _ _ _ (by omega) h]
      have := Transcript.SumcheckW.rp_proof h1
      exact this

/-- The step word `2 - (layer & 1)` the code stores is `stepOf layer`. -/
theorem stepW (layer : Word) : (2#64 - (layer &&& 1#64)).toNat = stepOf layer.toNat := by
  have ha : (layer &&& 1#64).toNat = layer.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; simp only [BitVec.toNat_ofNat]; omega), ha]
  unfold stepOf
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- The count the code computes from the step word: `1 << stepOf layer`. -/
theorem cntW_eq (layer : Word) :
    (1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat).toNat = 1 <<< stepOf layer.toNat := by
  have h := stepW layer
  have hs : stepOf layer.toNat = 1 ∨ stepOf layer.toNat = 2 := by unfold stepOf; split <;> simp
  rcases hs with hs | hs <;> rw [hs] at h ⊢
  · rw [show 2#64 - (layer &&& 1#64) = 1#64 from BitVec.eq_of_toNat_eq h]; rfl
  · rw [show 2#64 - (layer &&& 1#64) = 2#64 from BitVec.eq_of_toNat_eq h]; rfl

/-- `sumcheck`'s count as the code computes it: `(1 << stepOf layer) + 1`. -/
theorem cnt_eq (layer : Word) :
    (1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat + 1#64).toNat = (1 <<< stepOf layer.toNat) + 1 := by
  have h := cntW_eq layer
  have hs : 1 <<< stepOf layer.toNat ≤ 4 := by unfold stepOf; split <;> decide
  rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]
  omega

/-! ## Memory -/

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t : TState}

/-- The entry's facts the functional parts read: the spec's precondition, the stack pointer `top`. -/
def Ent (env : Env) (t : TState) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Bus.VerifyGkr.Pre env t regs m ∧ regs .x2 = top

theorem Ent.x12 (h : Ent env t top regs m) :
    top.toNat ≤ (regs .x12).toNat ∧ (regs .x12).toNat + 360 < 2 ^ 64 := by
  have := h.1.2.1
  rw [h.2] at this
  exact this

/-- `GkrT.Out` lies at or above `top`. -/
theorem out_above (h : Ent env t top regs m) {b : Word} (hb : GkrT.Out regs m b) : top.toNat ≤ b.toNat := by
  have h10 := h.1.2.2.1
  have h12 := h.1.2.1
  rw [h.2] at h10 h12
  unfold InFrame at h10 h12
  simp only [Layouts.ResultGkr.byteSize, Layouts.Transcript.byteSize] at h10 h12
  rcases hb with hb | hb | hb
  · unfold InRange at hb; omega
  · unfold InRange at hb; simp only [Layouts.Sponge.byteSize] at hb; omega
  · rw [hb, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega

/-- **The entry's heap and proof kept** by a memory `BaseM` reaches. -/
theorem anchorG (h : Ent env t top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : GkrT.BaseM env ret top regs m M) :
    HeapKept env m M ∧ Keeps m M (proofAddr m (regs .x12)) Layouts.Proof.byteSize := by
  have hlay := env.layout
  have hf := hB.1.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hf.1 hf.2.1
  have hh : HeapKept env m M := HeapKept.of_frame hf hnx fun b hb => by have := out_above h hb; omega
  refine ⟨hh, ?_⟩
  obtain ⟨hT, ⟨hT1, h10, hq, hA1, hA2⟩⟩ := h.1
  rw [h.2] at hq hT1 h10
  have hap := hT.proof_apart
  rcases hq with hq | hq
  · exact hh.keeps hq
  · refine Env.Frame.keeps_above hf hlim hq fun b hb hout => ?_
    unfold Apart at hA2 hap
    unfold InRange at hb
    unfold proofAddr at hA2 hb
    unfold InFrame at hT1 h10
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize, Layouts.ResultGkr.byteSize] at hA2 hap hb hT1 h10
    rcases hout with ho | ho | ho
    · unfold InRange at ho; omega
    · unfold InRange at ho; simp only [Layouts.Sponge.byteSize] at ho; omega
    · rw [ho, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at hb
      simp only [Layouts.Transcript.stream_offset] at hb
      omega

/-- **The transcript at `tj` in `M`**, from its words at or above `top` in `M1` and the entry's proof. -/
theorem trK {M1 : MachineState} {tj : TState} (h : Ent env t top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : GkrT.BaseM env ret top regs m M) (hT : TranscriptAt env M1 (regs .x12) tj) (hpf : tj.proof = t.proof)
    (hk : ∀ b : Word, top.toNat ≤ b.toNat → M.getMem b = M1.getMem b) : TranscriptAt env M (regs .x12) tj := by
  obtain ⟨hh, hq⟩ := anchorG h hlim hB
  have hx := h.x12
  refine hT.reproof (by simp only [Layouts.Transcript.byteSize]; omega)
    (fun b hb => hk b (by unfold InRange at hb; omega)) ?_
  have e : M.getMem (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x12) :=
    hB.2.2.2
  rw [e, hpf]
  exact h.1.1.proof.keep hh hq

/-- **The proof is safe** from a call whose stack top is at most `top`. -/
theorem psG (h : Ent env t top regs m) (hB : GkrT.BaseM env ret top regs m M) {sp : Word}
    (hsp : sp.toNat ≤ top.toNat) : ProofSafe env M sp (regs .x12) := by
  have hq := h.1.2.2.2.1
  rw [h.2] at hq
  have hpa : proofAddr M (regs .x12) = proofAddr m (regs .x12) := hB.2.2.2
  unfold ProofSafe at hq ⊢
  rw [hpa]
  have := hB.1.1.1
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; omega)
  · exact .inr (by omega)

/-- A store below `top` keeps every word at or above it. -/
theorem above_set {X : MachineState} {a v : Word} (ha : a.toNat + 8 ≤ top.toNat) :
    ∀ b : Word, top.toNat ≤ b.toNat → (X.setMem a v).getMem b = X.getMem b :=
  fun _ hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

end Rv64mc.Proof.Bus.GkrW
