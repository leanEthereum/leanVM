/-
  Rv64mc.Proof.Transcript.SumcheckW.Inv

  The invariants of `sumcheck`'s functional proof (`SumcheckW`), each the functional half beside a `SumcheckT`
  invariant, and the facts their parts share.

  * `LW` at the loop's head (`j` rounds done): the count in `s2`, the mirror's run reduced to `Rest` from the point
    `pts` (in the challenges' buffer `s4`) and the claim (in `s6`, `s5`), the transcript at the round's state, which
    reads the entry's proof.
  * `PW` after the round polynomial: the run reduced past this round (the challenge is the sponge's), the
    transcript at the polynomial's state, the polynomial at `s6` with its length in `s5`, above the challenges'
    buffer unless empty.
  * `SW` after the sample: the same with the transcript's sponge sampled and the challenge's limbs in `s7`, `s8`.
  * `FW` at the final stores: the run's result, the point in the challenges' buffer, the claim, the transcript.

  ## Main definitions

  * `Run0`, `LW`, `PW`, `SW`, `FW`

  ## Main results

  * `n_eq`, `proof_safe`, `rp_pre`, `poly_of`, `heap_call`, `elist_call`
-/

import Rv64mc.Proof.Transcript.SumcheckW.Calls

namespace Rv64mc.Proof.Transcript.SumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SumcheckT (BaseM LInv PInv FInv)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The mirror's run from the entry's registers. -/
abbrev Run0 (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word) :
    Option ((List E × E) × Model.TState) :=
  (Model.TM.sumcheck claim (regs .x14).toNat eqs).run t

/-- The loop's head, `j` rounds done. -/
def LW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x18 = regs .x14 ∧ ∃ (pts : List E) (cl : E) (tj : Model.TState),
    Run0 t claim eqs regs = Rest (regs .x14).toNat eqs j pts cl tj ∧
    pts.length = j ∧ R .x22 = (Model.limbs cl).1 ∧ R .x21 = (Model.limbs cl).2 ∧
    TranscriptAt env M (regs .x11) tj ∧ tj.proof = t.proof ∧ EListAt M (R .x20) (pts.map Model.limbs)

/-- After round `j`'s polynomial `poly`, the transcript at `t1`. -/
def PW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x18 = regs .x14 ∧ ∃ (pts poly : List E) (t1 : Model.TState),
    Run0 t claim eqs regs = Rest (regs .x14).toNat eqs (j + 1)
      (pts ++ [t1.sponge.sample.1]) (Model.polyEvalRust poly t1.sponge.sample.1)
      { t1 with sponge := t1.sponge.sample.2 } ∧
    pts.length = j ∧ TranscriptAt env M (regs .x11) t1 ∧ t1.proof = t.proof ∧
    EListAt M (R .x20) (pts.map Model.limbs) ∧ EListAt M (R .x22) (poly.map Model.limbs) ∧
    R .x21 = BitVec.ofNat 64 poly.length ∧
    (poly = [] ∨ (R .x20).toNat + 16 * (regs .x16).toNat ≤ (R .x22).toNat ∧ env.Live M (R .x22) (16 * poly.length))

/-- After round `j`'s sample: `PW` with the sponge sampled, the challenge in `s7`, `s8`. -/
def SW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x18 = regs .x14 ∧ ∃ (pts poly : List E) (t1 : Model.TState),
    Run0 t claim eqs regs = Rest (regs .x14).toNat eqs (j + 1)
      (pts ++ [t1.sponge.sample.1]) (Model.polyEvalRust poly t1.sponge.sample.1)
      { t1 with sponge := t1.sponge.sample.2 } ∧
    pts.length = j ∧ TranscriptAt env M (regs .x11) { t1 with sponge := t1.sponge.sample.2 } ∧ t1.proof = t.proof ∧
    EListAt M (R .x20) (pts.map Model.limbs) ∧ EListAt M (R .x22) (poly.map Model.limbs) ∧
    R .x21 = BitVec.ofNat 64 poly.length ∧
    (poly = [] ∨ (R .x20).toNat + 16 * (regs .x16).toNat ≤ (R .x22).toNat ∧ env.Live M (R .x22) (16 * poly.length)) ∧
    R .x23 = (Model.limbs t1.sponge.sample.1).1 ∧ R .x24 = (Model.limbs t1.sponge.sample.1).2

/-- At the final stores: the run's result `(pts, cl)` and `tn`, the point in the challenges' buffer (allocated since
    the entry unless its capacity is zero), the claim in `s6`, `s5`, the transcript at `tn`. -/
def FW (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word) (m : MachineState)
    (top : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ (pts : List E) (cl : E) (tn : Model.TState), Run0 t claim eqs regs = some ((pts, cl), tn) ∧
    pts.length = (regs .x16).toNat ∧
    R .x22 = (Model.limbs cl).1 ∧ R .x21 = (Model.limbs cl).2 ∧ TranscriptAt env M (regs .x11) tn ∧
    tn.proof = t.proof ∧ EListAt M (M.getMem (top + 18446744073709551472#64)) (pts.map Model.limbs) ∧
    (M.getMem (top + 18446744073709551464#64) = 0#64 ∨
      (env.next m).toNat ≤ (M.getMem (top + 18446744073709551472#64)).toNat)

/-- The count of rounds is the equality factors'. -/
theorem n_eq {env : Env} {regs : Reg → Word} {m : MachineState} {t : Model.TState} {claim : E}
    {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) : (regs .x16).toNat = eqs.length := by
  obtain ⟨-, -, -, -, ⟨h16, hlt, -⟩, -⟩ := hS
  simp only [Layouts.OptionE.byteSize] at hlt
  rw [h16, BitVec.toNat_ofNat]
  omega

/-- The proof the transcript reads is safe from a call at or below the entry's stack pointer. -/
theorem proof_safe {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}
    {claim : E} {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hB : BaseM env ret top regs m M) {sp : Word} (hsp : sp.toNat ≤ top.toNat) :
    ProofSafe env M sp (regs .x11) := by
  have hq := hS.2.1.2.2.1
  rw [h2] at hq
  have hpa : proofAddr M (regs .x11) = proofAddr m (regs .x11) := hB.2.2.2.1
  unfold ProofSafe at hq ⊢
  rw [hpa]
  have := hB.1.1.1
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; omega)
  · exact .inr (by omega)

/-- **`sumcheck_round_poly`'s functional precondition at round `j`**: the transcript at `tj`, the slot `sp + 0x20`
    in the frame, the claim's limbs, the `j`-th equality factor (`opt_re`), in the heap or the static data, so off
    the stack. -/
theorem rp_pre {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t tj : Model.TState}
    {claim cl : E} {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hT : TranscriptAt env M (regs .x11) tj) {j : Nat} (hj : j < eqs.length) (r : Reg → Word)
    (r2 : r .x2 = top + 18446744073709551456#64) (r10 : r .x10 = top + 18446744073709551488#64)
    (r11 : r .x11 = regs .x11) (r13 : r .x13 = (Model.limbs cl).1) (r14 : r .x14 = (Model.limbs cl).2)
    (r15 : r .x15 = regs .x15 + BitVec.ofNat 64 (24 * j)) :
    SumcheckRoundPolyW.PreSS env tj cl eqs[j] r M := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have hs : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have hf := hB.1.1
  have hnM := hf.2.1
  have hO := opt_re hS h2 (by omega) hf hj
  have hPS := proof_safe hS h2 hB (sp := top + 18446744073709551456#64) (by omega)
  have hpa : proofAddr M (regs .x11) = proofAddr m (regs .x11) := hB.2.2.2.1
  obtain ⟨-, ⟨⟨hta, hT2⟩, -, hq, -⟩, -, -, ⟨-, hlt, -⟩, hw⟩ := hS
  rw [h2] at hta hq
  simp only [Layouts.OptionE.byteSize, Layouts.Transcript.byteSize] at hlt hw hT2
  have e : (regs .x15 + BitVec.ofNat 64 (24 * j)).toNat = (regs .x15).toNat + 24 * j := toNat_add_ofNat (by omega)
  rw [SumcheckRoundPolyW.preSS]
  unfold SumcheckRoundPoly.PreS NextScalar.SlotArgs OffStack
  rw [r2, r10, r11, r13, r14, r15]
  simp only [Layouts.ResultVecE.byteSize]
  refine ⟨hT, ⟨⟨by omega, hT2⟩, ⟨by omega, by omega⟩, hPS, .inl (by omega), ?_⟩, trivial, trivial, hO, .inl ?_,
    by rw [e]; simp only [Layouts.OptionE.byteSize]; omega⟩
  · unfold Apart
    rw [hpa]
    unfold ProofSafe at hq
    rcases hq with hq | hq
    · unfold Env.Live at hq; have := hf.1; exact .inr (by omega)
    · exact .inl (by omega)
  · rw [e]
    simp only [Layouts.OptionE.byteSize]
    rcases hw with hw | hw
    · unfold Env.Live at hw; have := hf.1; omega
    · unfold InStatic at hw; omega

/-- **The polynomial `sumcheck_round_poly` returned**, read off the slot at `sp + 0x20` (`FreshVecE`): its buffer
    holds it, its length the polynomial's, fresh since `M` unless it has no capacity, and the tag not the niche. -/
theorem poly_of {env : Env} {M M' : MachineState} {top : Word} {poly : List E}
    (h : Spec.Multilinear.FreshVecE env M M' (top + 18446744073709551488#64) poly) :
    EListAt M' (M'.getMem (top + 18446744073709551496#64)) (poly.map Model.limbs) ∧
      M'.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 poly.length ∧
      (poly = [] ∨ (env.next M).toNat ≤ (M'.getMem (top + 18446744073709551496#64)).toNat ∧
        env.Live M' (M'.getMem (top + 18446744073709551496#64)) (16 * poly.length)) ∧
      (M'.getMem (top + 18446744073709551488#64)).toNat < 2 ^ 63 := by
  obtain ⟨ptr, cap, hv, hfr⟩ := h
  obtain ⟨hp, hc, hl, hle, hclt, he⟩ := hv
  have e8 : vecPtr M' (top + 18446744073709551488#64) = M'.getMem (top + 18446744073709551496#64) := by
    rw [vecPtr, BitVec.add_assoc]; rfl
  have e16 : vecLen M' (top + 18446744073709551488#64) = M'.getMem (top + 18446744073709551504#64) := by
    rw [vecLen, BitVec.add_assoc]; rfl
  have e0 : vecCap M' (top + 18446744073709551488#64) = M'.getMem (top + 18446744073709551488#64) := by
    rw [vecCap]; simp [Layouts.Vec.cap]
  rw [e8] at hp
  rw [e16] at hl
  rw [e0] at hc
  simp only [List.length_map] at hl he hle
  refine ⟨hp ▸ he, hl, ?_, by rw [hc, BitVec.toNat_ofNat]; omega⟩
  rcases hfr with h0 | ⟨h1, h2⟩
  · exact .inl (List.eq_nil_of_length_eq_zero (by omega))
  · simp only [Layouts.E.byteSize] at h2
    exact .inr ⟨hp ▸ h1, by unfold Env.Live; rw [hp]; omega⟩

/-- A call whose `out` lies at or above the stack's limit keeps the heap. -/
theorem heap_call {env : Env} {M X : MachineState} {top : Word} {out : Word → Prop} (hf : env.Frame top out M X)
    (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat) : HeapKept env M X :=
  HeapKept.of_frame hf (le_trans hf.1 hf.2.1) fun b h => by
    have := hout b h; have := env.layout; have := hf.1; have := hf.2.1; omega

/-- `E`s allocated before a call whose `out` lies at or above the stack's limit, kept. -/
theorem elist_call {env : Env} {M X : MachineState} {top q : Word} {out : Word → Prop} {es : List (Word × Word)}
    (hf : env.Frame top out M X) (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat) (he : EListAt M q es)
    (hl : es = [] ∨ q.toNat + 16 * es.length ≤ (env.next M).toNat) : EListAt X q es := by
  rcases hl with h0 | hl
  · subst h0; exact ⟨he.1, fun k hk => absurd hk (by simp)⟩
  · exact keepEList (heap_call hf hout) he (by unfold Env.Live; simp only [Layouts.E.byteSize]; omega)

end Rv64mc.Proof.Transcript.SumcheckW
