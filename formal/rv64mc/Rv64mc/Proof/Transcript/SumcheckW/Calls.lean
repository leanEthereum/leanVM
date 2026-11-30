/-
  Rv64mc.Proof.Transcript.SumcheckW.Calls

  What `sumcheck`'s functional proof (`SumcheckW`) takes of its callees, of the Model and of memory.

  * The mirror's run from round `j` on (`Rest`): reduced at the start (`rest_zero`), at the end (`rest_end`), and by a
    round whose polynomial fails (`rest_err`) or succeeds (`rest_step`); a round polynomial keeps the proof
    (`rp_proof`).
  * The callees' functional contracts with their functional halves sealed for the executor: `sumcheck_round_poly`'s
    (`rpW`, over `SumcheckRoundPolyW.FnT`), `Sponge::sample`'s total and partial contracts combined (`SmF`, `smW`),
    `poly_eval`'s value (`peW`, over `PolyEvalOwnT.specT`).
  * Memory: a transcript rebuilt from its own `360` bytes and the entry's proof (`tr_re`), the entry's `eq_factors`
    read in a later memory (`opt_re`), the challenges pushed (`elist_push`).

  ## Main definitions

  * `Rest`, `SmF`, `RpQ`, `SmS`, `SmQ`, `PeS`, `PeQ`

  ## Main results

  * `rest_zero`, `rest_end`, `rest_err`, `rest_step`, `rp_proof`, `rpW`, `smF_of`, `smW`, `peW`,
    `TranscriptAt.reproof`, `anchor`, `tr_reF`, `tr_re`, `keeps_below`, `opt_re`, `elist_push`
-/

import Rv64mc.Proof.Transcript.SumcheckT
import Rv64mc.Proof.Transcript.SumcheckRoundPolyW
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Spec.Transcript.SumcheckS
import Rv64mc.Spec.Multilinear.PolyEval

namespace Rv64mc.Proof.Transcript.SumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

/-! ## The mirror's run, round by round -/

section Run

open Model

/-- The mirror's rounds from round `j` on, from the point `pts` and the claim `cl`, at transcript state `tj`. -/
def Rest (c : ℕ) (eqs : List (Option E)) (j : ℕ) (pts : List E) (cl : E) (tj : TState) :
    Option ((List E × E) × TState) :=
  ((eqs.drop j).foldlM (TM.sumcheckRound c) (pts, cl)).run tj

variable {c : ℕ} {eqs : List (Option E)} {j : ℕ} {pts : List E} {cl : E} {tj : TState}

theorem rest_zero (claim : E) (t : TState) : (TM.sumcheck claim c eqs).run t = Rest c eqs 0 [] claim t := by
  simp only [Rest, List.drop_zero, TM.sumcheck]

theorem rest_end (h : eqs.length ≤ j) : Rest c eqs j pts cl tj = some ((pts, cl), tj) := by
  simp only [Rest, List.drop_eq_nil_of_le h, List.foldlM_nil]
  rfl

theorem rest_err (hj : j < eqs.length) (h : (TM.sumcheckRoundPoly c cl eqs[j]).run tj = none) :
    Rest c eqs j pts cl tj = none := by
  simp only [StateT.run] at h
  simp only [Rest, List.drop_eq_getElem_cons hj, List.foldlM_cons, TM.sumcheckRound, StateT.run, bind,
    StateT.bind, h]
  rfl

theorem rest_step {poly : List E} {t1 : TState} (hj : j < eqs.length)
    (h : (TM.sumcheckRoundPoly c cl eqs[j]).run tj = some (poly, t1)) :
    Rest c eqs j pts cl tj = Rest c eqs (j + 1) (pts ++ [t1.sponge.sample.1])
      (polyEvalRust poly t1.sponge.sample.1) { t1 with sponge := t1.sponge.sample.2 } := by
  simp only [StateT.run] at h
  simp only [Rest, List.drop_eq_getElem_cons hj, List.foldlM_cons, TM.sumcheckRound, StateT.run, bind,
    StateT.bind, h, TM.sample, Pure.pure, StateT.pure]
  rfl

theorem nextScalar_proof {t t' : TState} {x : E} (h : TM.nextScalar.run t = some (x, t')) : t'.proof = t.proof := by
  simp only [TM.nextScalar, StateT.run] at h
  split at h
  · obtain ⟨s, -, hs⟩ := Option.map_eq_some_iff.1 h
    cases hs
    rfl
  · cases h

theorem nextScalars_proof : ∀ (n : ℕ) {t t' : TState} {xs : List E}, (TM.nextScalars n).run t = some (xs, t') →
    t'.proof = t.proof
  | 0, t, t', xs, h => by
    simp only [TM.nextScalars, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | n + 1, t, t', xs, h => by
    simp only [TM.nextScalars, StateT.run, bind, StateT.bind] at h
    cases h1 : TM.nextScalar t with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      cases h2 : TM.nextScalars n r.2 with
      | none => simp only [Option.bind, h2] at h; cases h
      | some r2 =>
        simp only [Option.bind, h2, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2, nextScalars_proof n (t := r.2) h2, nextScalar_proof (x := r.1) h1]

theorem grindCheck_proof {b : ℕ} {t t' : TState} (h : (TM.grindCheck b).run t = some ((), t')) :
    t'.proof = t.proof := by
  simp only [TM.grindCheck, StateT.run] at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · cases h

/-- **A round polynomial keeps the proof** the transcript reads. -/
theorem rp_proof {e : Option E} {poly : List E} {t1 : TState}
    (h : (TM.sumcheckRoundPoly c cl e).run tj = some (poly, t1)) : t1.proof = tj.proof := by
  cases e with
  | none =>
    simp only [TM.sumcheckRoundPoly, StateT.run, bind, StateT.bind] at h
    cases h1 : TM.nextScalar tj with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      cases h2 : TM.nextScalars (usizeSub c 2) r.2 with
      | none => simp only [Option.bind, h2] at h; cases h
      | some r2 =>
        simp only [Option.bind, h2] at h
        cases h3 : TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (usizeAdd (usizeSub c 1) 0))) r2.2 with
        | none => simp only [h3] at h; cases h
        | some r3 =>
          simp only [h3, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2, grindCheck_proof (t := r2.2) h3, nextScalars_proof _ (t := r.2) h2,
            nextScalar_proof (x := r.1) h1]
  | some f =>
    simp only [TM.sumcheckRoundPoly, StateT.run, bind, StateT.bind] at h
    cases h2 : TM.nextScalars (usizeSub c 1) tj with
    | none => rw [h2] at h; cases h
    | some r2 =>
      simp only [Option.bind, h2] at h
      cases h3 : TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (usizeAdd (usizeSub c 1) 1))) r2.2 with
      | none => simp only [h3] at h; cases h
      | some r3 =>
        simp only [h3, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2, grindCheck_proof (t := r2.2) h3, nextScalars_proof _ (t := tj) h2]

end Run

/-! ## The callees' contracts, sealed for the executor -/

/-- `sumcheck_round_poly`'s functional post, sealed. -/
@[irreducible] def RpQ (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SumcheckRoundPoly.Post env t claim eq regs m r' m'

theorem rpQ {env : Env} {t : Model.TState} {claim : E} {eq : Option E} {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} :
    RpQ env t claim eq regs m r' m' ↔ SumcheckRoundPoly.Post env t claim eq regs m r' m' := by unfold RpQ; rfl

theorem rpW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumcheckRoundPolyW.FnT env p i need)
    (t : Model.TState) (claim : E) (eq : Option E) :
    HoldsT env p i need
      (fun regs m => SumcheckRoundPolyT.PreT env regs m ∧ SumcheckRoundPolyW.PreSS env t claim eq regs m)
      (fun regs m r' m' => SumcheckRoundPolyT.PostT env regs m r' m' ∧ RpQ env t claim eq regs m r' m')
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  unfold SumcheckRoundPolyW.PreSS RpQ
  exact h t claim eq

/-- `Sponge::sample`'s total and partial contracts combined. -/
def SmF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r, HoldsT env p i need (fun regs m => SampleT.PreT env regs m ∧ Sample.Pre r regs m)
    (fun regs m r' m' => SampleT.PostT env regs m r' m' ∧ Sample.Post r regs m r' m') Sample.Out
    (Stop := AbortStop)

theorem smF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : SampleT.specT env p i need)
    (hp : Sample.spec env p i need) : SmF env p i need := fun r => ht.of_holds (hp r)

@[irreducible] def SmS (r : Model.SpongeRust) (regs : Reg → Word) (m : MachineState) : Prop := Sample.Pre r regs m
@[irreducible] def SmQ (r : Model.SpongeRust) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Sample.Post r regs m r' m'

theorem smS {r : Model.SpongeRust} {regs : Reg → Word} {m : MachineState} : SmS r regs m ↔ Sample.Pre r regs m := by
  unfold SmS; rfl
theorem smQ {r : Model.SpongeRust} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    SmQ r regs m r' m' ↔ Sample.Post r regs m r' m' := by unfold SmQ; rfl

theorem smW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SmF env p i need) (r : Model.SpongeRust) :
    HoldsT env p i need (fun regs m => SampleT.PreT env regs m ∧ SmS r regs m)
      (fun regs m r' m' => SampleT.PostT env regs m r' m' ∧ SmQ r regs m r' m') Sample.Out (Stop := AbortStop) := by
  unfold SmS SmQ
  exact h r

/-- `poly_eval`'s coefficients and point, sealed. -/
@[irreducible] def PeS (cs : List E) (pt : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  SliceArgs EListAt m (regs .x10) (regs .x11) (cs.map Model.limbs) ∧ regs .x12 = (Model.limbs pt).1 ∧
    regs .x13 = (Model.limbs pt).2
@[irreducible] def PeQ (cs : List E) (pt : E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.PolyEval.Post cs pt regs m r' m'

theorem peS {cs : List E} {pt : E} {regs : Reg → Word} {m : MachineState} :
    PeS cs pt regs m ↔ SliceArgs EListAt m (regs .x10) (regs .x11) (cs.map Model.limbs) ∧
      regs .x12 = (Model.limbs pt).1 ∧ regs .x13 = (Model.limbs pt).2 := by unfold PeS; rfl
theorem peQ {cs : List E} {pt : E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    PeQ cs pt regs m r' m' ↔ Spec.Multilinear.PolyEval.Post cs pt regs m r' m' := by unfold PeQ; rfl

/-- **`poly_eval`'s value** from its second total contract, the slice's ownership as `PolyEvalSafeT` states it. -/
theorem peW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Multilinear.PolyEvalOwnT.specT env p i need)
    (cs : List E) (pt : E) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧ PeS cs pt regs m)
      (PeQ cs pt) := by
  unfold PeS PeQ
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hO, hSl, h12, h13⟩, hal⟩, hW⟩ hstop hk
  have hlt := hSl.2.1
  simp only [List.length_map, Layouts.E.byteSize] at hlt
  have hl : (regs .x11).toNat = cs.length := by
    rw [hSl.1, List.length_map, BitVec.toNat_ofNat]; omega
  exact h cs pt Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hSl, hl ▸ hO, h12, h13⟩, hal⟩, hW⟩ hstop hk

/-! ## Memory -/

/-- **A transcript read through its own `360` bytes from `M1`**, its proof stated in `M`. -/
theorem _root_.Rv64mc.Spec.Transcript.TranscriptAt.reproof {env : Env} {M1 M : MachineState} {a : Word}
    {t : Model.TState} (ht : TranscriptAt env M1 a t) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hk : Keeps M1 M a Layouts.Transcript.byteSize)
    (hp : ProofAt env M (M.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof)) t.proof) :
    TranscriptAt env M a t := by
  obtain ⟨hb1, hb2, hs, -, hap, h1, h2, h3⟩ := ht
  simp only [Layouts.Transcript.byteSize, Layouts.Transcript.sponge, Layouts.Transcript.proof,
    Layouts.Transcript.stream_offset, Layouts.Transcript.opening_offset, Layouts.Transcript.checked] at *
  have get : ∀ k, k + 8 ≤ 360 → M.getMem (a + BitVec.ofNat 64 k) = M1.getMem (a + BitVec.ofNat 64 k) :=
    fun k hkn => keeps_get hk ha hkn
  refine ⟨hb1, hb2, hs.keep (by simpa using (by omega : a.toNat + 328 < 2 ^ 64)) ?_, hp, ?_,
    by rw [get _ (by decide)]; exact h1, by rw [get _ (by decide)]; exact h2, ?_⟩
  · simpa using hk.mono (a' := a) (n' := 328) (by simp) (by omega)
  · rw [get _ (by decide)]; exact hap
  · rw [getByte_congr]; exact h3
    have h352 : (a + 352#64).toNat = a.toNat + 352 := toNat_add_ofNat (by omega)
    apply hk
    constructor <;> rw [toNat_alignToDword, h352] <;> omega

/-- `sumcheck`'s `Out` lies at or above the entry's stack pointer, in the slot or the transcript. -/
theorem out_above {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState} {claim : E}
    {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top) {b : Word}
    (h : SumcheckT.Out regs m b) :
    top.toNat ≤ b.toNat ∧ ((regs .x10).toNat ≤ b.toNat ∧ b.toNat < (regs .x10).toNat + 40 ∨
      (regs .x11).toNat ≤ b.toNat ∧ b.toNat < (regs .x11).toNat + 360) := by
  obtain ⟨-, ⟨hT1, hS1, -⟩, -⟩ := hS
  rw [h2] at hT1 hS1
  unfold InFrame at hT1 hS1
  simp only [Layouts.Transcript.byteSize, Layouts.ResultVecEE.byteSize] at hT1 hS1
  rcases h with h | h | h
  · unfold InRange at h; omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
  · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]
    simp only [Layouts.Transcript.stream_offset]
    omega

/-- **The entry's heap and proof kept** by a memory the entry's frame (`Out`) reaches: everything below `NEXT` at
    the entry, and the proof's `48` bytes. -/
theorem anchor {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState} {claim : E}
    {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame top (SumcheckT.Out regs m) m M) :
    HeapKept env m M ∧ Keeps m M (proofAddr m (regs .x11)) Layouts.Proof.byteSize := by
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hf.1 hf.2.1
  have hh : HeapKept env m M := HeapKept.of_frame hf hnx fun b h => by have := (out_above hS h2 h).1; omega
  refine ⟨hh, ?_⟩
  have hq := hS.2.1.2.2.1
  have hA2 := hS.2.1.2.2.2.2
  have hA1 := hS.2.1.2.2.2.1
  have hap := hS.1.proof_apart
  rw [h2] at hq
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · exact hh.keeps hq
  · refine Env.Frame.keeps_above hf hlim hq fun b hb h => ?_
    have := (out_above hS h2 h).2
    unfold Apart at hA2 hap
    unfold InRange at hb
    unfold proofAddr at hA2 hb
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize, Layouts.ResultVecEE.byteSize] at hA2 hap hb
    omega

/-- **The transcript at `tj` rebuilt in `M`** from its `360` bytes in `M1` and the entry's proof, which `tj`
    reads: `M` reached by the entry's frame, the proof's address kept. -/
theorem tr_reF {env : Env} {top : Word} {regs : Reg → Word} {m M1 M : MachineState} {t tj : Model.TState}
    {claim : E} {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame top (SumcheckT.Out regs m) m M)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64))
    (hT1 : TranscriptAt env M1 (regs .x11) tj) (hpf : tj.proof = t.proof)
    (hk : Keeps M1 M (regs .x11) Layouts.Transcript.byteSize) : TranscriptAt env M (regs .x11) tj := by
  obtain ⟨hh, hq⟩ := anchor hS h2 hlim hf
  refine hT1.reproof hS.2.1.1.2 hk ?_
  have e : M.getMem (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x11) := h328
  rw [e, hpf]
  exact hS.1.proof.keep hh hq

/-- `tr_reF` from `SumcheckT.BaseM`. -/
theorem tr_re {env : Env} {ret top : Word} {regs : Reg → Word} {m M1 M : MachineState} {t tj : Model.TState}
    {claim : E} {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : SumcheckT.BaseM env ret top regs m M)
    (hT1 : TranscriptAt env M1 (regs .x11) tj) (hpf : tj.proof = t.proof)
    (hk : Keeps M1 M (regs .x11) Layouts.Transcript.byteSize) : TranscriptAt env M (regs .x11) tj :=
  tr_reF hS h2 hlim hB.1.1 hB.2.2.2.1 hT1 hpf hk

/-- A store below `a` keeps what lies from `a`. -/
theorem keeps_below {N : MachineState} {a c v : Word} {n : Nat} (h : c.toNat < a.toNat) :
    Keeps N (N.setMem c v) a n :=
  Keeps.setMem fun h' => by unfold InRange at h'; omega

/-- An `Option<E>` read through a memory that keeps its `24` bytes. -/
theorem optionEAt_keep {m M : MachineState} {a : Word} {e : Option E} (h : OptionEAt m a e)
    (ha : a.toNat + 24 < 2 ^ 64) (hk : Keeps m M a 24) : OptionEAt M a e := by
  have g : ∀ k, k < 24 → M.getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
    fun k hk' => hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  cases e with
  | none =>
    simp only [OptionEAt, Layouts.OptionE.tagOffset] at h ⊢
    rw [g 0 (by decide)]; exact h
  | some x =>
    simp only [OptionEAt, EAt, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.f0, Layouts.E.c0, Layouts.E.c1]
      at h ⊢
    have e8 : a + 8#64 + 0#64 = a + BitVec.ofNat 64 8 := by simp
    have e16 : a + 8#64 + 8#64 = a + BitVec.ofNat 64 16 := by rw [BitVec.add_assoc]; rfl
    rw [e8, e16] at h ⊢
    exact ⟨by rw [g 0 (by decide)]; exact h.1, by rw [g 8 (by decide)]; exact h.2.1,
      by rw [g 16 (by decide)]; exact h.2.2⟩

/-- **The `j`-th equality factor read in `M`**, a memory the entry's frame reaches: the factors lie in the heap
    before the entry or in the static data, which no call writes. -/
theorem opt_re {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState} {claim : E}
    {eqs : List (Option E)} (hS : Sumcheck.PreS env t claim eqs regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame top (SumcheckT.Out regs m) m M) {j : ℕ}
    (hj : j < eqs.length) : OptionEAt M (regs .x15 + BitVec.ofNat 64 (24 * j)) eqs[j] := by
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hf.1 hf.2.1
  have hnM := hf.2.1
  have hab : ∀ b, SumcheckT.Out regs m b → top.toNat ≤ b.toNat := fun b h => (out_above hS h2 h).1
  obtain ⟨-, -, -, -, ⟨-, hlt, hA⟩, hw⟩ := hS
  simp only [Layouts.OptionE.byteSize] at hlt hw
  have hjn : 24 * j + 24 ≤ 24 * eqs.length := by omega
  have e : (regs .x15 + BitVec.ofNat 64 (24 * j)).toNat = (regs .x15).toNat + 24 * j := toNat_add_ofNat (by omega)
  refine optionEAt_keep (hA j hj) (by rw [e]; omega) fun b hb => ?_
  unfold InRange at hb
  rw [e] at hb
  rcases hw with hw | hw
  · unfold Env.Live at hw
    exact hf.getMem_below_next hnx (by omega) fun h => by have := hab b h; omega
  · unfold InStatic at hw
    have hno : ¬ SumcheckT.Out regs m b := fun h => by have := hab b h; omega
    refine hf.2.2 b fun hm => ?_
    rcases hm with hm | hm | hm | hm
    · omega
    · omega
    · rw [hm] at hb; omega
    · exact hno hm

/-- **The challenges with one pushed**: its two limbs stored after the `|pts|` before. -/
theorem elist_push {M : MachineState} {b v0 v1 : Word} {pts : List E} {ch : E}
    (he : EListAt M b (pts.map Model.limbs)) (hlt : b.toNat + 16 * (pts.length + 1) < 2 ^ 64)
    (h0 : v0 = (Model.limbs ch).1) (h1 : v1 = (Model.limbs ch).2) :
    EListAt ((M.setMem (b + BitVec.ofNat 64 (16 * pts.length)) v0).setMem
      (b + BitVec.ofNat 64 (16 * pts.length) + 8#64) v1) b ((pts ++ [ch]).map Model.limbs) := by
  have e0 : (b + BitVec.ofNat 64 (16 * pts.length)).toNat = b.toNat + 16 * pts.length := toNat_add_ofNat (by omega)
  have e8 : (b + BitVec.ofNat 64 (16 * pts.length) + 8#64).toNat = b.toNat + 16 * pts.length + 8 := by
    rw [toNat_add_ofNat (k := 8) (by omega), e0]
  refine ⟨by simp only [List.length_map, List.length_append, List.length_singleton, Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩
  simp only [List.length_map, List.length_append, List.length_singleton] at hk
  simp only [EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1]
  have ek : (b + BitVec.ofNat 64 (16 * k)).toNat = b.toNat + 16 * k := toNat_add_ofNat (by omega)
  have ek0 : (b + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = b.toNat + 16 * k := by
    rw [BitVec.add_zero, ek]
  have ek8 : (b + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = b.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), ek]
  rcases Nat.lt_or_ge k pts.length with hk' | hk'
  · have := he.2 k (by simpa using hk')
    simp only [EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1] at this
    rw [List.getElem_map, List.getElem_append_left hk']
    rw [List.getElem_map] at this
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek0, e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek0, e0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek8, e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ek8, e0]; omega))]
    exact this
  · have hk2 : k = pts.length := by omega
    subst hk2
    have hget : ((pts ++ [ch]).map Model.limbs)[pts.length]'(by simp) = Model.limbs ch := by simp
    rw [hget, BitVec.add_zero,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e0, e8]; omega)), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq]
    exact ⟨h0, h1⟩

end Rv64mc.Proof.Transcript.SumcheckW
