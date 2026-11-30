/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Calls

  What `sumcheck_round_poly`'s functional proof (`SumcheckRoundPolyW`) takes of its callees and of the Model.

  * The callees' functional total contracts (`N1F`, `NsF`, `GcF`: a total contract and the partial one combined by
    `HoldsT.of_holds`; `SumF`: `E::sum` over a copied slice with its value, an empty slice included), and their
    forms with the functional halves sealed for the executor (`n1W`, `nsW`, `gcW`, `sumW`).
  * The mirror's run split at each call (`run_some_none`, `run_some_some`, `run_none_none`, `run_none_some_none`,
    `run_none_some_some`), the grinding bits as the code computes them (`bits_some`, `bits_none`, `bits_lt`), the
    coefficients' limbs (`coef_some`, `coef_none`).
  * `TrW`: the transcript at `M1`, every word it reads and everything below `NEXT` in `M1` kept until `M`, so that
    stores into a block allocated after `M1` keep it (`TrW.store`); `TrW.call` across a callee's frame, `TrW.get`.

  ## Main definitions

  * `N1F`, `NsF`, `GcF`, `SumF`, `N1S`, `N1Q`, `NsS`, `NsQ`, `GcS`, `GcQ`, `SumS`, `SumQ`, `fin`, `bitsOf`, `TrW`

  ## Main results

  * `n1W`, `nsW`, `gcW`, `sumW`, the run lemmas, `TrW.get`, `TrW.call`, `TrW.store`, `TrW.refl`, `opt_store`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyT
import Rv64mc.Proof.Transcript.TranscriptFrameW
import Rv64mc.Proof.Runtime.ConcatVecEW
import Rv64mc.Proof.Field.ESumCopied
import Rv64mc.Spec.Transcript.SumcheckS
import Rv64mc.Spec.Transcript.NextScalars
import Rv64mc.Spec.Transcript.GrindCheck
import Rv64mc.Spec.Transcript.GrindingBits

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)

/-! ## The callees' functional contracts -/

/-- `next_scalar`'s functional total contract. -/
def N1F (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (fun regs m => NextScalarT.PreT env regs m ∧ NextScalar.Pre env t regs m)
    (fun regs m r' m' => NextScalarT.PostT env regs m r' m' ∧ NextScalar.Post env t regs m r' m')
    (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop)

/-- `next_scalars`' functional total contract. -/
def NsF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (fun regs m => NextScalarsT.PreT env regs m ∧ NextScalars.Pre env t regs m)
    (fun regs m r' m' => NextScalarsT.PostT env regs m r' m' ∧ NextScalars.Post env t regs m r' m')
    (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop)

/-- `grind_check`'s functional total contract. -/
def GcF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (fun regs m => GrindCheckT.PreT env regs m ∧ GrindCheck.Pre env t regs m)
    (fun regs m r' m' => GrindCheckT.PostT env regs m r' m' ∧ GrindCheck.Post env t regs m r' m')
    GrindCheck.Out (Stop := AbortStop)

/-- `E::sum` over a copied slice with its value: `ESumCopiedSafeT.PreS` and the `len` elements `es` there. -/
def SumF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ len es, HoldsT env p i need
    (fun regs m => Field.ESumCopiedSafeT.PreS env len regs m ∧ EListAt m (regs .x10) es ∧
      len = BitVec.ofNat 64 es.length)
    (Spec.Field.ESumCopied.Post es)

theorem n1F_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : NextScalarT.specT env p i need)
    (hp : NextScalar.spec env p i need) : N1F env p i need := fun t => ht.of_holds (hp t)

theorem nsF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : NextScalarsT.specT env p i need)
    (hp : NextScalars.spec env p i need) : NsF env p i need := fun t => ht.of_holds (hp t)

theorem gcF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : GrindCheckT.specT env p i need)
    (hp : GrindCheck.spec env p i need) : GcF env p i need := fun t => ht.of_holds (hp t)

/-- An empty slice: `E::sum` returns zero at its first comparison. -/
theorem sum_empty (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Field.E.SumCopiedIterE.Link) (hp : p[i]? = some (Gen.Verifier.Field.E.SumCopiedIterE.tmpl L))
    (need : Nat) :
    HoldsT env p i need (fun regs _ => regs .x11 = regs .x10) (Spec.Field.ESumCopied.Post []) := by
  rv_autoT hp
  all_goals first | exact absurd rfl hc | rfl

/-- **`E::sum`'s value contract** from its functional total contract (`ESumCopiedT`) and the empty run. -/
theorem sumF_of (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Field.E.SumCopiedIterE.Link) (hp : p[i]? = some (Gen.Verifier.Field.E.SumCopiedIterE.tmpl L))
    (need : Nat) (h : Field.ESumCopiedT.specT env p i need) : SumF env p i need := by
  intro len es Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨⟨h11, hc⟩, hE, hlen⟩, hal⟩, hW⟩ hstop hk
  have hEl := hE.1
  simp only [Layouts.E.byteSize] at hEl
  have hl : len.toNat = es.length := by rw [hlen, BitVec.toNat_ofNat]; omega
  rcases hc with h0 | ⟨hlv, hw, ha⟩
  · have hes : es = [] := List.eq_nil_of_length_eq_zero (by rw [← hl, h0]; rfl)
    subst hes
    exact sum_empty env p i L hp need Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, show regs .x11 = regs .x10 by rw [h11, h0]; exact BitVec.add_zero _, hal⟩, hW⟩ hstop hk
  · refine h es Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨⟨hE, ?_, ?_⟩, .inr ⟨?_, ha⟩⟩, hal⟩, hW⟩ hstop hk
    · rw [h11]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      omega
    · simpa [Layouts.E.byteSize, ← hl] using hlv
    · simpa [← hl] using hw

/-! ## Sealed forms for the executor -/

@[irreducible] def N1S (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  NextScalar.Pre env t regs m
@[irreducible] def N1Q (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  NextScalar.Post env t regs m r' m'
@[irreducible] def NsS (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  NextScalars.Pre env t regs m
@[irreducible] def NsQ (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  NextScalars.Post env t regs m r' m'
@[irreducible] def GcS (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  GrindCheck.Pre env t regs m
@[irreducible] def GcQ (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  GrindCheck.Post env t regs m r' m'
@[irreducible] def SumS (len : Word) (es : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  EListAt m (regs .x10) es ∧ len = BitVec.ofNat 64 es.length
@[irreducible] def SumQ (es : List Model.Limbs) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Field.ESumCopied.Post es regs m r' m'

theorem n1S {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} :
    N1S env t regs m ↔ NextScalar.Pre env t regs m := by unfold N1S; rfl
theorem n1Q {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : N1Q env t regs m r' m' ↔ NextScalar.Post env t regs m r' m' := by unfold N1Q; rfl
theorem nsS {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} :
    NsS env t regs m ↔ NextScalars.Pre env t regs m := by unfold NsS; rfl
theorem nsQ {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : NsQ env t regs m r' m' ↔ NextScalars.Post env t regs m r' m' := by unfold NsQ; rfl
theorem gcS {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} :
    GcS env t regs m ↔ GrindCheck.Pre env t regs m := by unfold GcS; rfl
theorem gcQ {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : GcQ env t regs m r' m' ↔ GrindCheck.Post env t regs m r' m' := by unfold GcQ; rfl
theorem sumS {len : Word} {es : List Model.Limbs} {regs : Reg → Word} {m : MachineState} :
    SumS len es regs m ↔ EListAt m (regs .x10) es ∧ len = BitVec.ofNat 64 es.length := by unfold SumS; rfl
theorem sumQ {es : List Model.Limbs} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : SumQ es regs m r' m' ↔ Spec.Field.ESumCopied.Post es regs m r' m' := by unfold SumQ; rfl

theorem n1W {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : N1F env p i need) (t : Model.TState) :
    HoldsT env p i need (fun regs m => NextScalarT.PreT env regs m ∧ N1S env t regs m)
      (fun regs m r' m' => NextScalarT.PostT env regs m r' m' ∧ N1Q env t regs m r' m')
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  unfold N1S N1Q; exact h t

theorem nsW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : NsF env p i need) (t : Model.TState) :
    HoldsT env p i need (fun regs m => NextScalarsT.PreT env regs m ∧ NsS env t regs m)
      (fun regs m r' m' => NextScalarsT.PostT env regs m r' m' ∧ NsQ env t regs m r' m')
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  unfold NsS NsQ; exact h t

theorem gcW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : GcF env p i need) (t : Model.TState) :
    HoldsT env p i need (fun regs m => GrindCheckT.PreT env regs m ∧ GcS env t regs m)
      (fun regs m r' m' => GrindCheckT.PostT env regs m r' m' ∧ GcQ env t regs m r' m')
      GrindCheck.Out (Stop := AbortStop) := by
  unfold GcS GcQ; exact h t

theorem sumW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumF env p i need) (len : Word)
    (es : List Model.Limbs) :
    HoldsT env p i need (fun regs m => Field.ESumCopiedSafeT.PreS env len regs m ∧ SumS len es regs m)
      (SumQ es) := by
  unfold SumS SumQ
  exact h len es

/-! ## The mirror's run, split at the calls -/

open Model in
/-- The run after the round polynomial `poly` is built, from transcript state `t2`: `grind_check` of `b` bits. -/
def fin (b : ℕ) (poly : List E) (t2 : Model.TState) : Option (List E × Model.TState) :=
  match (Model.TM.grindCheck b).run t2 with
  | some (_, t3) => some (poly, t3)
  | none => none

/-- The grinding bits of a count `c` and the `Option`'s tag, as the mirror computes them. -/
def bitsOf (c tag : ℕ) : ℕ :=
  Model.grindingBitsRust (BitVec.ofNat 128 (Model.usizeAdd (Model.usizeSub c 1) tag))

section Run

open Model

variable {c : ℕ} {claim : E} {t : TState}

theorem run_some_none {e : E} (h : (TM.nextScalars (usizeSub c 1)).run t = none) :
    (TM.sumcheckRoundPoly c claim (some e)).run t = none := by
  simp only [StateT.run] at h
  simp only [TM.sumcheckRoundPoly, StateT.run, bind, StateT.bind, h, Option.bind]

theorem run_some_some {e : E} {t2 : TState} {tail : List E}
    (h : (TM.nextScalars (usizeSub c 1)).run t = some (tail, t2)) :
    (TM.sumcheckRoundPoly c claim (some e)).run t = fin (bitsOf c 1) ([claim + e * sumRust tail] ++ tail) t2 := by
  simp only [StateT.run] at h
  simp only [TM.sumcheckRoundPoly, StateT.run, bind, StateT.bind, h, fin, bitsOf, Option.bind]
  cases hg : (TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (usizeAdd (usizeSub c 1) 1)))).run t2 with
  | none => simp only [StateT.run] at hg; simp only [hg]
  | some r => simp only [StateT.run] at hg; simp only [hg]; rfl

theorem run_none_none (h : TM.nextScalar.run t = none) : (TM.sumcheckRoundPoly c claim none).run t = none := by
  simp only [StateT.run] at h
  simp only [TM.sumcheckRoundPoly, StateT.run, bind, StateT.bind, h, Option.bind]

theorem run_none_some_none {k : E} {t1 : TState} (h1 : TM.nextScalar.run t = some (k, t1))
    (h : (TM.nextScalars (usizeSub c 2)).run t1 = none) : (TM.sumcheckRoundPoly c claim none).run t = none := by
  simp only [StateT.run] at h h1
  simp only [TM.sumcheckRoundPoly, StateT.run, bind, StateT.bind, h, h1, Option.bind]

theorem run_none_some_some {k : E} {t1 t2 : TState} {tail : List E} (h1 : TM.nextScalar.run t = some (k, t1))
    (h : (TM.nextScalars (usizeSub c 2)).run t1 = some (tail, t2)) :
    (TM.sumcheckRoundPoly c claim none).run t = fin (bitsOf c 0) ([k, claim + sumRust tail] ++ tail) t2 := by
  simp only [StateT.run] at h h1
  simp only [TM.sumcheckRoundPoly, StateT.run, bind, StateT.bind, h, h1, fin, bitsOf, Option.bind]
  cases hg : (TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (usizeAdd (usizeSub c 1) 0)))).run t2 with
  | none => simp only [StateT.run] at hg; simp only [hg]
  | some r => simp only [StateT.run] at hg; simp only [hg]; rfl

end Run

/-! ## The code's words -/

/-- The count less one, as the code computes it, is the mirror's wrapping subtraction. -/
theorem sub1_word (x : Word) : (x + 18446744073709551615#64).toNat = Model.usizeSub x.toNat 1 := by
  rw [Model.usizeSub, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]; rfl

/-- The count less two, as the code computes it. -/
theorem sub2_word (x : Word) : (x + 18446744073709551614#64).toNat = Model.usizeSub x.toNat 2 := by
  rw [Model.usizeSub, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]; rfl

/-- The grinding bits' numerator as the code computes it: the count less one, plus the tag. -/
theorem num_word (x : Word) (tag : ℕ) :
    (x + 18446744073709551615#64 + BitVec.ofNat 64 tag).toNat = Model.usizeAdd (Model.usizeSub x.toNat 1) tag := by
  rw [Model.usizeAdd, ← sub1_word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bits_le (n : BitVec 128) : Model.grindingBitsRust n ≤ 128 := by
  unfold Model.grindingBitsRust
  dsimp only
  split <;> omega

/-- `grinding_bits(w)`'s result, truncated to `u32` as the code does, read as a number. -/
theorem bits_word (w : Word) :
    ((BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ w)) <<< 32) >>> 32).toNat =
      Model.grindingBitsRust (BitVec.ofNat 128 w.toNat) := by
  have e : (0#64 ++ w : BitVec 128) = BitVec.ofNat 128 w.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    have := w.isLt
    omega
  rw [e]
  have hb := bits_le (BitVec.ofNat 128 w.toNat)
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : Model.grindingBitsRust (BitVec.ofNat 128 w.toNat) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem bits_lt (w : Word) : ((w <<< 32) >>> 32).toNat < 2 ^ 32 := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

/-- The first coefficient where `eq_factor` is `e`: the claim plus `e` times the tail's sum, in the code's order. -/
theorem coef_some (claim e : E) (tail : List E) :
    Model.limbs (claim + e * Model.sumRust tail) =
      ((Model.eMul (Model.limbs e) (Model.eSum (tail.map Model.limbs))).1 ^^^ (Model.limbs claim).1,
        (Model.eMul (Model.limbs e) (Model.eSum (tail.map Model.limbs))).2 ^^^ (Model.limbs claim).2) := by
  have h := Model.limbs_ofLimbsW (Model.eSum (tail.map Model.limbs))
  rw [Model.sumRust, ← Model.eAdd_eq, ← Model.eMul_eq, h, Model.eAdd, BitVec.xor_comm (Model.limbs claim).1,
    BitVec.xor_comm (Model.limbs claim).2]

/-- The second coefficient where `eq_factor` is `None`: the claim plus the tail's sum, in the code's order. -/
theorem coef_none (claim : E) (tail : List E) :
    Model.limbs (claim + Model.sumRust tail) =
      ((Model.eSum (tail.map Model.limbs)).1 ^^^ (Model.limbs claim).1,
        (Model.eSum (tail.map Model.limbs)).2 ^^^ (Model.limbs claim).2) := by
  have h := Model.limbs_ofLimbsW (Model.eSum (tail.map Model.limbs))
  rw [Model.sumRust, ← Model.eAdd_eq, h, Model.eAdd, BitVec.xor_comm (Model.limbs claim).1,
    BitVec.xor_comm (Model.limbs claim).2]

/-! ## The `Option<E>` read across the prologue's stores -/

/-- A store outside its `24` bytes keeps an `Option<E>`. -/
theorem opt_store {m : MachineState} {a c v : Word} {e : Option E} (h : OptionEAt m a e)
    (ha : a.toNat + 24 < 2 ^ 64) (hc : c.toNat < a.toNat ∨ a.toNat + 24 ≤ c.toNat) :
    OptionEAt (m.setMem c v) a e := by
  have g : ∀ k, k < 24 → (m.setMem c v).getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
    fun k hk => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))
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

/-! ## The transcript across stores into a block allocated after it -/

/-- **The transcript at `a` is `t` in `M1`, kept until `M`**: its `360` bytes, its proof's `48` and everything below
    `NEXT` in `M1` read in `M` as in `M1`. -/
def TrW (env : Env) (a : Word) (t : Model.TState) (M1 M : MachineState) : Prop :=
  TranscriptAt env M1 a t ∧ HeapKept env M1 M ∧ Keeps M1 M a Layouts.Transcript.byteSize ∧
    Keeps M1 M (proofAddr M1 a) Layouts.Proof.byteSize

theorem TrW.refl {env : Env} {a : Word} {t : Model.TState} {M : MachineState} (h : TranscriptAt env M a t) :
    TrW env a t M M :=
  ⟨h, ⟨Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem TrW.get {env : Env} {a : Word} {t : Model.TState} {M1 M : MachineState} (h : TrW env a t M1 M)
    (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) : TranscriptAt env M a t :=
  h.1.keep ha h.2.2.1 h.2.2.2 h.2.1

/-- `TrW` across a store at or above `NEXT` in `M1` and outside the transcript and its proof. -/
theorem TrW.store {env : Env} {a c v : Word} {t : Model.TState} {M1 M : MachineState} (h : TrW env a t M1 M)
    (hn : c ≠ env.nextAddr) (hc : (env.next M1).toNat ≤ c.toNat) (ht : ¬ InRange a Layouts.Transcript.byteSize c)
    (hq : ¬ InRange (proofAddr M1 a) Layouts.Proof.byteSize c) : TrW env a t M1 (M.setMem c v) := by
  obtain ⟨hT, ⟨h1, h2⟩, k1, k2⟩ := h
  have hnx : env.next (M.setMem c v) = env.next M := Tactic.next_setMem hn
  refine ⟨hT, ⟨by rw [hnx]; exact h1, fun b hb => ?_⟩, k1.trans (Keeps.setMem ht), k2.trans (Keeps.setMem hq)⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h2 b hb]

/-- `TrW` across a callee's frame whose `out` lies at or above `NEXT` and outside the transcript and its proof, the
    transcript and the proof (when not allocated before `M1`) at or above the callee's stack top. -/
theorem TrW.call {env : Env} {a top : Word} {out : Word → Prop} {t : Model.TState} {M1 M X : MachineState}
    (h : TrW env a t M1 M) (hf : env.Frame top out M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (ha : top.toNat ≤ a.toNat)
    (hq : env.Live M1 (proofAddr M1 a) Layouts.Proof.byteSize ∨ top.toNat ≤ (proofAddr M1 a).toNat)
    (hout : ∀ b, out b → (env.next M).toNat ≤ b.toNat ∧ ¬ InRange a Layouts.Transcript.byteSize b ∧
      ¬ InRange (proofAddr M1 a) Layouts.Proof.byteSize b) :
    TrW env a t M1 X := by
  obtain ⟨hT, hh, k1, k2⟩ := h
  have hh2 := HeapKept.of_frame hf hnx fun b hb => (hout b hb).1
  refine ⟨hT, ⟨Nat.le_trans hh.1 hh2.1, fun b hb => (hh2.2 b (by have := hh.1; omega)).trans (hh.2 b hb)⟩,
    k1.trans (Env.Frame.keeps_above hf hlim ha fun b hb h => (hout b h).2.1 hb), k2.trans ?_⟩
  rcases hq with hq | hq
  · exact hh2.keeps (by unfold Env.Live at hq ⊢; have := hh.1; omega)
  · exact Env.Frame.keeps_above hf hlim hq fun b hb h => (hout b h).2.2 hb

end Rv64mc.Proof.Transcript.SumcheckRoundPolyW
