/-
  Rv64mc.Proof.WalkW.S2Call

  What `walk`'s functional part `S2` (template labels 85 to 128) needs besides `WalkT.S2Call`: the Model's
  continuation `kLay` cut at the two calls after `stack_log`'s check (`kLay_eq`: the check, `next_scalars(2)`, then
  `cR`, the ghost root and `kO`, `read_ood` and the rest), and the calls' functional contracts at their one site each,
  sealed: `next_scalars(2)` at step 101 (`ns2Sealed`, `Transcript::next_scalars`' partial contract beside its total
  one), `Digest::from_halves` at step 116 (`fhSealed2`, whose total contract is already functional), `read_ood` at
  step 121 (`roSealed2`, `readOodSpec` beside the total contract, the point's length `stack_log`). The ghost root is
  not in memory (`trAt_roots`). The frame's words a call keeps keep the `Layout` at `sp + 0x200`, the transcript and
  the root (`FK`, `lay_keep`, `trAt_keep`, `root_keep`).

  ## Main definitions

  * `kO`, `cR`, `Ns2Pre`, `Ns2F`, `Ns2Post`, `RoPre2`, `RoF2`, `RoPost2`, `FK`

  ## Main results

  * `kLay_eq`, `require_run`, `ghostRoot_run`, `readOod_len`, `trAt_roots`, `ns2Sealed`, `fhSealed2`, `roSealed2`,
    `lay_keep`, `trAt_keep`, `root_keep`, `pair_get`, `retW_err2`, `retW_err3`
-/

import Rv64mc.Proof.WalkW.S2Lay
import Rv64mc.Proof.WalkT.S2
import Rv64mc.Core.HoldsTOfHolds
import Rv64mc.Spec.Transcript.NextScalars
import Rv64mc.Spec.Whir.Transcript

namespace Rv64mc.Proof.WalkW.S2P

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The Model's side -/

section Model

open Model

/-- `read_ood`, then `verify_bus_balance` and the rest, from the root `root`. -/
def kO (bc : BytecodeRust) (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64)
    (root : List (BitVec 8)) : TM SummaryRust :=
  readOodRust layout.stackLog 15 >>= fun ood => kBus bc pi layout rows rate root ood.1 ood.2

/-- After `next_scalars(2)`: the ghost root of the halves `hv`, then `kO` at the root's bytes. -/
def cR (bc : BytecodeRust) (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64)
    (hv : List E) : TM SummaryRust := do
  TM.ghostRoot (LeanVM.Protocol.KeccakHash.digestFromHalves (hv.getD 0 0, hv.getD 1 0))
    (stackShape layout.stackLog rate.toNat).1 (stackShape layout.stackLog rate.toNat).2
  kO bc pi layout rows rate (digestFromHalvesRust (limbs (hv.getD 0 0)) (limbs (hv.getD 1 0)))

/-- **`kLay` cut at its calls**: `stack_log`'s check, `next_scalars(2)`, then `cR`. -/
theorem kLay_eq (bc : BytecodeRust) (pi : List (BitVec 8)) (layout : LayoutRust) (rows : List (BitVec 64))
    (rate : BitVec 64) : kLay bc pi layout rows rate =
      TM.require (16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30) >>= fun _ =>
        TM.nextScalars 2 >>= cR bc pi layout rows rate := by
  unfold kLay cR kO TM.commit
  simp only [bind_assoc, pure_bind]

theorem require_run {c : Prop} [Decidable c] (t : TState) :
    (TM.require c).run t = if c then some ((), t) else none := rfl

theorem ghostRoot_run (d : LeanVM.Protocol.Digest) (h w : ℕ) (t : TState) :
    (TM.ghostRoot d h w).run t = some ((), { t with roots := t.roots ++ [(d, h, w)] }) := rfl

/-- `read_ood`'s point has `vars` elements. -/
theorem readOod_len {n b : ℕ} {t t' : TState} {z : List E} {v : E} (h : (readOodRust n b).run t = some ((z, v), t')) :
    z.length = n := by
  have hR : Returns (readOodRust n b) fun p => p.1.length = n := by
    unfold readOodRust
    exact Returns.bindAll fun _ => Returns.bind (Returns.samples n) fun _ hz => Returns.bindAll fun _ =>
      Returns.pure hz
  exact hR t _ t' h

end Model

/-- **The transcript at `a` is `t` whatever its ghost roots.** -/
theorem trAt_roots {M : MachineState} {a : Word} {t : Model.TState} (h : TranscriptAt env M a t) (rs : Model.Roots) :
    TranscriptAt env M a { t with roots := rs } :=
  ⟨h.stream_le, h.opening_le, h.sponge, h.proof, h.proof_apart, h.streamOffset, h.openingOffset, h.checked⟩

/-! ## `next_scalars(2)` at step 101 -/

/-- `NsPre` and the count `2`, sealed. -/
@[irreducible] def Ns2Pre (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  NsPre top M1 r M' ∧ r .x12 = 2#64

/-- `next_scalars(2)`'s partial postcondition at step 101. -/
def Ns2F (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (M' : MachineState) : Prop :=
  match (Model.TM.nextScalars 2).run t with
  | some (xs, t') => Spec.Multilinear.FreshVecE env M1 M' (top + 18446744073709551056#64) xs ∧
      TranscriptAt env M' (tr top) t'
  | none => M'.getMem (top + 18446744073709551056#64) = 18446744073709551615#64

/-- `NsPost` and `Ns2F`, sealed. -/
@[irreducible] def Ns2Post (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  NsPost env top M1 r M r' M' ∧ Ns2F env top M1 t M'

/-- **`next_scalars`' total and partial contracts at step 101.** -/
theorem ns2Sealed {p : Lprog (Op Reg) Reg} {j needN : Nat} (hns : Transcript.NextScalarsT.specT env p j needN)
    (hnsF : Spec.Transcript.NextScalars.spec env p j needN)
    {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    {t : Model.TState} (hTF : TranscriptAt env M1 (tr top) t) :
    HoldsT env p j needN (Ns2Pre top M1) (Ns2Post env top M1 t) (NextScalar.Out Layouts.ResultVecE.byteSize)
      (Stop := AbortStop) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hboth := HoldsT.of_holds (nsSealed hns hlim htop hal hT hO hpO) (hnsF t)
  refine Isa.TContract.mono hboth (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ⟨by unfold Ns2Pre at hcp; exact hcp.1, ?_⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold Ns2Pre at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold Spec.Transcript.NextScalars.Pre NextScalar.SlotArgs ProofSafe proofAddr
    rw [e10, e11, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize,
      Layouts.Transcript.proof] at hpO ⊢
    unfold InFrame Apart Env.Live
    rw [esp, etr, es]
    refine ⟨hTF, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, by omega, ?_⟩
    · rcases hpO.1 with h | h <;> omega
    · rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold Ns2Pre at hcp
    obtain ⟨hcp, e12⟩ := hcp
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold Ns2Post
    refine ⟨hP1, ?_⟩
    unfold Spec.Transcript.NextScalars.Post at hP2
    have h2 : (r .x12).toNat = 2 := by rw [e12]; rfl
    unfold Ns2F
    rw [h2, e10, e11] at hP2
    cases hr : (Model.TM.nextScalars 2).run t with
    | none =>
      rw [hr] at hP2
      rw [show Layouts.ResultVecE.tagOffset = 0 from rfl, BitVec.add_zero] at hP2
      exact hP2
    | some q =>
      rw [hr] at hP2
      exact hP2

/-! ## `Digest::from_halves` at step 116 -/

/-- **`from_halves`' contract at step 116, with its digest.** -/
theorem fhSealed2 {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfh : Hash.DigestFromHalvesT.specT env p j needF)
    {top : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FhPre top) Spec.Hash.DigestFromHalves.Post Spec.Hash.DigestFromHalves.Out
      (Stop := AbortStop) := by
  have hlay := env.layout
  have e : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
  refine Isa.TContract.mono hfh (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ h => h) (fun _ _ _ _ _ _ _ h => h.elim)
  unfold FhPre at hcp
  obtain ⟨e2', e10⟩ := hcp
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  unfold Hash.DigestFromHalvesT.PreT Spec.Hash.DigestFromHalves.Pre Env.Owned
  rw [e10, e2', toNat_alignToDword, e, esp]
  simp only [Layouts.Digest.byteSize]
  exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩⟩

/-! ## `read_ood` at step 121 -/

/-- `RoPre` and `stack_log` `s` in `a2`, sealed. -/
@[irreducible] def RoPre2 (top : Word) (M1 : MachineState) (s : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  RoPre top M1 r M' ∧ r .x12 = BitVec.ofNat 64 s

/-- `read_ood`'s partial postcondition at step 121: the point at the slot, its value's limbs at `+ 0x18`, `+ 0x20`. -/
def RoF2 (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (s : Nat) (M' : MachineState) : Prop :=
  match (Model.readOodRust s 15).run t with
  | some ((z, v), t') => M'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 ∧
      Spec.Multilinear.FreshVecE env M1 M' (top + 18446744073709551056#64) z ∧
      M'.getMem (top + 18446744073709551080#64) = (Model.limbs v).1 ∧
      M'.getMem (top + 18446744073709551088#64) = (Model.limbs v).2 ∧ TranscriptAt env M' (tr top) t'
  | none => M'.getMem (top + 18446744073709551056#64) = 18446744073709551615#64

/-- `RoPost` and `RoF2`, sealed. -/
@[irreducible] def RoPost2 (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (s : Nat)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  RoPost env top M1 r M r' M' ∧ RoF2 env top M1 t s M'

/-- **`read_ood`'s total and partial contracts at step 121**, at `stack_log` `s`. -/
theorem roSealed2 {p : Lprog (Op Reg) Reg} {j needR : Nat} (hro : Whir.ReadOodT.specT env p j needR)
    (hroF : Spec.Whir.Transcript.readOodSpec env p j needR)
    {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    {t : Model.TState} (hTF : TranscriptAt env M1 (tr top) t) {s : Nat} (hs : s < 2 ^ 64) :
    HoldsT env p j needR (RoPre2 top M1 s) (RoPost2 env top M1 t s)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize) (Stop := AbortStop) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hboth := HoldsT.of_holds (roSealed hro hlim htop hal hT hO hpO) (hroF t)
  refine Isa.TContract.mono hboth (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ⟨by unfold RoPre2 at hcp; exact hcp.1, ?_⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RoPre2 at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold RoPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold Spec.Whir.Transcript.TPre NextScalar.SlotArgs ProofSafe proofAddr
    rw [e10, e11, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultVecEE.byteSize,
      Layouts.Transcript.proof] at hpO ⊢
    unfold InFrame Apart Env.Live
    rw [esp, etr, es]
    refine ⟨hTF, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, by omega, ?_⟩
    · rcases hpO.1 with h | h <;> omega
    · rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold RoPre2 at hcp
    obtain ⟨hcp, e12⟩ := hcp
    unfold RoPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold RoPost2
    refine ⟨hP1, ?_⟩
    unfold Spec.Whir.Transcript.OodPost at hP2
    have h2 : (r .x12).toNat = s := by rw [e12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    unfold RoF2
    rw [h2, e10, e11] at hP2
    cases hr : (Model.readOodRust s 15).run t with
    | none =>
      rw [hr] at hP2
      simp only [Spec.Whir.Transcript.OodResultAt, Layouts.ResultVecEE.tagOffset, BitVec.add_zero] at hP2
      exact hP2
    | some q =>
      obtain ⟨⟨z, v⟩, t'⟩ := q
      rw [hr] at hP2
      simp only [Spec.Whir.Transcript.OodResultAt, EAt, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Ok.f0,
        Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
        Nat.reduceAdd, BitVec.reduceAdd] at hP2
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hP2
      exact ⟨h1, h2, h3, h4, h5⟩

/-! ## What the calls keep -/

/-- `X` has `M`'s words in `[top - lo, top - hi)`. -/
def FK (top : Word) (M X : MachineState) (lo hi : Nat) : Prop :=
  ∀ b : Word, top.toNat ≤ b.toNat + lo → b.toNat + hi < top.toNat → X.getMem b = M.getMem b

/-- **The `Layout` at `sp + 0x200` kept** by an agreeing memory keeping its 192 bytes. -/
theorem lay_keep {top : Word} {regs : Reg → Word} {M X : MachineState} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (h : BuiltLayoutAt env M (lay top) l bc) (hA : Agree env top M X)
    (hk : FK top M X 752 560) (hlim : 1264 ≤ top.toNat) (hbc : BcT env M top (regs .x11))
    (h144 : M.getMem (lay top + 144#64) = regs .x11) : BuiltLayoutAt env X (lay top) l bc := by
  have e : (lay top).toNat = top.toNat - 752 := by tn
  refine S2P.builtLayoutAt_agree h hA (fun c h1 h2 => hk _ ?_ ?_) h144 hbc.2.1 hbc.2.2.1 <;>
    rw [toNat_add_ofNat (by omega), e] <;> omega

/-- **The transcript kept** by an agreeing memory keeping its bytes, its proof owned at `top`. -/
theorem trAt_keep {top q : Word} {M X : MachineState} {t : Model.TState} (h : TranscriptAt env M (tr top) t)
    (hA : Agree env top M X) (hk : FK top M X 1112 752) (hlim : 1264 ≤ top.toNat)
    (hq : M.getMem (tr top + 328#64) = q) (hqo : env.Owned M top q Layouts.Proof.byteSize) :
    TranscriptAt env X (tr top) t := by
  have e : (tr top).toNat = top.toNat - 1112 := by tn
  have hql := hqo.2
  simp only [Layouts.Proof.byteSize] at hql
  refine h.keep (by simp only [Layouts.Transcript.byteSize]; omega) (fun b hb => hk b ?_ ?_) (fun b hb => ?_)
    ⟨hA.next, hA.below⟩
  · unfold InRange at hb; rw [e] at hb; omega
  · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; rw [e] at hb; omega
  · simp only [Layouts.Transcript.proof] at hb
    rw [hq] at hb
    unfold InRange at hb
    simp only [Layouts.Proof.byteSize] at hb
    rcases hqo.1 with ho | ho
    · exact hA.below b (by simp only [Layouts.Proof.byteSize] at ho; omega)
    · exact hA.above b (by omega)

/-- **The root at `sp + 0x380` kept** by a memory keeping its 32 bytes. -/
theorem root_keep {top : Word} {M X : MachineState} {d : List (BitVec 8)} (h : DigestAt M (rootA top) d)
    (hk : FK top M X 368 336) (hlim : 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) : DigestAt X (rootA top) d := by
  have e : (rootA top).toNat = top.toNat - 368 := by tn
  obtain ⟨hl, hb⟩ := h
  simp only [Layouts.Digest.byteSize] at hl
  refine ⟨hl, hb.keep fun k hk' => getByte_congr (hk _ ?_ ?_)⟩ <;>
    have ea := toNat_alignToDword (rootA top + BitVec.ofNat 64 k) <;>
    rw [toNat_add_ofNat (by omega), e] at ea <;> rw [hl] at hk' <;> omega

/-- **The two halves' words**: `next_scalars(2)`'s two elements' limbs. -/
theorem pair_get {M : MachineState} {a : Word} {hv : List E} (hel : EListAt M a (hv.map Model.limbs))
    (hlen : hv.length = 2) :
    Model.limbs (hv.getD 0 0) = (M.getMem a, M.getMem (a + 8#64)) ∧
      Model.limbs (hv.getD 1 0) = (M.getMem (a + 16#64), M.getMem (a + 24#64)) := by
  have g : ∀ k (hk : k < 2), Model.limbs (hv.getD k 0) = (M.getMem (a + BitVec.ofNat 64 (16 * k)),
      M.getMem (a + BitVec.ofNat 64 (16 * k + 8))) := fun k hk => by
    have e := hel.2 k (by simp [hlen, hk])
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat, Nat.add_zero] at e
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Prod.ext e.1.symm e.2.symm
  have g0 := g 0 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at g0
  exact ⟨g0, g 1 (by decide)⟩

/-- `stack_log`'s word, at `sp + 0x2a8`. -/
theorem stk_word {top : Word} {X : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : BuiltLayoutAt env X (lay top) l bc) :
    X.getMem (top + 18446744073709551032#64) = BitVec.ofNat 64 l.stackLog := by
  have e := h.stackLog
  simp only [Layouts.Layout.stack_log, BitVec.add_assoc, BitVec.reduceAdd] at e
  exact e

/-- A fresh vector's first word is not the `Err` niche. -/
theorem fresh_tag {M M' : MachineState} {a : Word} {xs : List E} (h : Spec.Multilinear.FreshVecE env M M' a xs) :
    M'.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  intro e
  have hc := hv.cap_eq
  have hl := hv.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq, e] at hc
  have := congrArg BitVec.toNat hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this; omega

/-- **A fresh vector at the slot, as a slice**: its pointer and length words. -/
theorem fresh_slice {top : Word} {M M' : MachineState} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env M M' (top + 18446744073709551056#64) xs) (hn : 0 < xs.length) :
    Spec.Bus.TableSumcheck.ESlice env M' (M'.getMem (top + 18446744073709551064#64))
      (M'.getMem (top + 18446744073709551072#64)) xs ∧
      EListAt M' (M'.getMem (top + 18446744073709551064#64)) (xs.map Model.limbs) := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551056#64 M'
  simp only [BitVec.reduceAdd] at pe le
  have hp := hv.ptr_eq
  have hl := hv.len_eq
  have hle := hv.len_le
  rw [pe] at hp
  rw [le] at hl
  rw [hp, hl]
  simp only [List.length_map] at hle
  refine ⟨⟨⟨by simp, hv.elems⟩, ?_⟩, hv.elems⟩
  rcases hf with h0 | hf
  · omega
  · unfold Env.Live; unfold Env.Fresh at hf; simp only [Layouts.E.byteSize] at hf ⊢; omega

/-- **An `Err` in two stores**: the result's tag. -/
theorem retW_err2 {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} {v : Word} (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false) :
    RetW bc pi pf regs ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v) := by
  refine RetW.of_err h ?_
  rw [show Layouts.ResultSummary.tagOffset = 0 from rfl, BitVec.add_zero,
    MachineState.getMem_setMem_ne (by bv_omega), MachineState.getMem_setMem_eq]

/-- **An `Err` in three stores**: the result's tag. -/
theorem retW_err3 {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} {v w : Word} (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false) :
    RetW bc pi pf regs
      (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v).setMem (regs .x10 + 16#64) w) := by
  refine RetW.of_err h ?_
  rw [show Layouts.ResultSummary.tagOffset = 0 from rfl, BitVec.add_zero,
    MachineState.getMem_setMem_ne (by bv_omega), MachineState.getMem_setMem_ne (by bv_omega),
    MachineState.getMem_setMem_eq]

end Rv64mc.Proof.WalkW.S2P

/-- info: 'Rv64mc.Proof.WalkW.S2P.roSealed2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.S2P.roSealed2
