/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsB2

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) from `kappa`'s sum (instruction 178) to the second
  `sumcheck` (215): `VerifyLayerT.PartsB`'s parts re-run with values. `kappa = E::sum(mu)` (`p356W`, through
  `ESumCopiedSafeT` and `ESumCopied.spec` combined), `poly_eval(product, s)` (`p368W`, through `peW`), the
  equalities `claim.point.map(Some)` (`p386W`, `p392W`, through `FromIterOptW.FnT`), the first `sumcheck` (`p404W`,
  through `SumcheckW.FnT`: where the run fails `Err` into the result, `e560W`), composed with `PartsB1`'s in
  `partsBW`.

  ## Main definitions

  * `V368`, `V386`, `V392`, `V404`, `V430`, `EqW`, `PtW`, `ScS`, `ScQ`, `FoS`, `FoQ`

  ## Main results

  * `muW_words`, `shl4`, `slot_sc`, `scW`, `foW`
  * `p356W`, `p368W`, `p386W`, `p392W`, `p404W`, `e560W`, `partsBW`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsB1

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckW (PeS PeQ peS peQ peW)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- The values after `kappa`'s sum: `V356`'s, `kappa = sum(mu)` in `a0`, `a1`. -/
def V368 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ pr t3 s, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterSample c pr s) t3 ∧ PrV top M pr ∧
    R .x21 = (Model.limbs s).1 ∧ R .x22 = (Model.limbs s).2 ∧
    MuW env M (top + 18446744073709550960#64) (Model.instanceWeightsRust s) ∧
    R .x10 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).1 ∧
    R .x11 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).2

/-- The values after `poly_eval`: the rest, `mu`, `kappa` in `s3`, `s4`, the product's value in `a0`, `a1`. -/
def V386 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ pr t3 s, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterSample c pr s) t3 ∧
    MuW env M (top + 18446744073709550960#64) (Model.instanceWeightsRust s) ∧
    R .x19 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).1 ∧
    R .x20 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).2 ∧
    R .x10 = (Model.limbs (Model.polyEvalRust pr s)).1 ∧ R .x11 = (Model.limbs (Model.polyEvalRust pr s)).2

/-- The values at the point's length (instruction 196): `V386`'s with the product's value moved to `s5`, `s6`. -/
def V392 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ pr t3 s, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterSample c pr s) t3 ∧
    MuW env M (top + 18446744073709550960#64) (Model.instanceWeightsRust s) ∧
    R .x19 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).1 ∧
    R .x20 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).2 ∧
    R .x21 = (Model.limbs (Model.polyEvalRust pr s)).1 ∧ R .x22 = (Model.limbs (Model.polyEvalRust pr s)).2

/-- A `Vec<Option<E>>` at `a` holding `xs`, its buffer allocated unless empty. -/
def EqW (env : Env) (M : MachineState) (a : Word) (xs : List (Option E)) : Prop :=
  ∃ q, VecAt (ArrayAt Layouts.OptionE.byteSize OptionEAt) M a q xs.length xs ∧
    (xs.length = 0 ∨ env.Live M q (Layouts.OptionE.byteSize * xs.length))

/-- The values at the first `sumcheck` (instruction 202): `V392`'s and the equalities at `sp + 0x58`. -/
def V404 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  V392 env top regs M t c R ∧ EqW env M (top + 18446744073709550984#64) (c.point.map some)

/-- `PointSome`'s first contract's precondition, sealed. -/
@[irreducible] def FoS (env : Env) (xs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Keccak.PointSome.Pre env xs regs m
/-- `PointSome`'s first contract's postcondition, sealed. -/
@[irreducible] def FoQ (env : Env) (xs : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Keccak.PointSome.Post env xs regs m r' m'

theorem foS {env : Env} {xs : List E} {regs : Reg → Word} {m : MachineState} :
    FoS env xs regs m ↔ Spec.Keccak.PointSome.Pre env xs regs m := by unfold FoS; rfl
theorem foQ {env : Env} {xs : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    FoQ env xs regs m r' m' ↔ Spec.Keccak.PointSome.Post env xs regs m r' m' := by unfold FoQ; rfl

theorem foW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Runtime.FromIterOptW.FnT env p i need)
    (xs : List E) :
    HoldsT env p i need (fun regs m => Runtime.FromIterOptT.FromIterPreT env regs m ∧ FoS env xs regs m)
      (fun regs m r' m' => Runtime.FromIterOptT.FromIterPostT env regs m r' m' ∧ FoQ env xs regs m r' m')
      SretVecOut AbortStop := by
  unfold FoS FoQ; exact h xs

/-- A point's `Vec<E>` header held in registers (capacity, pointer, length) and its elements at the pointer. -/
def PtW (env : Env) (M : MachineState) (cap ptr len : Word) (point : List E) : Prop :=
  ∃ n, cap = BitVec.ofNat 64 n ∧ point.length ≤ n ∧ n < 2 ^ 63 ∧ len = BitVec.ofNat 64 point.length ∧
    EListAt M ptr (point.map Model.limbs) ∧ (n = 0 ∨ env.Live M ptr (16 * n))

/-- The values at the second `sumcheck` (instruction 215): the rest `afterSc1` from `t4`, `mu`, `kappa` in `s3`,
    `s4`, the first `sumcheck`'s point in `s10`, `s2`, `s1` (one coordinate per coordinate of the claim's) and its
    value at `sp + 0xb8`, `sp + 0xc0`. -/
def V430 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ s point value t4, Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c
      (afterSc1 c (Model.instanceWeightsRust s) (Model.sumRust (Model.instanceWeightsRust s)) point value) t4 ∧
    MuW env M (top + 18446744073709550960#64) (Model.instanceWeightsRust s) ∧
    R .x19 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).1 ∧
    R .x20 = (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).2 ∧
    PtW env M (R .x26) (R .x18) (R .x9) point ∧ point.length = c.point.length ∧
    M.getMem (top + 18446744073709551080#64) = (Model.limbs value).1 ∧
    M.getMem (top + 18446744073709551088#64) = (Model.limbs value).2

/-- `sumcheck`'s precondition `Sumcheck.PreS`, sealed. -/
@[irreducible] def ScS (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Sumcheck.PreS env t claim eqs regs m
/-- `sumcheck`'s postcondition `Sumcheck.Post`, sealed. -/
@[irreducible] def ScQ (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Sumcheck.Post env t claim eqs regs m r' m'

theorem scS {env : Env} {t : Model.TState} {claim : E} {eqs : List (Option E)} {regs : Reg → Word}
    {m : MachineState} : ScS env t claim eqs regs m ↔ Sumcheck.PreS env t claim eqs regs m := by unfold ScS; rfl
theorem scQ {env : Env} {t : Model.TState} {claim : E} {eqs : List (Option E)} {regs : Reg → Word}
    {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    ScQ env t claim eqs regs m r' m' ↔ Sumcheck.Post env t claim eqs regs m r' m' := by unfold ScQ; rfl

theorem scW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Transcript.SumcheckW.FnT env p i need)
    (t : Model.TState) (claim : E) (eqs : List (Option E)) :
    HoldsT env p i need (fun regs m => Transcript.SumcheckT.PreT env regs m ∧ ScS env t claim eqs regs m)
      (fun regs m r' m' => Transcript.SumcheckT.PostT env regs m r' m' ∧ ScQ env t claim eqs regs m r' m')
      Transcript.SumcheckT.Out (Stop := AbortStop) := by
  unfold ScS ScQ; exact h t claim eqs

/-- **The first `sumcheck`'s slot** (`sp + 0xa0`, `40` bytes) and the transcript as `SlotArgs` places them. -/
theorem slot_sc {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (r : Reg → Word)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (r2 : r .x2 = top + 18446744073709550896#64)
    (r10 : r .x10 = top + 18446744073709551056#64) (r11 : r .x11 = regs .x11) :
    NextScalar.SlotArgs env Layouts.ResultVecEE.byteSize r M := by
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hO := hB.2.2.1
  have hq := proofSafe_of_owned hO
  have h1 := hO.1.2
  have e2 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have e10 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  unfold NextScalar.SlotArgs InFrame Apart
  rw [r2, r10, r11]
  simp only [Layouts.ResultVecEE.byteSize, Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 ⊢
  refine ⟨⟨by omega, h1⟩, ⟨by omega, by omega⟩, proofSafe_sp hq (by omega), .inl (by omega), ?_⟩
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq; exact .inr (by omega)
  · exact .inl (by omega)

/-- `mu`'s header words at `sp + 0x40`: its pointer and length. -/
theorem muW_words {env : Env} {M : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs) :
    ∃ q, M.getMem (a + 8#64) = q ∧ M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length ∧
      EListAt M q (xs.map Model.limbs) ∧ env.Live M q (16 * xs.length) := by
  obtain ⟨q, cap, hv, hl⟩ := h
  refine ⟨q, ?_, ?_, hv.elems, by simpa only [List.length_map, Layouts.E.byteSize] using hl⟩
  · have := hv.ptr_eq; rwa [Runtime.VecHdrT.vecPtr_eq] at this
  · have := hv.len_eq; rw [Runtime.VecHdrT.vecLen_eq] at this; simpa only [List.length_map] using this

/-- A length shifted to bytes. -/
theorem shl4 (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- **`kappa = E::sum(mu)` with values** (instructions 178 to 183): its value in `a0`, `a1`. -/
theorem p356W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    (hsc : Spec.Field.ESumCopied.spec env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, HM env ret top regs m R M ∧ V368 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 368, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HM env ret top regs m R M ∧ V356 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 356, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, pr, t3, s, hrest, hPr, h21, h22, hMu⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsv := sum_vec hmu hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsv
  obtain ⟨q, hq8, hq16, hEm, hlm⟩ := muW_words hMu
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq8 hq16
  have hes' := (hes (M.getMem (top + 18446744073709550976#64))).of_holds_out
    (hsc ((Model.instanceWeightsRust s).map Model.limbs))
  have hAr := fun (_ : True) => And.intro hq8 (And.intro hq16 (And.intro hEm hlm))
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hsv (And.intro hrest (And.intro hPr
    (And.intro h21 (And.intro h22 hMu))))))))
  clear hB hV hmu hsv hrest hPr h21 h22 hMu hq8 hq16 hEm hlm
  rv_symT hp stop [368] with [hL, hlim] using [hes']
  all_goals obtain ⟨hB, hV, hmu, hsv, hrest, hPr, h21, h22, hMu⟩ := hX.down
  all_goals obtain ⟨hq8, hq16, hEm, hlm⟩ := hAr trivial
  all_goals try exact hsv
  all_goals try (rw [hq8]; exact hEm)
  all_goals try (rg; rw [hq8]; simpa only [List.length_map, Layouts.E.byteSize] using hlm)
  all_goals try (rw [hq16, shl4, List.length_map])
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
  refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩, rfl⟩,
    vec_rd hmu (by decide) (by omega) hret1_14.1 rd⟩, pr, t3, s,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 (fun a h _ => rd a h) fun _ h => h.elim⟩,
    prv_keep hPr (prv_live hPr hV) hh.2 (rd _ (by tn)) (rd _ (by tn)), h21, h22,
    muW_keep hMu (by tn) hh.1 fun b hb => ?_, ?_, ?_⟩
  · rcases hb with hb | hb
    · exact hh.2 b hb
    · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
      exact rd b (by omega)
  all_goals simp only [Tactic.rf, limbs_sumRust]

set_option rv_sym.heap true in
/-- **`poly_eval(product, s)` with values** (instructions 184 to 192) through `peW`: its value in `a0`, `a1`,
    `kappa` moved to `s3`, `s4`. -/
theorem p368W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, HM env ret top regs m R M ∧ V386 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HM env ret top regs m R M ∧ V368 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 368, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, pr, t3, s, hrest, hPr, h21, h22, hMu, h10, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hos := own_vec (sp := top + 18446744073709550896#64) hV hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hos
  have hpS : PeS pr s (fun r => if r = .x10 then M.getMem (top + 18446744073709550944#64) else
      if r = .x11 then M.getMem (top + 18446744073709550952#64) else if r = .x12 then R .x21 else R .x22) M := by
    rw [peS]
    simp only [reduceCtorEq, ↓reduceIte, h21, h22]
    exact ⟨⟨by rw [hPr.2.1, List.length_map], hPr.1⟩, trivial, trivial⟩
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h8 (And.intro h10 h11)))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hos (And.intro hrest hMu)))))
  clear hB hV hmu hos hrest hMu hPr
  rv_symT hp stop [386] with [hL, hlim] using [peW hpe pr s]
  · exact hX.down.2.2.2.1
  · rw [peS] at hpS ⊢
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hpS ⊢
    exact hpS
  obtain ⟨hB, hV, hmu, -, hrest, hMu⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
  have hq := hret1_16
  rw [peQ] at hq
  refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩, rfl⟩,
    vec_rd hmu (by decide) (by omega) hret1_14.1 rd⟩, pr, t3, s,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 (fun a h _ => rd a h) fun _ h => h.elim⟩,
    muW_keep hMu (by tn) hh.1 fun b hb => ?_, ?_, ?_, ?_, ?_⟩
  · rcases hb with hb | hb
    · exact hh.2 b hb
    · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
      exact rd b (by omega)
  · simp only [Tactic.rf]
  · simp only [Tactic.rf]
  · simp only [Tactic.rf]; exact hq.1
  · simp only [Tactic.rf]; exact hq.2

set_option rv_sym.heap true in
/-- **The point's length with values** (instructions 193 to 195): the product's value into `s5`, `s6`. -/
theorem p386W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, (HM env ret top regs m R M ∧ R .x10 = M.getMem (regs .x15 + 40#64)) ∧ V392 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HM env ret top regs m R M ∧ V386 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, pr, t3, s, hrest, hMu, h19, h20, h10, h11⟩
  have hc0 := hB.1.2.1
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h8 (And.intro h10 h11)))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hrest (And.intro hMu
    (And.intro h19 h20))))))
  clear hB hV hmu hrest hMu h19 h20
  rv_symT hp stop [392] with [hstk]
  obtain ⟨hB, hV, hmu, hrest, hMu, h19, h20⟩ := hX.down
  exact hok _ _ ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB, hV⟩, rfl⟩, hmu⟩, rfl⟩, pr, t3, s, hrest, hMu, h19, h20, rfl, rfl⟩

set_option rv_sym.heap true in
/-- **The equalities with values** (instructions 196 to 201) through `FromIterOptW.FnT`: `claim.point.map some` at
    `sp + 0x58`. -/
theorem p392W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hfo : Runtime.FromIterOptW.FnT env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, HE env ret top regs m R M ∧ V404 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (HM env ret top regs m R M ∧ R .x10 = M.getMem (regs .x15 + 40#64)) ∧ V392 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, h10⟩, pr, t3, s, hrest, hMu, h19, h20, h21, h22⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsrc := src_claim hB hC (by omega)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  obtain ⟨-, ⟨qp, cp, hvp, hlp⟩, -, -⟩ := claimAt_keep hCA hB hC (by omega) hS hT
  have hqp : M.getMem (regs .x15 + 32#64) = qp := by
    have := hvp.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    simpa only [Layouts.KeccakClaim.point, BitVec.reduceAdd] using this
  have hlen : M.getMem (regs .x15 + 40#64) = BitVec.ofNat 64 c.point.length := by
    have := hvp.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    simpa only [Layouts.KeccakClaim.point, BitVec.reduceAdd, List.length_map] using this
  have hEp := hvp.elems
  unfold Env.Live at hlp
  simp only [Layouts.E.byteSize, List.length_map] at hlp
  have hlay := env.layout
  have hAr := fun (_ : True) => And.intro hqp (And.intro hlen (And.intro hEp hlp))
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h8 h10))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hsrc (And.intro hrest (And.intro hMu
    (And.intro h19 (And.intro h20 (And.intro h21 h22)))))))))
  clear hB hV hmu hsrc hrest hMu h19 h20 h21 h22 hqp hlen hEp hlp hvp
  rv_symT hp stop [404] with [hL, hlim] using [foW hfo c.point]
  · exact hX.down.2.2.2.1.1
  · exact hX.down.2.2.2.1.2.1
  · exact hX.down.2.2.2.1.2.2
  · obtain ⟨hqp, hlen, hEp, hlp⟩ := hAr trivial
    rw [foS]
    simp only [Spec.Keccak.PointSome.Pre, SretPre, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hqp, hlen, shl4]
    simp only [Layouts.E.byteSize]
    have := (env.next M).isLt
    refine ⟨?_, by simpa only [List.length_map] using hEp, ?_, ⟨.inl (by omega), by omega⟩⟩
    · rv_closeT
    · rw [toNat_add_ofNat (by omega)]
  obtain ⟨hB, hV, hmu, -, hrest, hMu, h19, h20, h21, h22⟩ := hX.down
  have hso : ∀ r a, SretVecOut r M a → r .x10 = top + 18446744073709550984#64 →
      (top.toNat - 632 ≤ a.toNat ∧ a.toNat < top.toNat - 632 + 24) ∧
        (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := fun r a ha h10 => by
    unfold SretVecOut at ha
    rw [h10] at ha
    exact slot_in (by decide) (by decide) (by decide) (by omega) ha
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (hso _ a ha (by rg)).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (hso _ a ha (by rg)).2)
  have hh := heap_call hret1_14 hnM hlim fun a ha => (hso _ a ha (by rg)).2.1
  have hV1 : ProdV env top m1 := by
    refine vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    have := (hso _ a h (by rg)).1
    omega
  have hmu1 : MuV env top m1 := by
    refine vec_rd' (k := 656) (c := 18446744073709550960#64) hmu (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    have := (hso _ a h (by rg)).1
    omega
  have hq := hret1_24
  rw [foQ] at hq
  simp only [Spec.Keccak.PointSome.Post, Spec.Keccak.PointSome.NewVecOptE, Lprog.updReg_apply, Tactic.rf,
    reduceCtorEq, ↓reduceIte] at hq
  obtain ⟨q, hv, hfr⟩ := hq
  refine hok _ _ ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩, hmu1⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, ⟨pr, t3, s,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 rd fun a ha => ⟨(hso _ a ha (by rg)).2.1, by
      have := (hso _ a ha (by rg)).2.2; omega⟩⟩,
    muW_keep hMu (by tn) hh.1 fun b hb => ?_, h19, h20, h21, h22⟩, q, ?_, ?_⟩
  · rcases hb with hb | hb
    · exact hh.2 b hb
    · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
      exact rd b (by omega) fun h => by have := (hso _ b h (by rg)).1; omega
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hv
  · rcases hfr with h0 | hf
    · exact .inl h0
    · unfold Env.Fresh at hf; unfold Env.Live; exact .inr (by omega)

set_option rv_sym.heap true in
/-- **An `Err` of `sumcheck` with values** (instruction 280): the run fails, and the result holds `Err`. -/
theorem e560W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10))) ∧
      Spec.Keccak.VerifyLayer.Post env t c regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 560, ret, top⟩ :: rest, R, M⟩ := by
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
/-- **The first `sumcheck(value, 3, &equalities)` with values** (instructions 202 to 214) through
    `SumcheckW.FnT`, then the branch on its tag: `Err` (280) where the run fails, or the point in `s10`, `s2`, `s1`
    and the rest `afterSc1` (215). The claim's point is not empty (`hne`): `Sumcheck.PreS` asks an allocated or
    static slice even when it is empty, and an empty `Vec`'s pointer is not known to lie below `NEXT`. -/
theorem p404W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 720 + needC ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hne : c.point ≠ [])
    (herr : ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 560, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G3 env ret top regs m R M ∧ V430 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HE env ret top regs m R M ∧ V404 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hHV
  obtain ⟨hHE, hV4⟩ := hHV
  obtain ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, heq⟩ := hHE
  obtain ⟨⟨pr, t3, s, hrest, hMu, h19, h20, h21, h22⟩, q, hvq, hlq⟩ := hV4
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hc0 hn0
  have hef := eq_vec heq hWM hnM
  have hlen0 : (c.point.map some).length ≠ 0 := by simpa only [List.length_map, ne_eq, List.length_eq_zero_iff]
  have hLq : env.Live M q (Layouts.OptionE.byteSize * (c.point.map some).length) := hlq.resolve_left hlen0
  have hq8 : M.getMem (top + 18446744073709550992#64) = q := by
    have := hvq.ptr_eq; rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this; simpa using this
  have hq16 : M.getMem (top + 18446744073709551000#64) = BitVec.ofNat 64 (c.point.map some).length := by
    have := hvq.len_eq; rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this; simpa using this
  have hsS := fun (r : Reg → Word) (r2 : r .x2 = top + 18446744073709550896#64)
      (r10 : r .x10 = top + 18446744073709551056#64) (r11 : r .x11 = regs .x11)
      (r12 : r .x12 = (Model.limbs (Model.polyEvalRust pr s)).1)
      (r13 : r .x13 = (Model.limbs (Model.polyEvalRust pr s)).2) (r15 : r .x15 = q)
      (r16 : r .x16 = BitVec.ofNat 64 (c.point.map some).length) =>
    (scS (env := env) (t := t3) (claim := Model.polyEvalRust pr s) (eqs := c.point.map some) (regs := r)
      (m := M)).2 ⟨r11 ▸ hrest.2, slot_sc r hB hlim hT r2 r10 r11, r12, r13, ⟨r16, by
        unfold Env.Live at hLq; have := (env.next M).isLt; rw [r15]; exact ⟨by omega, hvq.elems⟩⟩,
        .inl (by rw [r15]; exact hLq)⟩
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h8 (And.intro h21 h22)))))
  rv_introT hR
  have hX := PLift.up (And.intro hV (And.intro hmu (And.intro hrest (And.intro hMu (And.intro h19 h20)))))
  clear hV hmu heq hrest hMu h19 h20 hvq hlq hLq
  rv_symT hp stop [560, 430] with [hL, hlim] using [scW hsc t3 (Model.polyEvalRust pr s) (c.point.map some)]
  · exact hB.2.1.1.2.2.2
  · exact hsS _ (by rg) (by rg) (by rg) (by rg) (by rg) (by rg; exact hq8) (by rg; exact hq16)
  all_goals
    obtain ⟨hV, hmu, hrest, hMu, h19, h20⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    have hso : ∀ r a, Transcript.SumcheckT.Out r M a → r .x10 = top + 18446744073709551056#64 →
        r .x11 = regs .x11 → ((top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 560 + 40) ∧
          (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)) ∨
          InRange (regs .x11) Layouts.Sponge.byteSize a ∨
            a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun r a ha h10 h11 => by
      unfold Transcript.SumcheckT.Out NextScalar.Out at ha
      rw [h10, h11] at ha
      rcases ha with h | h | h
      · exact .inl (slot_in (by decide) (by decide) (by decide) (by omega) h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      rcases hso _ a ha (by rg) (by rg) with h | h | h
      · exact .inl h.2
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 hT1.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hh := heap_call hret1_14 hnM hlim fun a ha => by
      rcases hso _ a ha (by rg) (by rg) with h | h | h
      · exact h.2.1
      · have := tr_out_ge hC.tO hT (.inl h); omega
      · have := tr_out_ge hC.tO hT (.inr h); omega
    have hmu1 : MuV env top m1 := by
      refine vec_rd' (k := 656) (c := 18446744073709550960#64) hmu (by decide) (by decide) (by omega)
        hret1_14.1 rd ?_
      intro a h1 h2 h
      have q1 : top.toNat - 720 ≤ a.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
      have q2 : a.toNat < top.toNat := by omega
      rcases hso _ a h (by rg) (by rg) with h | h | h
      · omega
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inl h)
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inr h)
    have hMu1 := muW_keep hMu (by tn) hh.1 fun b hb => by
      rcases hb with hb | hb
      · exact hh.2 b hb
      · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
        refine rd b (by omega) fun h => ?_
        rcases hso _ b h (by rg) (by rg) with h | h | h
        · omega
        · exact frame_not_tr hC.tO hlim hnx (by omega) (by omega) (.inl h)
        · exact frame_not_tr hC.tO hlim hnx (by omega) (by omega) (.inr h)
    have hq := hret1_31
    rw [scQ] at hq
    simp only [Sumcheck.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat,
      Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag] at hq
  all_goals
    rcases hr : (Model.TM.sumcheck (Model.polyEvalRust pr s) 3 (c.point.map some)).run t3 with _ | ⟨⟨pt, v⟩, t4⟩ <;>
      rw [hr] at hq
  · exact herr _ _ ⟨⟨⟨rfl, rfl⟩, hB1⟩, hrest.1.trans (run_sc1_none hr)⟩
  · obtain ⟨⟨ptr, cap, hv, -⟩, -, -⟩ := hq
    have h1 := hv.cap_eq
    have h2 := hv.cap_lt
    rw [Runtime.VecHdrT.vecCap_eq] at h1
    simp only [BitVec.add_zero] at h1
    rw [h1] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · exact absurd (by simpa only [BitVec.add_zero] using hq) hc
  · obtain ⟨⟨ptr, cap, hv, hfr⟩, hval, hT4⟩ := hq
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, hB1, hmu1⟩, s, pt, v, t4,
      ⟨hrest.1.trans (run_sc1_some hr), hT4⟩, hMu1, h19, h20, ?_, ?_, ?_, ?_⟩
    · have hv' := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc).1
      simp only [BitVec.reduceAdd] at hv'
      simpa only [Tactic.rf] using hv'
    · simp only [Tactic.rf]
      have e1 := hv.cap_eq
      have e2 := hv.ptr_eq
      have e3 := hv.len_eq
      rw [Runtime.VecHdrT.vecCap_eq] at e1
      rw [Runtime.VecHdrT.vecPtr_eq] at e2
      rw [Runtime.VecHdrT.vecLen_eq] at e3
      simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, List.length_map] at e1 e2 e3
      have hl := hv.len_le
      simp only [List.length_map] at hl
      refine ⟨cap, e1, hl, hv.cap_lt, e3, by rw [e2]; exact hv.elems, ?_⟩
      rcases hfr with h0 | hf
      · exact .inl h0
      · rw [e2]; unfold Env.Fresh at hf; unfold Env.Live; simp only [Layouts.E.byteSize] at hf
        exact .inr (by omega)
    · simpa only [List.length_map] using sumcheck_length _ _ _ _ _ _ hr
    · unfold EAt at hval
      simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hval
      exact hval.1
    · unfold EAt at hval
      simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hval
      exact hval.2

/-- **From the first grind (instruction 153) to the second `sumcheck` (215), with values**: every `Err` stored into
    the result where the run fails, returned through `hret`. -/
theorem partsBW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needI needE needP needF needC : Nat} (hnB : 720 + needB ≤ need)
    (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need) (hnI : 720 + needI ≤ need) (hnE : 720 + needE ≤ need)
    (hnP : 720 + needP ≤ need) (hnF : 720 + needF ≤ need) (hnC : 720 + needC ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.SumcheckRoundPolyW.GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SumcheckW.SmF env p L.sample.idx needS)
    (hiw : InstanceWeightsW.FnT env p L.instanceWeights.idx needI)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    (hesP : Spec.Field.ESumCopied.spec env p L.sumCopiedIterE.idx needE)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfo : Runtime.FromIterOptW.FnT env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needF)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hne : c.point ≠ [])
    (hret : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10))) ∧
      Spec.Keccak.VerifyLayer.Post env t c regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩)
    (hG3 : ∀ R M, G3 env ret top regs m R M ∧ V430 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1 env ret top regs m R M ∧ V306 env top regs M t c →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have k404 := p404W env p i L hp hL hnC hsc hstop hstk hal hW hC hT hne (e560W env p i L hp hlim hW hC hret) hG3
  have k386 := p386W env p i L hp hlim hal hW hC
    (p392W env p i L hp hL hnF hfo hstop hstk hal hW hC hCA hS hT k404)
  have k344 := p344W env p i L hp hL hnI hiw hstop hstk hal hW hC hT
    (p356W env p i L hp hL hnE hes hesP hstk hal hW hC hT (p368W env p i L hp hL hnP hpe hstk hal hW hC hT k386))
  exact p306W env p i L hp hL hnB hgb hstk hal hW hC hT (p314W env p i L hp hL hnG hgc hstop hstk hal hW hC hT
    (e328W env p i L hp hlim hW hC hret) (p336W env p i L hp hL hnS hsa hstop hstk hal hW hC hT k344))

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.muW_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.muW_words

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p356W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p356W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p368W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p368W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p386W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p386W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p392W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p392W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.slot_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.slot_sc

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e560W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e560W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p404W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p404W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.partsBW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.partsBW
