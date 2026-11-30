/-
  Rv64mc.Proof.Whir.EvaluateBasisC

  `verify_stacked_opening`'s closure `evaluate_basis` (function 88) two-sided (finding D1 of track P7): where every
  claim's weight fits the point (`StackClaimsOkB.StackClaimsOk`, the no-abort campaign's precondition), the mirror
  `StackedOpening.basisRust` answers, and the closure returns its answer (`PostC`). The functional contract
  (`EvaluateBasisW.FnT`) says only `∀ v, basisRust … = some v → result = v`; the Model's answer existing is a fact
  of the entry's memory alone (`basis_some`): each weight's mirror answers at every point of its length (`WFit`,
  read off `StackClaimsOk`'s words with `StackWeightAt`), and the scales are as many as the claims (`PreT`). Where a
  weight does not fit, the Rust code panics (`assert_eq!` in `eq_eval`, `ring_weight`, `dot`, or a slice index), so
  the precondition costs a caller nothing it does not already owe for `MainSpecB`.

  `basisOk_of` states the fact as `verify_whir`'s `BasisOk` (track P7, `VerifyWhirW.Defs`): every point of `n`
  coordinates, from the claims and scales in memory where `verify_stacked_opening` calls `verify_whir`.

  ## Main definitions

  * `WFit`, `PreC`, `PostC`, `FnC`, `specWC`, `FnBC`

  ## Main results

  * `evaluate_isSome`, `mapM_isSome`, `basis_isSome`, `wfit_of_at`, `basisOk_of`, `basis_some`
  * `fnC`, `ofC`, `fnBC`
-/

import Rv64mc.Proof.Whir.EvaluateBasisW
import Rv64mc.Proof.Whir.EvaluateBasisB
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Whir.EvaluateBasisC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir.StackWeight (StackWeightAt)
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)
open Rv64mc.Proof.Whir.StackClaimsOkB (WeightOk StackClaimsOk)

/-! ## The Model answers -/

/-- **A weight fits an opening point of `n` variables**, in the Model's terms: `StackClaimsOkB.WeightOk`. -/
def WFit (n : Nat) : Model.StackWeightRust → Prop
  | .eq point => point.length = n
  | .ring w => w.point.length = n
  | .placedRing pl w => pl.variableCount ≤ n ∧ w.point.length = pl.variableCount

/-- A fitting weight's mirror answers at every point of `n` coordinates. -/
theorem evaluate_isSome {n : Nat} {w : Model.StackWeightRust} {x : List E} (hw : WFit n w) (hx : x.length = n) :
    (w.evaluate x).isSome := by
  cases w with
  | eq point =>
    simp only [WFit] at hw
    rw [Model.StackWeightRust.evaluate, Model.eqEvalRust_eq (by omega)]; rfl
  | ring w =>
    simp only [WFit] at hw
    rw [Model.StackWeightRust.evaluate, w.evaluate_eq (by omega)]; rfl
  | placedRing pl w =>
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨a, ha⟩ : ∃ a, pl.eqAbove x = some a := by
      unfold Model.PlacementRust.eqAbove
      exact ⟨_, Model.eqEvalRust_eq (by simp [Model.selectorPointRust])⟩
    obtain ⟨b, hv⟩ : ∃ b, w.evaluate (x.take pl.variableCount) = some b :=
      ⟨_, w.evaluate_eq (by simp only [List.length_take]; omega)⟩
    simp only [Model.StackWeightRust.evaluate, ha, hv]; rfl

/-- `mapM` of a function that answers on every element answers, as many values as elements. -/
theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → ∃ ws, l.mapM f = some ws ∧ ws.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    obtain ⟨ws, hws, hl⟩ := mapM_isSome f l fun a' ha' => h a' (by simp [ha'])
    refine ⟨b :: ws, ?_, by simp [hl]⟩
    rw [List.mapM_cons, hb, hws]; rfl

/-- **`basisRust` answers** where every weight fits and the scales are as many as the claims. -/
theorem basis_isSome {n : Nat} {cs : List (Model.StackWeightRust × E)} {scales pt : List E}
    (hw : ∀ c ∈ cs, WFit n c.1) (hs : scales.length = cs.length) (hp : pt.length = n) :
    (StackedOpening.basisRust cs scales pt).isSome := by
  obtain ⟨ws, hws, hl⟩ := mapM_isSome (fun c : Model.StackWeightRust × E => c.1.evaluate pt) cs
    fun c hc => evaluate_isSome (hw c hc) hp
  simp only [StackedOpening.basisRust, hws, Option.bind_eq_bind, Option.bind_some,
    Model.dotRust_eq (show scales.length = ws.length by omega)]
  rfl

/-! ## The weights' words -/

/-- A `Vec`'s length word, as a number, is its length. -/
theorem vec_len {M : MachineState} {a ptr : Word} {cap : Nat} {xs : List (Word × Word)}
    (h : VecAt EListAt M a ptr cap xs) : (M.getMem (a + 16#64)).toNat = xs.length := by
  have hl := h.len_eq
  have := h.len_le
  have := h.cap_lt
  simp only [vecLen, Layouts.Vec.len] at hl
  rw [hl, BitVec.toNat_ofNat]; omega

/-- **`StackClaimsOkB.WeightOk` of the weight `w` at `a` is `WFit`.** -/
theorem wfit_of_at {env : Env} {M : MachineState} {a : Word} {n : Nat} {w : Model.StackWeightRust}
    (hat : StackWeightAt env M a w) (hok : WeightOk n a M) : WFit n w := by
  obtain ⟨h1, h2, h3⟩ := hok
  cases w with
  | eq point =>
    obtain ⟨ht, ptr, cap, hv, -⟩ := hat
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Eq.tag, Layouts.StackWeight.Eq.f0,
      BitVec.add_zero] at ht hv
    have hl := vec_len hv
    rw [BitVec.add_assoc] at hl
    have := h1 ht
    simp only [WFit, List.length_map] at hl ⊢
    simp only [BitVec.reduceAdd] at hl this
    omega
  | ring w =>
    obtain ⟨ht, ⟨ptr, cap, hv, -⟩, -⟩ := hat
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Ring.tag, Layouts.StackWeight.Ring.f0,
      Layouts.RingWeight.point, BitVec.add_zero] at ht hv
    have hl := vec_len hv
    rw [BitVec.add_assoc] at hl
    have := h2 ht
    simp only [WFit, List.length_map] at hl ⊢
    simp only [BitVec.reduceAdd] at hl this
    omega
  | placedRing pl w =>
    obtain ⟨hvar, hvl, -, ⟨ptr, cap, hv, -⟩, -⟩ := hat
    simp only [Layouts.StackWeight.PlacedRing.f0, Layouts.StackWeight.PlacedRing.f1, Layouts.Placement.variables,
      Layouts.RingWeight.point, BitVec.add_zero, Nat.add_zero] at hvar hv
    have hl := vec_len hv
    have hc := hv.cap_eq
    have hcl := hv.cap_lt
    simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at hc
    have n0 : M.getMem a ≠ 0x8000000000000000#64 := fun h => by
      rw [hc] at h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have n1 : M.getMem a ≠ 0x8000000000000001#64 := fun h => by
      rw [hc] at h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    obtain ⟨hle, heq⟩ := h3 n0 n1
    simp only [WFit, List.length_map] at hl ⊢
    rw [heq, hvar, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvl] at hl
    rw [hvar, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvl] at hle
    omega

/-- **`verify_whir`'s `BasisOk`, from memory**: where the claims `cs` sit at `ptr` and each one's weight fits `n`
    coordinates, and the scales are as many as the claims, the closure's mirror answers at every point of `n`
    coordinates. -/
theorem basisOk_of {env : Env} {M : MachineState} {ptr : Word} {n : Nat} {cs : List (Model.StackWeightRust × E)}
    {scales : List E} (hc : StackedOpening.ClaimsAt env M ptr cs) (hok : StackClaimsOk n ptr cs.length M)
    (hs : scales.length = cs.length) :
    ∀ pt : List E, pt.length = n → (StackedOpening.basisRust cs scales pt).isSome := by
  intro pt hp
  refine basis_isSome (fun c hcm => ?_) hs hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcm
  have hat := (hc.2 k hk).1
  simp only [Layouts.StackClaim.f0, Nat.add_zero] at hat
  exact wfit_of_at hat (hok k hk)

/-! ## The contract -/

/-- The precondition: `EvaluateBasisW.PreF` and every claim's weight fitting the point (`EvaluateBasisB.PreB`'s). -/
def PreC (env : Env) (cs : List (Model.StackWeightRust × E)) (scales point : List E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  EvaluateBasisW.PreF env cs scales point regs m ∧
    StackClaimsOk (regs .x12).toNat (m.getMem (regs .x10)) (m.getMem (regs .x10 + 8#64)).toNat m

/-- **Two-sided**: the mirror answers, and the result's limbs are its answer. -/
def PostC (cs : List (Model.StackWeightRust × E)) (scales point : List E) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  ∃ v, StackedOpening.basisRust cs scales point = some v ∧ r' .x10 = (Model.limbs v).1 ∧
    r' .x11 = (Model.limbs v).2

/-- **`evaluate_basis`' two-sided functional total contract.** -/
def FnC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs scales point, HoldsT env p i need (PreC env cs scales point) (PostC cs scales point) (Stop := AbortStop)

/-- **`evaluate_basis`' two-sided windowed partial contract.** -/
def specWC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs scales point, HoldsW env p i need (PreC env cs scales point) (PostC cs scales point)

/-- **The mirror answers at the entry**: `basisOk_of` at the closure's captures. -/
theorem basis_some {env : Env} {cs : List (Model.StackWeightRust × E)} {scales point : List E}
    {regs : Reg → Word} {m : MachineState} (h : PreC env cs scales point regs m) :
    ∃ v, StackedOpening.basisRust cs scales point = some v := by
  obtain ⟨⟨hT, ⟨⟨-, hc, hcnt, -, sp, scap, hsv, -⟩, ⟨hxl, -⟩, hxL⟩⟩, hok⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, hsl, -⟩ := hT
  have hcL := hc.1
  have hcl : cs.length < 2 ^ 64 := by
    unfold Env.Live at hcL; have := (env.next m).isLt
    simp only [Layouts.StackClaim.byteSize] at hcL; omega
  simp only [StackedOpening.basisClaims, StackedOpening.basisCount, StackedOpening.basisScales,
    BitVec.add_zero] at hc hcnt hsv hsl
  have hn : (m.getMem (regs .x10 + 8#64)).toNat = cs.length := by
    rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  have hsc : scales.length = cs.length := by
    have := vec_len hsv
    simp only [List.length_map] at this
    rw [← this, hsl, hn]
  have hpl : point.length = (regs .x12).toNat := by
    have hb : point.length < 2 ^ 64 := by
      unfold Env.Live at hxL; have := (env.next m).isLt; simp only [Layouts.E.byteSize] at hxL; omega
    rw [hxl, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  rw [hn] at hok
  exact Option.isSome_iff_exists.mp (basisOk_of hc hok hsc point hpl)

/-- **`FnT` gives the two-sided contract**: the mirror's answer exists at the entry, and `FnT` says the result is
    it. -/
theorem fnC {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : EvaluateBasisW.FnT env p i need) :
    FnC env p i need := fun cs scales point =>
  Isa.TContract.mono (h cs scales point)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, hP.1, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => by
      obtain ⟨v, hv⟩ := basis_some hP
      exact ⟨⟨ha, hf, hs, v, hv, hq v hv⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

theorem ofC {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnC env p i need) : specWC env p i need :=
  fun cs scales point => (h cs scales point).holds_abort_code

/-- **With no abort**: `EvaluateBasisB`'s precondition, the claims, scales and point (`StackedOpening.BasisPre`);
    the closure returns, within `ebBudget`, the mirror's answer, which exists. -/
def FnBC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs scales point, HoldsT env p i need
    (fun regs m => EvaluateBasisB.PreB env regs m ∧ StackedOpening.BasisPre env cs scales point regs m)
    (fun regs m r' m' => (env.next m').toNat ≤ (env.next m).toNat + EvaluateBasisB.ebBudget regs m ∧
      PostC cs scales point regs m r' m')

theorem fnBC {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (hB : HoldsT env p i need (EvaluateBasisB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + EvaluateBasisB.ebBudget regs m))
    (h : FnC env p i need) : FnBC env p i need := fun cs scales point =>
  Isa.TContract.mono (HoldsT.and_both hB (h cs scales point))
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hP, hX⟩, h5⟩, hw⟩ =>
      ⟨⟨h1, h2, h3, h4, ⟨hP, ⟨hP.1, hX⟩, hP.2.1⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨_, hb⟩, hq⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, hb, hq⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.EvaluateBasisC
