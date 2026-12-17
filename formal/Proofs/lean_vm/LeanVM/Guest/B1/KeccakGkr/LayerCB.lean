/-
  LeanVM.Guest.B1.KeccakGkr.LayerCB

  `keccak_layer`'s instance weights and Horner sections, completely.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.LayerT
import Mathlib.Tactic.IntervalCases

/-!
# The instance weights and the product at `s`, completely

* `rmfe_vals`: on an evaluated valuation the values the block stores are the instance weights at
  `s` and their sum (the block's masks, `maskRun` on its statements but the loads);
  `rmfe_complete`: with those words in the next claim's record, the block holds.
* `point_complete`, `horner_complete`: the point's section and the Horner chain hold by their
  equations.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- A load statement. -/
def loadB : Stmt → Bool
  | .atom (.load ..) => true
  | _ => false

/-- The block but its stores. -/
def rmfePure (o : ℕ) : List Stmt := (rmfeBlockT o).filter fun s ↦ !loadB s

/-- The block's masks, checked on its statements but the loads. -/
def rmfeCheckP (o : ℕ) : Bool :=
  match maskRun (.n (o + 482)) [(.n (o + 482), 2)] (rmfePure o) with
  | some st => (List.range 16).all (fun i ↦ st.lookup (.n (o + rmfeStores.getD i 0)) ==
      some (embedLit.getD i 0)) && st.lookup (.n (o + 563)) == some embedXor
  | none => false

theorem rmfeCheckP_true {o : ℕ} (ho : LayOff o) : rmfeCheckP o = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfePure_kernel {o : ℕ} (ho : LayOff o) :
    (rmfePure o).all isAtom = true ∧ resid (atomsL (rmfePure o)) = [] := by
  rcases ho with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem rmfe_kernel {o : ℕ} (ho : LayOff o) : (rmfeBlockT o).all isAtom = true ∧
    resid (atomsL (rmfeBlockT o)) =
      (List.range 16).map (fun i ↦ .load (.n (o + rmfeStores.getD i 0)) (.n (valf% «keccak_layer» "out")) (6 + i)) ++
        [.load (.n (o + 563)) (.n (valf% «keccak_layer» "out")) 1] := by
  rcases ho with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The values the block stores**: the instance weights at `s`, and their sum. -/
theorem rmfe_vals {o : ℕ} (ho : LayOff o) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ rmfeBlockT o, GoodS rd S w σ s) :
    (∀ i < 16, σ (.n (o + rmfeStores.getD i 0)) =
      (keccakInstanceWeights (σ (.n (o + 482)))).getD i 0) ∧
      σ (.n (o + 563)) = sumE (keccakInstanceWeights (σ (.n (o + 482)))) := by
  obtain ⟨hall, hr⟩ := rmfePure_kernel ho
  have h : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (rmfePure o) True (fun _ ↦ True) :=
    block_holds hall hσ (fun s hs ↦ hg s (List.mem_filter.mp hs).1) (by rw [hr]; simp) trivial
  have hc := rmfeCheckP_true ho
  unfold rmfeCheckP at hc
  split at hc
  · rename_i st hst
    have hok0 : MaskOk σ (σ (.n (o + 482))) [(.n (o + 482), 2)] := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (pe_two _).symm
    obtain ⟨hok, -⟩ := maskRun_sound hst hok0 h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨hst16, hk⟩ := hc
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [hok.lookup (hst16 i hi), ← keccakInstanceWeights_getD_pe _ hi]
    · rw [hok.lookup hk, ← sumE_keccakInstanceWeights]
  · cases hc

/-- **The instance weights, completely**: with the weights at `s` and their sum in the next
claim's record, the block holds. -/
theorem rmfe_complete {o : ℕ} (ho : LayOff o) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ rmfeBlockT o, GoodS rd S w σ s)
    (hmu : ∀ i < 16, LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) (6 + i)
      ((keccakInstanceWeights (σ (.n (o + 482)))).getD i 0))
    (hkap : LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 1 (sumE (keccakInstanceWeights (σ (.n (o + 482)))))) :
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (rmfeBlockT o) next kret := by
  obtain ⟨hall, hr⟩ := rmfe_kernel ho
  obtain ⟨hv, hv625⟩ := rmfe_vals ho hσ hg
  refine block_holds hall hσ hg ?_
  rw [hr]
  intro a ha
  left
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    show LoadHolds rd _ _ _
    rw [hv i hi']; exact hmu i hi'
  · rw [List.mem_singleton] at ha
    subst ha
    show LoadHolds rd _ _ _
    rw [hv625]; exact hkap

theorem point_kernel {first : ℕ} (hf : first < 2) :
    (pointT (layOff first)).all isAtom = true ∧ resid (atomsL (pointT (layOff first))) = [] := by
  interval_cases first
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The point, completely**: the section holds by its equations. -/
theorem point_complete {first : ℕ} (hf : first < 2) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ pointT (layOff first), GoodS rd S w σ s) :
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (pointT (layOff first)) next kret := by
  obtain ⟨hall, hr⟩ := point_kernel hf
  exact block_holds hall hσ hg (by rw [hr]; simp)

/-- The Horner section of a specialization. -/
def hornerS (first : ℕ) : List Stmt :=
  hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 834) (layOff first + 916)

theorem horner_kernel {first : ℕ} (hf : first < 2) :
    (hornerS first).all isAtom = true ∧ resid (atomsL (hornerS first)) = [] := by
  interval_cases first
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The product at `s`, completely**: the chain holds by its equations. -/
theorem horner_complete {first : ℕ} (hf : first < 2) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ hornerS first, GoodS rd S w σ s) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ (hornerS first) next kret := by
  obtain ⟨hall, hr⟩ := horner_kernel hf
  exact block_holds hall hσ hg (by rw [hr]; simp)

end
end LeanVM.Guest.B1.VerifySub
