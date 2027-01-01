/-
  LeanVM.Guest.B1.KeccakGkr.LayerCB

  `keccak_layer`'s instance weights and Horner sections, completely.
-/

module

import LeanVM.Guest.ValRef
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.LayerT
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# The instance weights and the product at `s`, completely

* `rmfe_vals`: on an evaluated valuation the values the block stores are the instance weights at
  `s` and their sum (the block's masks, `maskRun` on its statements but the loads);
  `rmfe_complete`: with those words in the next claim's record, the block holds.
* `point_complete`, `horner_complete`: the point's section and the Horner chain hold by their
  equations.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- A load statement. -/
def loadB : Stmt → Bool
  | .atom (.load ..) => true
  | _ => false

/-- The block but its stores. -/
def rmfePure (s : ℕ) : List Stmt := (rmfeBlockT s).filter fun t ↦ !loadB t

/-- The pass skips the loads. -/
theorem maskRun_loads (sv : V) : ∀ (l : List Stmt) (st : List (V × ℕ)),
    maskRun sv st (l.filter fun s ↦ !loadB s) = maskRun sv st l
  | [], _ => rfl
  | s :: l, st => by
    cases hs : loadB s with
    | true =>
      have h : maskStep sv st s = some st := by
        cases s with
        | atom a => cases a <;> first | rfl | simp [loadB] at hs
        | _ => simp [loadB] at hs
      rw [List.filter_cons_of_neg (by simp [hs]), maskRun_loads sv l, maskRun, h]
    | false =>
      rw [List.filter_cons_of_pos (by simp [hs]), maskRun, maskRun]
      split
      · exact maskRun_loads sv l _
      · rfl

theorem rmfePure_kernel {s : ℕ} (ho : LayS s) :
    (rmfePure s).all isAtom = true ∧ resid (atomsL (rmfePure s)) = [] := by
  rcases ho with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem rmfe_kernel {s : ℕ} (ho : LayS s) : (rmfeBlockT s).all isAtom = true ∧
    resid (atomsL (rmfeBlockT s)) =
      (List.range 16).map (fun i ↦ .load (.n (s + rmfeStores.getD i 0)) (.n v% "out") (6 + i)) ++
        [.load (.n (s + 81)) (.n v% "out") 1] := by
  rcases ho with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The values the block stores**: the instance weights at `s`, and their sum. -/
theorem rmfe_vals {s : ℕ} (ho : LayS s) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ t ∈ rmfeBlockT s, GoodS rd S w σ t) :
    (∀ i < 16, σ (.n (s + rmfeStores.getD i 0)) =
      (keccakInstanceWeights (σ (.n s))).getD i 0) ∧
      σ (.n (s + 81)) = sumE (keccakInstanceWeights (σ (.n s))) := by
  obtain ⟨hall, hr⟩ := rmfePure_kernel ho
  have h : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (rmfePure s) True (fun _ ↦ True) :=
    block_holds hall hσ (fun t ht ↦ hg t (List.mem_filter.mp ht).1) (by rw [hr]; simp) trivial
  have hc := rmfeCheck_true ho
  unfold rmfeCheck at hc
  split at hc
  · rename_i st hst
    rw [← maskRun_loads] at hst
    have hok0 : MaskOk σ (σ (.n s)) [(.n s, 2)] := by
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
theorem rmfe_complete {s : ℕ} (ho : LayS s) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ t ∈ rmfeBlockT s, GoodS rd S w σ t)
    (hmu : ∀ i < 16, LoadHolds rd (σ (.n v% "out")) (6 + i)
      ((keccakInstanceWeights (σ (.n s))).getD i 0))
    (hkap : LoadHolds rd (σ (.n v% "out")) 1 (sumE (keccakInstanceWeights (σ (.n s))))) :
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (rmfeBlockT s) next kret := by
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
  hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + v% "s") (layOff first + v% "prod_s~0")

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
