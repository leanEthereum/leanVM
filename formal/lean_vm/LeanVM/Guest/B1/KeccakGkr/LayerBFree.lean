/-
  LeanVM.Guest.B1.KeccakGkr.LayerBFree

  A layer's instance weights, Horner, pack rounds' setup and last record, completely.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.LayerT
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import Mathlib.Tactic.IntervalCases

/-!
# The instance weights, Horner, the pack rounds' setup and the last record, completely

On an evaluated valuation (`Fwd.GoodS`):

* `rmfe_vals`: the values the instance weights' block stores are the weights at `s` and their
  sum (its masks, `maskRun` on the block but its stores); `rmfe_complete`: with those words in
  the next claim's record, the block holds.
* `horner_complete`: the Horner chain holds by its equations.
* `packSetup_free`: with the claim's point pointer, the first round record in memory and the two
  loops' relations, the setup holds.
* `last_free`: with the last record in memory, `lastT` reads its token, cursor and claim.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-! ## The instance weights -/

/-- A load statement. -/
def loadB : Stmt → Bool
  | .atom (.load ..) => true
  | _ => false

/-- The block but its stores. -/
def rmfePure (o : ℕ) : List Stmt := (rmfeBlockT o).filter fun s ↦ !loadB s

/-- The block's masks, checked on its statements but the stores. -/
def rmfeCheckP (o : ℕ) : Bool :=
  match maskRun (.n (o + 416)) [(.n (o + 416), 2)] (rmfePure o) with
  | some st => (List.range 16).all (fun i ↦ st.lookup (.n (o + rmfeStores.getD i 0)) ==
      some (embedLit.getD i 0)) && st.lookup (.n (o + 563)) == some embedXor
  | none => false

theorem rmfeCheckP_true {o : ℕ} (ho : LayOff o) : rmfeCheckP o = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfe_kernel {o : ℕ} (ho : LayOff o) :
    resid (atomsL (rmfePure o)) = [] ∧ resid (atomsL (rmfeBlockT o)) =
      (List.range 16).map (fun i ↦ .load (.n (o + rmfeStores.getD i 0))
        (.n (valf% «keccak_layer» "out")) (6 + i)) ++
        [.load (.n (o + 563)) (.n (valf% «keccak_layer» "out")) 1] := by
  rcases ho with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The values the block stores**: the instance weights at `s`, and their sum. -/
theorem rmfe_vals {o : ℕ} (ho : LayOff o) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ rmfeBlockT o, GoodS rd S w σ s) :
    (∀ i < 16, σ (.n (o + rmfeStores.getD i 0)) =
      (keccakInstanceWeights (σ (.n (o + 416)))).getD i 0) ∧
      σ (.n (o + 563)) = sumE (keccakInstanceWeights (σ (.n (o + 416)))) := by
  have hall : (rmfePure o).all isAtom = true :=
    List.all_eq_true.mpr fun s hs ↦ List.all_eq_true.mp (rmfeBlock_atoms o) s (List.mem_filter.mp hs).1
  have h : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (rmfePure o) True (fun _ ↦ True) :=
    block_holds hall hσ (fun s hs ↦ hg s (List.mem_filter.mp hs).1)
      (by rw [(rmfe_kernel ho).1]; simp) trivial
  have hc := rmfeCheckP_true ho
  unfold rmfeCheckP at hc
  split at hc
  · rename_i st hst
    have hok0 : MaskOk σ (σ (.n (o + 416))) [(.n (o + 416), 2)] := by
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
      ((keccakInstanceWeights (σ (.n (o + 416)))).getD i 0))
    (hkap : LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 1
      (sumE (keccakInstanceWeights (σ (.n (o + 416)))))) :
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (rmfeBlockT o) next kret := by
  obtain ⟨hv, hv563⟩ := rmfe_vals ho hσ hg
  refine block_holds (rmfeBlock_atoms o) hσ hg ?_
  rw [(rmfe_kernel ho).2]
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
    rw [hv563]; exact hkap

/-! ## Horner -/

/-- The Horner section of a specialization. -/
def hornerS (first : ℕ) : List Stmt :=
  hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 416) (layOff first + 564)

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

/-! ## The pack rounds' setup -/

theorem lt_oo {o a b : ℕ} (h : a < b) : o + a < o + b := Nat.add_lt_add_left h o

theorem lt_o {o a b : ℕ} (h : a < b) : a < o + b := Nat.lt_of_lt_of_le h (Nat.le_add_left b o)

theorem goodS_mul_lt {d x y : V} (h : GoodS rd S w σ (.atom (.mul d x y))) (hx : x.idx < d.idx)
    (hy : y.idx < d.idx) : σ d = σ x * σ y := by
  simp only [GoodS, Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

/-- **The pack rounds' setup, completely**: with the claim's point pointer in its record, the
first round record in memory, and the two loops' relations, the setup holds. -/
theorem packSetup_free {o first : ℕ} (ho : LayOff o)
    (hg : ∀ s ∈ packSetupT o first, GoodS rd S w σ s)
    (hS : Atom.load (.n (o + 656)) (.n (valf% «keccak_layer» "claim")) 2 ∉ S) {pp : E}
    (hpp : LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) 2 pp)
    (hrec : RoundRec rd (σ (.n (o + 658))) 0 (σ (.n (o + 418)))
      (σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ 48) (σ (.n (o + 655))))
    (hik : IsInK (1 + σ (.n (valf% «keccak_layer» "step_g"))))
    (hcall : 1 + σ (.n (valf% «keccak_layer» "step_g")) ≠ 0 →
      C (packLoopName first) [1, σ (.n (valf% «keccak_layer» "step_g")), σ (.n (o + 658)), pp,
        σ (.n (o + 657)), σ (.n (valf% «keccak_layer» "tabs"))] [])
    (hik' : IsInK (1 + σ (.n (valf% «keccak_layer» "rem_g"))))
    (hcall' : 1 + σ (.n (valf% «keccak_layer» "rem_g")) ≠ 0 →
      C (remLoopName first) [1, σ (.n (valf% «keccak_layer» "rem_g")),
        σ (.n (o + 658)) * σ (.n (valf% «keccak_layer» "step_g")),
        pp * σ (.n (valf% «keccak_layer» "step_g")) ^ 8, σ (.n (valf% «keccak_layer» "tabs")),
        σ (.n (o + 657)) * σ (.n (valf% «keccak_layer» "step_g")) ^ 8] []) :
    σ (.n (o + 656)) = pp ∧
      σ (.n (o + 664)) = σ (.n (o + 658)) * σ (.n (valf% «keccak_layer» "step_g")) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (packSetupT o first) next kret := by
  have h8 : ∀ x : E, x * x * (x * x) * (x * x * (x * x)) = x ^ 8 := fun x ↦ by ring
  rcases ho with rfl | rfl <;>
  · simp only [packSetupT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hg
    obtain ⟨g656, -, -, -, e659, g660, -, -, e661, e662, e663, -, g664, g665, g666, g667, g668,
      g669, g670, g671, g672, e673, e674, e675, -⟩ := hg
    simp only [GoodS, Good] at e659 e661 e662 e663 e673 e674 e675
    have epp := load_val (w := w) g656 hS hpp
    have e660 := goodS_mul_lt g660 (by decide) (by decide)
    have e664 := goodS_mul_lt g664 (by decide) (by decide)
    have e665 := goodS_mul_lt g665 (by decide) (by decide)
    have e666 := goodS_mul_lt g666 (by decide) (by decide)
    have e667 := goodS_mul_lt g667 (by decide) (by decide)
    have e668 := goodS_mul_lt g668 (by decide) (by decide)
    have e669 := goodS_mul_lt g669 (by decide) (by decide)
    have e670 := goodS_mul_lt g670 (by decide) (by decide)
    have e671 := goodS_mul_lt g671 (by decide) (by decide)
    have e672 := goodS_mul_lt g672 (by decide) (by decide)
    obtain ⟨ltok, lcur, lcl⟩ := hrec
    refine ⟨epp, e664, fun {next kret} hn ↦ ?_⟩
    simp only [packSetupT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
    refine ⟨by rw [epp]; exact hpp, trivial, trivial, ltok, e659, e660, ?_, ?_, e661, e662, e663,
      by rw [e662, e661, word_one]; exact hik, fun hne ↦ ?_, e664, e665, e666, e667, e668, e669,
      e670, e671, e672, e673, e674, e675, by rw [e674, e673, word_one]; exact hik',
      fun hne ↦ ?_, hn⟩
    · rw [e660, e659, gen48]; simpa [krCap] using lcur
    · simpa [krCap] using lcl
    · rw [e663, word_one, epp]
      exact hcall (by rwa [e662, e661, word_one] at hne)
    · rw [e675, word_one, e664, e668, e667, e666, e665, e672, e671, e670, e669, h8, epp]
      exact hcall' (by rwa [e674, e673, word_one] at hne)

/-! ## The last record -/

theorem last_kernel {o : ℕ} (ho : LayOff o) :
    (lastT o).all isAtom = true ∧
      resid (atomsL (lastT o)) =
        (List.range 3).map (fun j ↦ .load (.n (o + 677 + j)) (.n (o + 676)) (11 * j)) := by
  rcases ho with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The last record, completely**: with the record `rounds·step_g·rem_g` in memory, its
token, cursor and claim are read, and `lastT` holds. -/
theorem last_free {o : ℕ} (ho : LayOff o) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ lastT o, GoodS rd S w σ s)
    (hS : ∀ d off, Atom.load d (.n (o + 676)) off ∉ S) {tL curL vL : E}
    (hrec : RoundRec rd (σ (.n (o + 664)) * σ (.n (valf% «keccak_layer» "rem_g"))) 0 tL curL vL) :
    σ (.n (o + 676)) = σ (.n (o + 664)) * σ (.n (valf% «keccak_layer» "rem_g")) ∧
      σ (.n (o + 677)) = tL ∧ σ (.n (o + 678)) = curL ∧ σ (.n (o + 679)) = vL ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ (lastT o) next kret := by
  have gl : ∀ j < 3, Good rd S w σ (.load (.n (o + 677 + j)) (.n (o + 676)) (11 * j)) :=
    fun j hj ↦ hg (.atom (.load _ _ _)) (by
      unfold lastT
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
  obtain ⟨hall, hr⟩ := last_kernel ho
  obtain ⟨l0, l1, l2⟩ := hrec
  rcases ho with rfl | rfl <;>
  · have g676 := goodS_mul_lt (hg _ (by
      unfold lastT; exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
      (by decide) (by decide)
    rw [← g676] at l0 l1 l2
    simp only [krCap] at l1 l2
    refine ⟨g676, load_val (gl 0 (by decide)) (hS _ _) l0, load_val (gl 1 (by decide)) (hS _ _) l1,
      load_val (gl 2 (by decide)) (hS _ _) l2, fun {next kret} hn ↦ ?_⟩
    refine block_holds hall hσ hg ?_ hn
    rw [hr]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hj' := List.mem_range.mp hj
    interval_cases j
    · exact Or.inr (side_load (hS _ _) l0)
    · exact Or.inr (side_load (hS _ _) l1)
    · exact Or.inr (side_load (hS _ _) l2)

end
end LeanVM.Guest.B1.VerifySub
