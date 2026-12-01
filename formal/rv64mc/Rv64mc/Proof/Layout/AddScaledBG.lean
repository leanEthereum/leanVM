/-
  Rv64mc.Proof.Layout.AddScaledBG

  `Form::add_scaled` (163) with no abort and no ghost, for `verify_bus_balance`'s side loop. `AddScaledB.SpecB` is a
  family over the Model values `f`, `os`, `w` and regions, with the budget `asBudget f os` of those values, which a
  caller's run cannot name (`rv_autoT … using` skips a contract with uninstantiated ghosts). Here, as
  `FormAddGB` does for `add`:

  * the precondition is `AddScaledT.PreT`, that some values satisfy `AddScaledF.ExtraF` with every monomial at most
    `D` long (sealed, `Hide`), and `Fits` of `asBS D`: `asB` of `self`'s length word, `other`'s length `a2` and `D`,
    a bound over what a caller carries (lengths and a monomial bound), not over the values;
  * the postcondition is `AddScaledFreshT.PostT` (what the side loop keeps its forms apart by), `NEXT` at most
    `asBS D` higher, and for every values `ExtraF` the result holding `addScaledRust f ⟨os⟩ w` (sealed).

  The values are determined by memory (`FormAddG.selfV_unique`, `othV_unique`, `limbs_inj`), so the postcondition's
  `∀` is the precondition's `∃`. `specBG_of` builds the contract at every lower heap end `e₀.lowerHeap h` from
  `AddScaledB`'s heap use there and `AddScaledFreshT`'s total contract at `e₀` (`HoldsT.of_holds_lower`).
  `length_addScaled` and `mono_addScaled` are the Model facts a caller carries forward: the result has at most
  `f`'s and `os`'s terms, and its monomials are no longer than theirs.

  ## Main definitions

  * `asB`, `asBS`, `Vals`, `PreBG`, `PostBG`, `SpecBG`

  ## Main results

  * `asBudget_le`, `asB_mono`, `length_addScaled`, `mono_addScaled`, `specBG_of`
-/

import Rv64mc.Proof.Layout.AddScaledB
import Rv64mc.Proof.Layout.AddScaledFreshT
import Rv64mc.Proof.Layout.FormAddG
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Proof.Layout.AddScaledBG

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.AddScaledT (PreT OutT)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV selfV_parts)
open Rv64mc.Proof.Layout.AddScaledF (ExtraF PostF Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget monoBound growCharge insCharge)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-! ## The budget over lengths -/

/-- **`add_scaled`'s heap over lengths**: `O` terms of `other` into `F` of `self`, every monomial at most `D` long. -/
def asB (F O D : Nat) : Nat := O * (8 * D + 7 + ((3 * (F + O) + 9) * 40 + 7))

/-- `asB` read at entry: `self`'s length word (`a0`'s `Vec`), `other`'s length (`a2`). -/
def asBS (D : Nat) (regs : Reg → Word) (m : MachineState) : Nat :=
  asB (vecLen m (regs .x10)).toNat (regs .x12).toNat D

theorem asBudget_le {f : Form} {os : List (List Nat × E)} {D : Nat} (hD : monoBound f os ≤ D) :
    asBudget f os ≤ asB f.terms.length os.length D := by
  unfold asBudget insCharge growCharge asB
  exact Nat.mul_le_mul_left _ (by omega)

theorem asB_mono {F O D F' O' D' : Nat} (hF : F ≤ F') (hO : O ≤ O') (hD : D ≤ D') : asB F O D ≤ asB F' O' D' := by
  unfold asB
  exact Nat.mul_le_mul hO (by have := Nat.mul_le_mul_right 40 (show 3 * (F + O) + 9 ≤ 3 * (F' + O') + 9 by omega)
                              omega)

/-! ## The Model facts a caller carries -/

theorem addScaledRust_terms (f : Form) (os : List (List Nat × E)) (w : E) :
    (Model.addScaledRust f ⟨os⟩ w).terms = os.foldl (AddScaledF.step w) f.terms := rfl

/-- **The result's terms** number at most `f`'s and `os`'s. -/
theorem length_addScaled (f : Form) (os : List (List Nat × E)) (w : E) :
    (Model.addScaledRust f ⟨os⟩ w).terms.length ≤ f.terms.length + os.length := by
  rw [addScaledRust_terms]; exact AddScaledBudgetB.length_foldl_step w os f.terms

/-- **The result's monomials** are no longer than `f`'s and `os`'s. -/
theorem mono_addScaled {f : Form} {os : List (List Nat × E)} (w : E) {D : Nat}
    (hf : ∀ x ∈ f.terms, x.1.length ≤ D) (ho : ∀ y ∈ os, y.1.length ≤ D) :
    ∀ x ∈ (Model.addScaledRust f ⟨os⟩ w).terms, x.1.length ≤ D := by
  rw [addScaledRust_terms]; exact AddScaledBudgetB.mono_foldl_step w os f.terms hf ho

/-- `monoBound` below `D` where every monomial of `f` and `os` is. -/
theorem monoBound_le {f : Form} {os : List (List Nat × E)} {D : Nat} (hf : ∀ x ∈ f.terms, x.1.length ≤ D)
    (ho : ∀ y ∈ os, y.1.length ≤ D) : monoBound f os ≤ D := by
  unfold monoBound
  generalize hl : (f.terms ++ os).map (fun x => x.1.length) = l
  have hall : ∀ n ∈ l, n ≤ D := by
    rw [← hl]; intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    rcases List.mem_append.1 hx with h | h
    · exact hf x h
    · exact ho x h
  clear hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.foldr_cons]
    exact Nat.max_le.2 ⟨hall a List.mem_cons_self, ih fun n hn => hall n (List.mem_cons_of_mem _ hn)⟩

/-! ## The contract -/

/-- **The values**: `ExtraF` for some weight and regions of `other`, every monomial at most `D` long. -/
def Vals (env : Env) (lo : Word) (D : Nat) (f : Form) (os : List (List Nat × E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  ∃ w lo2 hi2, ExtraF env f os w lo lo2 hi2 regs m ∧ monoBound f os ≤ D

/-- **The precondition with no abort and no ghost**: `PreT`, some values `Vals` (sealed), and `Fits` of `asBS D`. -/
def PreBG (env : Env) (lo : Word) (D : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Hide (∃ f os, Vals env lo D f os regs m) ∧ Fits env (asBS D) regs m

/-- **The postcondition**: `AddScaledFreshT.PostT`, `NEXT` at most `asBS D` higher, and the result holding
    `addScaledRust f ⟨os⟩ w` for all values `ExtraF` (sealed). -/
def PostBG (env : Env) (lo : Word) (D : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  AddScaledFreshT.PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + asBS D regs m ∧
    Hide (∀ f os w lo2 hi2, ExtraF env f os w lo lo2 hi2 regs m →
      SelfV env lo (regs .x10) m' (Model.addScaledRust f ⟨os⟩ w).terms)

/-- **`Form::add_scaled` with no abort and no ghost**, its heap use over lengths. -/
def SpecBG (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ lo D, HoldsT env p i need (PreBG env lo D) (PostBG env lo D) OutT

/-- `AddScaledT.PreT` at the higher end. -/
theorem preT_raise {e₀ : Env} {h : Word} {regs : Reg → Word} {m : MachineState} (hT : PreT (e₀.lowerHeap h) regs m) :
    PreT e₀ regs m :=
  ⟨AddScaledLowerB.formT_raise hT.1, hT.2.1, hT.2.2.1, fun t ht => AddScaledLowerB.vecT_raise (hT.2.2.2.1 t ht),
    hT.2.2.2.2⟩

/-- The values `ExtraF` are determined by memory. -/
theorem extraF_unique {env : Env} {f f' : Form} {os os' : List (List Nat × E)} {w w' : E}
    {lo lo2 hi2 lo2' hi2' : Word} {regs : Reg → Word} {m : MachineState}
    (hX : ExtraF env f os w lo lo2 hi2 regs m) (hX' : ExtraF env f' os' w' lo lo2' hi2' regs m) :
    f = f' ∧ os = os' ∧ w = w' := by
  obtain ⟨hS, -, hO, hl, h13, h14⟩ := hX
  obtain ⟨hS', -, hO', hl', h13', h14'⟩ := hX'
  refine ⟨?_, FormAddG.othV_unique hO hO' (by omega), FormAddG.limbs_inj (Prod.ext (h13.symm.trans h13')
    (h14.symm.trans h14'))⟩
  cases f; cases f'
  congr 1
  exact FormAddG.selfV_unique hS hS'

/-- **The contract at a lower heap end**, from `add_scaled`'s no-abort contract with its heap use there
    (`AddScaledB.within`) and its total contract tracking `self`'s monomials at the higher end. -/
theorem specBG_of {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hW : ∀ f os w lo lo2 hi2, HoldsT (e₀.lowerHeap h) p i need (AddScaledB.PreB (e₀.lowerHeap h) f os w lo lo2 hi2)
      (fun regs m r' m' => PostF (e₀.lowerHeap h) f os w lo regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + asBudget f os) OutT)
    (hF : AddScaledFreshT.SpecT e₀ p i need) : SpecBG (e₀.lowerHeap h) p i need := by
  intro lo D
  have hg := HoldsT.exists_ghost (env := e₀.lowerHeap h) (p := p) (f := i) (need := need)
    (P := fun (g : Form × List (List Nat × E) × E × Word × Word) =>
      fun regs m => AddScaledB.PreB (e₀.lowerHeap h) g.1 g.2.1 g.2.2.1 lo g.2.2.2.1 g.2.2.2.2 regs m ∧
        monoBound g.1 g.2.1 ≤ D)
    (R := fun g regs m r' m' => PostF (e₀.lowerHeap h) g.1 g.2.1 g.2.2.1 lo regs m r' m' ∧
      ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + asBudget g.1 g.2.1)
    (Out := OutT) (Stop := fun _ _ _ _ => False)
    fun g => Isa.TContract.mono (hW g.1 g.2.1 g.2.2.1 lo g.2.2.2.1 g.2.2.2.2)
      (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, hP.1, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  have hb := HoldsT.of_holds_lower hg hF.holds_abort
    (fun regs m ⟨_, ⟨⟨hT, _⟩, _⟩, _⟩ hw => ⟨preT_raise hT, hw.raise he⟩)
  refine Isa.TContract.mono hb (fun _ _ regs m ⟨⟨he', hs, hst, hn, ⟨hT, hX, hf⟩, hal⟩, hw⟩ => ?_) ?_
    fun _ _ _ _ _ _ _ h => h
  · obtain ⟨f, os, w, lo2, hi2, hE, hD⟩ := hide_iff.1 hX
    have hlen := (selfV_parts hE.1).1
    have hfit : ((e₀.lowerHeap h).next m).toNat + asBudget f os ≤ (e₀.lowerHeap h).heapEnd.toNat := by
      have h1 := asBudget_le hD
      have h2 : asBS D regs m = asB f.terms.length os.length D := by unfold asBS; rw [hlen, hE.2.2.2.1]
      unfold Fits at hf; omega
    exact ⟨⟨he', hs, hst, hn, ⟨(f, os, w, lo2, hi2), ⟨⟨hT, hE⟩, hfit⟩, hD⟩, hal⟩, hw⟩
  · intro _ _ regs m r' m' _ ⟨⟨ha, hf, hs, ⟨g, ⟨⟨⟨_, hE0⟩, _⟩, hD0⟩, ⟨hT', hV⟩, hN⟩, ⟨_, hG⟩⟩, hc⟩
    refine ⟨⟨ha, hf, hs, ⟨hT', hG⟩, ?_, hide_iff.2 fun f os w lo2 hi2 hX => ?_⟩, hc⟩
    · have h1 := asBudget_le hD0
      have h2 : asBS D regs m = asB g.1.terms.length g.2.1.length D := by
        unfold asBS; rw [(selfV_parts hE0.1).1, hE0.2.2.2.1]
      omega
    · obtain ⟨rfl, rfl, rfl⟩ := extraF_unique hX hE0
      exact hV

end Rv64mc.Proof.Layout.AddScaledBG

/-- info: 'Rv64mc.Proof.Layout.AddScaledBG.specBG_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.AddScaledBG.specBG_of
