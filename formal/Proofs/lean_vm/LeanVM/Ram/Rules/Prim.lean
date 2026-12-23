module

import LeanVM.Ram.Rules.Kit
public import LeanVM.Ram.Code.Basic
public import LeanVM.Ram.Runs
import LeanVM.Ram.Repr
import Mathlib.Order.Basic
import Mathlib.Tactic.Set
import Mathlib.Data.Nat.Basic

/-!
# A primitive's code at an additive price

`RunsS.prim`: a primitive's arguments' code, its operands fetched (`fetchAll_spec`), then its own
code (`BodyRuns`): the arguments' price, `2A` per operand, the body's. The body runs below
`heapCap - 1` (`Ram/Rules/Kit.lean`), whose addresses have at most `A` limbs, and writes nothing
above it, so the dictionary stays (`DictOK.frame`). A body ends with a put (`BodyRuns.put`,
`BodyRuns.regs`) or an allocation at the heap pointer (`BodyRuns.alloc`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

/-- The end of a primitive's own code, from `s` to `s'` at `pcEnd`, the frozen cells from `D` to
`D'`: at most `c` spent (`run`); the invariants below `Hmax`, `D` kept; new frozen cells only in
the destination and from the heap pointer on (`new`); `v` in the destination (`holds`); the frame
pointer kept; the heap grown by at most `g`; nothing above `Hmax` written (`high`). -/
structure BodyEnd (Q : Program) (L : Layout) (Hmax : ℕ) (D : ℕ → Prop) (s : State) (dest : Dest)
    (v : MachineValue) (g c pcEnd : ℕ) (s' : State) (D' : ℕ → Prop) : Prop where
  run : StepsWithin Q s s' c
  pc : s'.pc = pcEnd
  inv : Inv L D' s' Hmax
  ext : Extends D D' s.m s'.m
  new : ∀ x, D' x → ¬ D x → (∃ off, dest = .slot off ∧ x = s.m rFP + off) ∨ s.m rHP ≤ x
  holds : DestHolds L D' s'.m (s.m rFP) dest v
  fp : s'.m rFP = s.m rFP
  hp_le : s.m rHP ≤ s'.m rHP
  hp_grow : s'.m rHP ≤ s.m rHP + g
  high : ∀ x, Hmax < x → s'.m x = s.m x

/-- A primitive's own code runs from `s` (`BodyEnd`). -/
def BodyRuns (Q : Program) (L : Layout) (Hmax : ℕ) (D : ℕ → Prop) (s : State) (dest : Dest)
    (v : MachineValue) (g c pcEnd : ℕ) : Prop :=
  ∃ s' D', BodyEnd Q L Hmax D s dest v g c pcEnd s' D'

section Body

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

theorem BodyPre.regEnd_le (pre : BodyPre L Hmax a D s dest) : regEnd ≤ Hmax :=
  pre.regHeap.trans (pre.heap_le.trans pre.hp_le)

/-- The value in register `R` put into the destination: the run so far (to `s₁`, new frozen
cells only from the heap pointer on) completed. -/
theorem BodyRuns.put {D₁ : ℕ → Prop} {s₁ : State} {R g c pcEnd : ℕ} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hR : R ≠ rT)
    (hsteps : Steps Q s s₁) (hin : s₁.input = s.input) (hout : s₁.output = s.output)
    (hc : CodeAt Q s₁.pc (putI L dest R)) (hend : s₁.pc + 2 = pcEnd) (h₁ : Inv L D₁ s₁ Hmax)
    (hext : Extends D D₁ s.m s₁.m) (hnew : ∀ x, D₁ x → ¬ D x → s.m rHP ≤ x)
    (hfp : s₁.m rFP = s.m rFP) (hhp : s.m rHP ≤ s₁.m rHP) (hhp' : s₁.m rHP ≤ s.m rHP + g)
    (hhi : ∀ x, Hmax < x → s₁.m x = s.m x) (hv : ValRep L D₁ s₁.m (s₁.m R) v)
    (hcost : s₁.cost + 2 * a ≤ s.cost + c) :
    BodyRuns Q L Hmax D s dest v g c pcEnd := by
  have ha1 := pre.one_le_a
  have hrH := pre.regEnd_le
  cases dest with
  | res =>
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := putI_res_spec hc rfl hR
    have hfp₂ : s₂.m rFP = s₁.m rFP := by rw [hm₂]; rfl
    have hhp₂ : s₂.m rHP = s₁.m rHP := by rw [hm₂]; rfl
    have he : Extends D₁ D₁ s₁.m s₂.m := by
      rw [hm₂]
      exact (Extends.update_reg (by native_decide) h₁.noReg).trans
        (Extends.update_reg (by native_decide) h₁.noReg)
    refine ⟨s₂, D₁, ⟨hsteps.trans h₂.steps, by have := h₂.cost_le; omega,
      h₂.input_eq.trans hin, h₂.output_eq.trans hout⟩, by omega, ?_, hext.trans he,
      fun x hx hx' ↦ .inr (hnew x hx hx'), ?_, by rw [hfp₂, hfp], by omega, by omega,
      fun x hx ↦ ?_⟩
    · exact (h₁.update_reg (s' := { s₁ with m := Function.update s₁.m rT rRes }) rfl
        (by native_decide) (by native_decide)).update_reg hm₂ (by native_decide) (by native_decide)
    · show ValRep L D₁ s₂.m (s₂.m rRes) v
      have : s₂.m rRes = s₁.m R := by rw [hm₂, Function.update_self]
      rw [this]; exact hv.mono he
    · rw [hm₂, Function.update_of_ne (by reg_omega), Function.update_of_ne (by reg_omega)]
      exact hhi x hx
  | slot off =>
    obtain ⟨hreg, hlt, -, hpool⟩ := pre.dest off rfl
    have hH := pre.hp_le
    have hfree := dest_free_of pre hnew
    have hpool₁ : s₁.m (L.poolBase + off) = off := by
      rw [(hext _ (pre.inv.static.1 off hpool).1).2]; exact pre.pool_cell hpool
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := putI_slot_spec (a := a) hc rfl hR hpool₁
      (limbs_le_of pre.ha (by rw [hfp]; have := h₁.hp.2; omega))
    rw [hfp] at hm₂
    set x := s.m rFP + off with hx
    have hT : rT ≠ x := by unfold rT; unfold regEnd at hreg; omega
    have hfp₂ : s₂.m rFP = s₁.m rFP := by
      rw [hm₂, Function.update_of_ne (by unfold rFP; unfold regEnd at hreg; omega),
        Function.update_of_ne (by native_decide)]
    have hhp₂ : s₂.m rHP = s₁.m rHP := by
      rw [hm₂, Function.update_of_ne (by unfold rHP; unfold regEnd at hreg; omega),
        Function.update_of_ne (by native_decide)]
    have he : Extends D₁ (fun y ↦ D₁ y ∨ y = x) s₁.m s₂.m := by
      rw [hm₂]
      exact (Extends.update_reg (by native_decide) h₁.noReg).trans (Extends.update_fresh hfree)
    have hinv₁ : Inv L D₁ { s₁ with m := Function.update s₁.m rT x } Hmax :=
      h₁.update_reg rfl (by native_decide) (by native_decide)
    refine ⟨s₂, fun y ↦ D₁ y ∨ y = x, ⟨hsteps.trans h₂.steps, by have := h₂.cost_le; omega,
      h₂.input_eq.trans hin, h₂.output_eq.trans hout⟩, by omega, ?_, hext.trans he,
      fun y hy hy' ↦ ?_, ?_, by rw [hfp₂, hfp], by omega, by omega, fun y hy ↦ ?_⟩
    · refine hinv₁.write_freeze hm₂ hreg ?_ ?_
      · exact hfree
      · show Function.update s₁.m rT x rHP > x
        rw [Function.update_of_ne (by native_decide)]; omega
    · rcases hy with hy | rfl
      · exact .inr (hnew y hy hy')
      · exact .inl ⟨off, rfl, rfl⟩
    · refine ⟨.inr rfl, ?_⟩
      have : s₂.m x = s₁.m R := by rw [hm₂, Function.update_self]
      rw [this]; exact hv.mono he
    · rw [hm₂, Function.update_of_ne (by omega), Function.update_of_ne (by reg_omega)]
      exact hhi y hy

/-- A run writing only scratch registers, its value in register `R`, then the put. -/
theorem BodyRuns.regs {c q R : ℕ} {v : MachineValue} (pre : BodyPre L Hmax a D s dest)
    (hR : R ≠ rT)
    (hrun : RunsTo Q s c fun s₁ ↦ s₁.pc = q ∧ (∀ x, x < rT ∨ regEnd ≤ x → s₁.m x = s.m x) ∧
      ValRep L D s.m (s₁.m R) v)
    (hc : CodeAt Q q (putI L dest R)) :
    BodyRuns Q L Hmax D s dest v 0 (c + 2 * a) (q + 2) := by
  obtain ⟨s₁, hst, hin, hout, hc₁, hpc, hm, hv⟩ := hrun
  have hrH := pre.regEnd_le
  have he : Extends D D s.m s₁.m := .of_eq fun x hx ↦ hm x (.inr (pre.inv.noReg x hx))
  have hinv : Inv L D s₁ Hmax := pre.inv.of_kept fun x hx ↦ hm x (by
    rcases hx with h | h | h | h
    · exact .inl (by rw [h]; native_decide)
    · exact .inl (by rw [h]; native_decide)
    · exact .inl (by rw [h]; native_decide)
    · exact .inr (pre.inv.noReg x h))
  have hfp : s₁.m rFP = s.m rFP := hm _ (.inl (by native_decide))
  have hhp : s₁.m rHP = s.m rHP := hm _ (.inl (by native_decide))
  exact BodyRuns.put pre hR hst hin hout (hpc ▸ hc) (by omega) hinv he
    (fun x hx hx' ↦ absurd hx hx') hfp hhp.ge (by omega) (fun x hx ↦ hm x (.inr (by omega)))
    (hv.mono he) (by omega)

/-- A run allocating a record of `n` cells at the heap pointer (frozen with the value's
representation, `X` past it), then the put of the pointer and the heap pointer moved to `X`. -/
theorem BodyRuns.alloc {c q n X : ℕ} {v : MachineValue} (pre : BodyPre L Hmax a D s dest)
    (hX : rT < X) (hX' : X < regEnd) (hroom : s.m rHP + n ≤ Hmax)
    (hrun : RunsTo Q s c fun s₁ ↦ s₁.pc = q ∧
      (∀ x, x < rT ∨ regEnd ≤ x → x < s.m rHP ∨ s.m rHP + n ≤ x → s₁.m x = s.m x) ∧
      s₁.m X = s.m rHP + n ∧
      ValRep L (fun x ↦ D x ∨ (s.m rHP ≤ x ∧ x < s.m rHP + n)) s₁.m (s.m rHP) v)
    (hc : CodeAt Q q (putI L dest rHP ++ [.op .add rHP X rZero])) :
    BodyRuns Q L Hmax D s dest v n (c + 3 * a) (q + 3) := by
  obtain ⟨s₁, hst, hin, hout, hc₁, hpc, hm, hXv, hv⟩ := hrun
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have hD : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  have hm₁ : ∀ x, x < rT ∨ (regEnd ≤ x ∧ x < s.m rHP) → s₁.m x = s.m x := fun x hx ↦ by
    rcases hx with hx | hx
    · exact hm x (.inl hx) (.inl (by unfold rT at hx; unfold regEnd at hrh; omega))
    · exact hm x (.inr hx.1) (.inl hx.2)
  have hhp₁ : s₁.m rHP = s.m rHP := hm₁ _ (.inl (by native_decide))
  have hfp₁ : s₁.m rFP = s.m rFP := hm₁ _ (.inl (by native_decide))
  have hz₁ : s₁.m rZero = 0 := (hm₁ _ (.inl (by native_decide))).trans pre.inv.zero
  have hpoolc : ∀ off, dest = .slot off → s₁.m (L.poolBase + off) = off := fun off h ↦ by
    have hpool := (pre.dest off h).2.2.2
    rw [hm₁ _ (.inr (hD _ (pre.inv.static.1 off hpool).1))]
    exact pre.pool_cell hpool
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := put_bump_spec (Q := Q) (s₁ := s₁) pre (hpc ▸ hc) hX hX' hz₁ hfp₁
    hpoolc (by rw [hXv]; exact limbs_le_of pre.ha (by omega))
  set h₀ := s.m rHP with hh₀
  set W := destCell (s.m rFP) dest with hWdef
  have hWp : (dest = .res ∧ W = rRes) ∨
      (∃ off, dest = .slot off ∧ W = s.m rFP + off ∧ regEnd ≤ W ∧ W < h₀ ∧ ¬ D W) := by
    cases dest with
    | res => exact .inl ⟨rfl, rfl⟩
    | slot off =>
      obtain ⟨h₁, h₂, h₃, -⟩ := pre.dest off rfl
      exact .inr ⟨off, rfl, rfl, h₁, h₂, h₃⟩
  have hWr : W ≠ rT ∧ W ≠ rHP ∧ W ≠ rZero ∧ W ≠ rOne ∧ W ≠ rFP := by
    rcases hWp with ⟨-, h⟩ | ⟨-, -, -, h, -⟩
    · rw [h]; native_decide
    · simp only [rT, rHP, rZero, rOne, rFP, regEnd] at *; omega
  have hread : ∀ x, x ≠ rT → x ≠ W → x ≠ rHP → s₃.m x = s₁.m x := fun x h₁ h₂ h₃ ↦ by
    rw [hm₃, Function.update_of_ne h₃, Function.update_of_ne h₂, Function.update_of_ne h₁]
  have hrW : s₃.m W = h₀ := by
    rw [hm₃, Function.update_of_ne hWr.2.1, Function.update_self, hhp₁]
  have hrH : s₃.m rHP = h₀ + n := by rw [hm₃, Function.update_self, hXv]
  have hDW : ∀ x, D x → x ≠ W := fun x hx e ↦ by
    subst e
    rcases hWp with ⟨-, h⟩ | ⟨-, -, -, -, -, h⟩
    · have := (hD _ hx).1; rw [h] at this; exact absurd this (by native_decide)
    · exact h hx
  have hregs : ∀ x, regEnd ≤ x → x ≠ rT ∧ x ≠ rHP := fun x hx ↦ by
    simp only [rT, rHP, regEnd] at *; omega
  have hkeep : ∀ x, D x → s₃.m x = s.m x := fun x hx ↦ by
    rw [hread x (hregs x (hD x hx).1).1 (hDW x hx) (hregs x (hD x hx).1).2]
    exact hm₁ x (.inr (hD x hx))
  let D' : ℕ → Prop := fun x ↦ (D x ∨ (h₀ ≤ x ∧ x < h₀ + n)) ∨ (∃ off, dest = .slot off ∧ x = W)
  have hinv₀ : Inv L D s₃ Hmax := pre.inv.congr
    (fun x hx ↦ by
      rcases hx with rfl | rfl | hx
      · rw [hread _ (by native_decide) (Ne.symm hWr.2.2.1) (by native_decide)]
        exact hm₁ _ (.inl (by native_decide))
      · rw [hread _ (by native_decide) (Ne.symm hWr.2.2.2.1) (by native_decide)]
        exact hm₁ _ (.inl (by native_decide))
      · exact hkeep x hx)
    (by rw [hrH]; omega) (by rw [hrH]; omega)
  have hinv : Inv L D' s₃ Hmax := hinv₀.extend (fun x hx ↦ .inl (.inl hx)) fun x hx ↦ by
    rcases hx with (hx | hx) | ⟨off, rfl, rfl⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by rw [hrH]; omega⟩
    · rcases hWp with ⟨h, -⟩ | ⟨off', h, -, h₁, h₂, -⟩
      · cases h
      · exact .inr ⟨h₁, by rw [hrH]; omega⟩
  have hWlt : ∀ x, h₀ ≤ x → W ≠ x := fun x hx ↦ by
    rcases hWp with ⟨-, h⟩ | ⟨-, -, -, -, h, -⟩
    · rw [h]; simp only [rRes, regEnd] at *; omega
    · omega
  have he₁ : Extends (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + n)) D' s₁.m s₃.m := fun x hx ↦ by
    refine ⟨.inl hx, ?_⟩
    rcases hx with hx | hx
    · exact hread x (hregs x (hD x hx).1).1 (hDW x hx) (hregs x (hD x hx).1).2
    · exact hread x (hregs x (by omega)).1 (hWlt x hx.1).symm (hregs x (by omega)).2
  have hv' : ValRep L D' s₃.m h₀ v := hv.mono he₁
  refine ⟨s₃, D', ⟨hst.trans h₃.steps, by have := h₃.cost_le; omega, h₃.input_eq.trans hin,
    h₃.output_eq.trans hout⟩, by rw [hpc₃, hpc], hinv, fun x hx ↦ ⟨.inl (.inl hx), hkeep x hx⟩,
    fun x hx hx' ↦ ?_, ?_, ?_, by rw [hrH]; omega, hrH.le, fun x hx ↦ ?_⟩
  · rcases hx with (hx | hx) | ⟨off, h, rfl⟩
    · exact absurd hx hx'
    · exact .inr hx.1
    · exact .inl ⟨off, h, by rw [hWdef, h]; rfl⟩
  · rcases hWp with ⟨h, hW⟩ | ⟨off, h, hW, -⟩
    · subst h
      show ValRep L D' s₃.m (s₃.m rRes) v
      rw [← hW, hrW]; exact hv'
    · subst h
      refine ⟨.inr ⟨off, rfl, hW.symm⟩, ?_⟩
      rw [← hW, hrW]; exact hv'
  · rw [hread _ (by native_decide) (Ne.symm hWr.2.2.2.2) (by native_decide)]
    exact hfp₁
  · have hrH' := pre.regEnd_le
    rw [hread x (hregs x (by omega)).1 (hWlt x (by omega)).symm (hregs x (by omega)).2]
    exact hm x (.inr (by omega)) (.inr (by omega))

end Body

/-- **A primitive**: its arguments' code, its operands fetched, its own code (`hbody`, growing
the heap by at most `g`, at most `q` spent), at the arguments' price plus `p`. -/
theorem RunsS.prim {P : MachineProgram} {env : List MachineValue} {d d' : Dict}
    {o : PrimitiveOperation} {ts : List Term} {vs : List MachineValue} {v : MachineValue}
    {c g q p : ℕ} (hl : RunsListS P env d ts vs d' c)
    (hbody : RamSupported P = true → ∀ ⦃D : ℕ → Prop⦄ ⦃s : State⦄ ⦃dest : Dest⦄,
      BodyPre (layoutOf P) (heapCap - 1) A D s dest →
      CodeAt (compile P) s.pc (primBodyI (layoutOf P) o s.pc dest) →
      ArgsIn (layoutOf P) D s.m vs → s.m rHP + g ≤ heapCap - 1 →
      BodyRuns (compile P) (layoutOf P) (heapCap - 1) D s dest v g q (s.pc + primBodyLen o))
    (hp : 2 * A * vs.length + q ≤ p) (hg : g < p) :
    RunsS P env d (.primitive o ts) v d' (c + p) := by
  intro hP hin
  refine ⟨fun h ↦ absurd h (by simp [isLeaf]), fun _ ↦ ?_⟩
  intro ops next pc dest s D f fp
  dsimp only
  intro hc hpc hfs hinv hfr henv hops hdest hd hroom
  obtain ⟨hcA, hcP⟩ := codeAt_primitive hc
  have hin' : ∀ t ∈ ts, InProgram P t := fun t ht ↦ hin.of_child (by simpa [Term.children] using ht)
  have hWc : ((layoutOf P).maxFrame + 2) * (c + p) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) * p := Nat.mul_add _ _ _
  obtain ⟨sA, DA, hA, pcA, frA, ftA, envA, lenA, slotsA⟩ :=
    hl hP hin' hcA hpc hfs hinv hfr henv hops hd (by omega)
  have hWp : p ≤ ((layoutOf P).maxFrame + 2) * p := Nat.le_mul_of_pos_left p (by omega)
  set ra := compileArgs (layoutOf P) ops next pc ts with hra
  have hfs' : ra.2.2 ≤ (layoutOf P).frameSize f := hfs
  have hnext : next ≤ ra.2.2 := by rw [hra, compileArgs_snd]; omega
  have hfsm : (layoutOf P).frameSize f ≤ (layoutOf P).maxFrame := frameSize_le_maxFrame f
  have hpool : (layoutOf P).maxFrame + 3 ≤ (layoutOf P).poolSize := by
    show (layoutOf P).maxFrame + 3 ≤ (layoutOf P).poolSize
    rw [layoutOf_poolSize]; omega
  have hmf : 3 ≤ (layoutOf P).maxFrame := by
    show 3 ≤ (layoutOf P).maxFrame
    have := one_le_argCap (P := P); rw [layoutOf_maxFrame]; omega
  have hrh : regEnd ≤ (layoutOf P).heapBase := regEnd_le_heapBase
  have hfpA : sA.m rFP = fp := frA.fpReg
  have hfpH : (layoutOf P).heapBase ≤ fp ∧ fp + (layoutOf P).frameSize f ≤ sA.m rHP := frA.inHeap
  have hgrowA := hA.hp_grow
  have invA' : Inv (layoutOf P) DA sA (heapCap - 1) := hA.inv.below (by omega)
  obtain ⟨hcF, hcB⟩ := codeAt_primI hcP
  obtain ⟨sF, stF, pcF, keepF, argsF, costF, inF, outF⟩ := fetchAll_spec (s := sA)
    (by rw [pcA]; exact hcF) invA' hfpA (by omega) envA lenA
    (fun off h ↦ by have := slotsA off h; omega) limbs_heapTop
  have hpcF : sF.pc = pc + ra.1.length + (fetchAllI (layoutOf P) ra.2.1).length := by rw [pcF, pcA]
  rw [← hpcF] at hcB
  have hfpF : sF.m rFP = fp := (keepF _ (.inl (by native_decide))).trans hfpA
  have hhpF : sF.m rHP = sA.m rHP := keepF _ (.inl (by native_decide))
  have hfr0 := hfr.inHeap
  have pre : BodyPre (layoutOf P) (heapCap - 1) A DA sF dest :=
    { inv := invA'.of_regs keepF
      ha := limbs_heapTop
      pool := by omega
      tags := two_le_tagCount
      tagEnd := by
        show (layoutOf P).tagBase + (layoutOf P).tagCount ≤ (layoutOf P).heapBase
        rw [layoutOf_heapBase, layoutOf_jtBase]; omega
      regHeap := hrh
      dest := fun off h ↦ by
        subst h
        obtain ⟨hoff, hD⟩ := hdest
        rw [hfpF, hhpF]
        refine ⟨by omega, by omega, fun hx ↦ ?_, by omega⟩
        rcases ftA _ hx hD with h' | ⟨_, h', _⟩ | h'
        · omega
        · cases h'
        · omega }
  obtain ⟨s', D', hB⟩ := hbody hP pre hcB argsF (by rw [hhpF]; omega)
  have hgrowB := hB.hp_grow
  have hleB := hB.hp_le
  have hextF : Extends DA DA sA.m sF.m :=
    extends_of_regs hA.inv.noReg fun x hx ↦ keepF x (.inr hx)
  have hown : RunPost P sA s' DA D' d' p :=
    ⟨(StepsWithin.mk stF costF inF outF |>.trans hB.run).mono hp, hB.inv.cap,
      hextF.trans hB.ext, by rw [← hhpF]; exact hB.hp_le, by omega,
      hA.dict.frame fun x hx ↦
        (hB.high x hx).trans (keepF x (.inr (by have := regEnd_lt_heapCap; omega)))⟩
  refine ⟨s', D', hA.trans hown, ?_, ?_, ?_, ?_⟩
  · rw [hB.pc, hpcF]
    simp only [compileTerm, List.length_append, primI, primBodyI_length, ← hra]
    omega
  · refine (frA.congr (by rw [hB.fp, hfpF, hfpA]) (by omega)).extend fun x hx ↦ ?_
    by_cases hxA : DA x
    · exact .inl hxA
    · rcases hB.new x hx hxA with ⟨off, rfl, rfl⟩ | h'
      · obtain ⟨hoff, -⟩ := hdest
        exact .inr (.inl (by rw [hfpF]; omega))
      · exact .inr (.inr (by omega))
  · intro x hx hxD
    by_cases hxA : DA x
    · rcases ftA x hxA hxD with h' | ⟨_, h', _⟩ | h'
      · exact .inl h'
      · cases h'
      · exact .inr (.inr h')
    · rcases hB.new x hx hxA with ⟨off, rfl, rfl⟩ | h'
      · exact .inr (.inl ⟨off, rfl, by rw [hfpF]⟩)
      · exact .inr (.inr (by have := hA.hp_le; omega))
  · rw [← hfpF]; exact hB.holds

end

end LeanVM.Ram
