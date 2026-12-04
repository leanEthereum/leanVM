/-
  Rv64mcFaithful.ProofF.Walk.Budget

  **`walk`'s peak fits `verifyBound`** (`walkP_le`), from one allowance per entry of `walkCosts` (`waves.md`
  section 6) and the lemma that bounds that entry at it. A `BoolVerdict` and `CompleteVerdict` fact only: `WalkC`'s
  stop holds `¬ Room` for `walkP` itself, so the soundness path never reads this module.

  **The allowances.** `walk`'s own buffers `2^19`; `next_scalars(8)`, `next_scalars(2)`, `read_ood` and `powers`
  `2^12` each; `build_layout` its frozen constant `buildLayoutP`; `verify_bus_balance` 14,000,000; the 27 MB that
  section 6 gives `table_sumcheck`, the claims, `verify_keccak` and `ring_switch` together split as `table_sumcheck`
  14,000,000, `verify_keccak` 12,000,000, `ring_switch` `2^20` (the claims are `walk`'s own); `extend_desugared`
  `extendAllow`; `verify_stacked_opening` `2^24`. Their sum fits `verifyBound` (`allow_sum`).

  **The entries' bounds.** Proved here: the four small ones (`collectP`, `readOodP` at `stack_log ≤ 30`, `powersP`
  at the six tables' constraints) and `extend_desugared`'s (`extendP_le`, F3) at the shapes `WalkShapes` gives. The
  rest are owed, each a proposition below, by the track named in its docstring: `VbbPLe` and `TsPLe` (B), `VkPLe`
  (K), `RingPLe` (K and T), `VsoPLe` (W); and `walk`'s own, owed by E: `WalkOwnPLe` and `WalkShapes`. Each owner
  proposition is quantified over the shapes `walk` checks before its call (a layout `build_layout` made, `BuiltFor`;
  the run's stages for `ring_switch`); `stA_built` gives the layout's.

  ## Main definitions

  * `ownAllow`, `smallAllow`, `vbbAllow`, `tsAllow`, `vkAllow`, `ringAllow`, `vsoAllow`
  * `StackFits`
  * `VbbPLe`, `TsPLe`, `VkPLe`, `RingPLe`, `VsoPLe`, `WalkOwnPLe`, `WalkShapes`

  ## Main results

  * `allow_sum`, `stA_built`, `walkCosts_drift`, `walkP_le_sum`
  * `walkP_le`: `walkP ≤ verifyBound` from the owed propositions
-/

import Rv64mcFaithful.ProofF.Walk.Stages
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaimsBudget
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelR
import Rv64mcFaithful.ProofF.Bus.Obligations.Defs
import Rv64mc.Heap.Budget

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff Rv64mc.Heap.Budget LeanVM.Parameters LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (powersP buildLayoutP extendP)
open Rv64mc.ProofF.Bus.VerifyBusBalance (vbbP)
open Rv64mc.ProofF.Bus.TableSumcheck (tableSumcheckP)
open Rv64mc.ProofF.Keccak.VerifyKeccak (vkP)
open Rv64mc.ProofF.Whir.StackedOpening (vsoP)
open Rv64mc.ProofF.Multilinear.ExtendClaimsBudget (extendAllow extendP_le allocP_le)

/-! ## The allowances -/

/-- `walk`'s own buffers. -/
def ownAllow : Nat := 2 ^ 19
/-- Each of `next_scalars(8)`, `next_scalars(2)`, `read_ood` and `powers`. -/
def smallAllow : Nat := 2 ^ 12
/-- `verify_bus_balance`: the GKR's 4 MB, the bytecode's 4 MB, three `add_scaled` loops' 2 MB. -/
def vbbAllow : Nat := 14000000
/-- `table_sumcheck`. -/
def tsAllow : Nat := 14000000
/-- `verify_keccak`. -/
def vkAllow : Nat := 12000000
/-- `ring_switch`. -/
def ringAllow : Nat := 2 ^ 20
/-- `verify_stacked_opening`. -/
def vsoAllow : Nat := 2 ^ 24

/-- **The allowances fit `verifyBound`.** -/
theorem allow_sum :
    ownAllow + 4 * smallAllow + buildLayoutP + vbbAllow + tsAllow + vkAllow + ringAllow + extendAllow + vsoAllow ≤
      verifyBound := by
  decide

/-! ## The shapes `walk` checks -/

/-- **The stack claims' shapes** at `stack_log = n`: every `Eq` weight's point `n` long, no plain ring weight, every
placed ring weight's placement at most `n` variables, its point at most `n` long and at most 64 coefficients. -/
def StackFits (n : Nat) (cs : List (Model.StackWeightRust × E)) : Prop :=
  ∀ c ∈ cs, (∀ pt, c.1 = .eq pt → pt.length = n) ∧ (∀ w, c.1 ≠ .ring w) ∧
    ∀ pl w, c.1 = .placedRing pl w →
      pl.variableCount ≤ n ∧ w.point.length ≤ n ∧ w.coefficients.length ≤ 64

/-- **Step 1 builds the layout and checks `stack_log`.** -/
theorem stA_built {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {a : Announced}
    {t1 : Model.TState} (h : stA bc pi pf = some (a, t1)) :
    BuiltFor bc.len a.1 ∧ 16 ≤ a.1.stackLog ∧ a.1.stackLog ≤ 30 := by
  have hof : ∀ (o : Option Model.LayoutRust) (t : Model.TState) x,
      Model.TM.ofOption o t = some x → o = some x.1 := by
    intro o t x h; cases o <;> simp [Model.TM.ofOption, Model.TM.fail, Pure.pure, StateT.pure] at h; rw [← h]
  simp only [stA, Model.announcedRust, StateT.run, bind, StateT.bind, Option.bind_eq_some_iff,
    Model.TM.require, Option.ite_none_right_eq_some] at h
  obtain ⟨⟨vs, t'⟩, hns, _, -, _, -, ⟨l, t''⟩, hb, _, ⟨hs, -⟩, h⟩ := h
  have hlen := Bus.TableSumcheck.nextScalars_length 8 hns
  have hb' := hof _ _ _ hb
  simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, -⟩, -⟩ := h
  exact ⟨⟨_, _, by simp [hlen], hb'⟩, hs⟩

/-! ## The owed bounds -/

/-- **`verify_bus_balance`'s peak at its allowance** (owed by B): for a bytecode `Bytecode::new` made from fewer than
`2^24` words (so `k ≤ 19`) and a layout `build_layout` made for it. -/
def VbbPLe : Prop :=
  ∀ (words : List (BitVec 64)) (bc : Model.BytecodeRust) (l : Model.LayoutRust),
    words.length < 2 ^ 24 → Model.newRust words = some bc → BuiltFor bc.len l → vbbP l bc ≤ vbbAllow

/-- **`table_sumcheck`'s peak at its allowance** (owed by B): at the forms `verify_bus_balance` returns for a layout
`build_layout` made. -/
def TsPLe : Prop :=
  ∀ (n : Nat) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t t' : Model.TState) (bus : Model.BusResultRust),
    BuiltFor n l → (Model.verifyBusBalanceRust l bc).run t = some (bus, t') →
      tableSumcheckP l.tables l.tableLogHeights bus.forms ≤ tsAllow

/-- **`verify_keccak`'s peak at its allowance** (owed by K: `vkP_le`): at a layout's Keccak shape. -/
def VkPLe : Prop := ∀ (n : Nat) (l : Model.LayoutRust), BuiltFor n l → vkP l.keccak.logSteps ≤ vkAllow

/-- **`ring_switch`'s peak at its allowance** (owed by K, the openings' input length, and T): at the inputs step 6
returns for a layout `build_layout` made. -/
def RingPLe : Prop :=
  ∀ (n : Nat) (l : Model.LayoutRust) (evs : List (List E × List E)) (t t' : Model.TState)
    (ko : Model.KeccakOpenings × Nat × Nat),
    BuiltFor n l → (Model.keccakPhaseRust l evs).run t = some (ko, t') →
      ringSwitchP ko.1.inputs.2.length ≤ ringAllow

/-- **`verify_stacked_opening`'s peak at its allowance** (owed by W): at `16 ≤ stack_log ≤ 30`, a rate from 1 to 4,
at most 163 claims of `StackFits`' shapes. -/
def VsoPLe : Prop :=
  ∀ (logN rate : Nat) (cs : List (Model.StackWeightRust × E)),
    16 ≤ logN → logN ≤ 30 → 1 ≤ rate → rate ≤ 4 →
    cs.length ≤ 163 → StackFits logN cs → vsoP logN rate cs ≤ vsoAllow

/-- **`walk`'s own buffers at their allowance** (owed by E). -/
def WalkOwnPLe : Prop :=
  ∀ (words : List (BitVec 64)) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof),
    words.length < 2 ^ 24 → Model.newRust words = some bc → walkOwnP bc pi pf ≤ ownAllow

/-- **The shapes of `extend_desugared`'s and `verify_stacked_opening`'s arguments** (owed by E): at most 160 column
claims, each on a placement no longer than `stack_log`, `16 ≤ stack_log ≤ 30`, a rate from 1 to 4, at most 163 stack
claims of `StackFits`' shapes. -/
def WalkShapes : Prop :=
  ∀ (words : List (BitVec 64)) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    (l : Model.LayoutRust) (rate : Nat) (claims : List ColumnClaim) (cs : List (Model.StackWeightRust × E)),
    Model.newRust words = some bc → stE bc pi pf = some (l, rate, claims, cs) →
      claims.length ≤ 160 ∧
      (∀ c ∈ claims, ∀ p, l.placements.getD c.column none = some p → c.point.length ≤ l.stackLog) ∧
      16 ≤ l.stackLog ∧ l.stackLog ≤ 30 ∧ 1 ≤ rate ∧ rate ≤ 4 ∧ cs.length ≤ 163 ∧
      StackFits l.stackLog cs

/-! ## The small entries -/

theorem collectP_eight : collectP 8 ≤ smallAllow := by decide

theorem collectP_two : collectP 2 ≤ smallAllow := by decide

theorem readOodP_le {n : Nat} (h : n ≤ 30) : readOodP n ≤ smallAllow := by
  have := allocP_le (GenF.Layouts.E.byteSize * n)
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  unfold readOodP smallAllow
  rw [hE] at this ⊢
  omega

theorem powersP_le {n : Nat} {l : Model.LayoutRust} (h : BuiltFor n l) :
    powersP (nConstraintsOf l + 3) ≤ smallAllow := by
  obtain ⟨_, _, -, hb⟩ := h
  rw [nConstraintsOf, Bus.Obligations.buildLayoutRust_tables hb]
  decide

/-- `ring_switch`'s drift is at most its peak. -/
theorem ringSwitchD_le (n : Nat) : ringSwitchD ≤ ringSwitchP n := by
  unfold ringSwitchD ringSwitchP; omega

/-! ## The stages' links -/

theorem stB_stA {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {x}
    (h : stB bc pi pf = some x) : ∃ t1, stA bc pi pf = some (x.1, t1) := by
  simp only [stB, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, t1⟩, h1, _, -, _, -, _, -, rfl⟩ := h
  exact ⟨t1, h1⟩

theorem stB_vbb {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {x}
    (h : stB bc pi pf = some x) :
    ∃ t3, (Model.verifyBusBalanceRust x.1.1 bc).run t3 = some (x.2.2.2.1, x.2.2.2.2) := by
  simp only [stB, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, ⟨_, t3⟩, -, ⟨bus, t4⟩, h4, rfl⟩ := h
  exact ⟨t3, h4⟩

theorem stC_stB {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {x}
    (h : stC bc pi pf = some x) : ∃ t4, stB bc pi pf = some (x.1, x.2.1, x.2.2.1, x.2.2.2.1, t4) := by
  simp only [stC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, root, ood, bus, t4⟩, h1, _, -, rfl⟩ := h
  exact ⟨t4, h1⟩

theorem stD_stC {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {x}
    (h : stD bc pi pf = some x) : ∃ y t6 k t7, stC bc pi pf = some y ∧ y.1 = x.1 ∧
      (Model.keccakPhaseRust x.1.1 y.2.2.2.2.1).run t6 = some ((x.2.2.2.2.2.2.1, k), t7) := by
  simp only [stD, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨y, h1, ⟨pcs, t6⟩, -, ⟨⟨ko, k⟩, t7⟩, h3, rfl⟩ := h
  exact ⟨y, t6, k, t7, h1, rfl, h3⟩

/-! ## The sum -/

/-- **Every entry's drift is at most its peak.** -/
theorem walkCosts_drift (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    ∀ c ∈ walkCosts bc pi pf, c.2 ≤ c.1 := by
  intro c hc
  simp only [walkCosts, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try exact Nat.le_refl _
  · cases stD bc pi pf <;> simp [ringSwitchD_le]
  · exact Nat.zero_le _

/-- **`walk`'s peak is at most its entries' sum.** -/
theorem walkP_le_sum (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    walkP bc pi pf ≤ ((walkCosts bc pi pf).map (·.1)).sum :=
  seqP_le_sum _ (walkCosts_drift bc pi pf)

/-- **`walk`'s peak fits `verifyBound`**, on a bytecode `Bytecode::new` made from fewer than `2^24` words, from the
owed bounds. -/
theorem walkP_le (hvbb : VbbPLe) (hts : TsPLe) (hvk : VkPLe) (hring : RingPLe) (hvso : VsoPLe) (hown : WalkOwnPLe)
    (hsh : WalkShapes) {words : List (BitVec 64)} {bc : Model.BytecodeRust} (pi : List (BitVec 8)) (pf : Proof)
    (hw : words.length < 2 ^ 24) (hbc : Model.newRust words = some bc) : walkP bc pi pf ≤ verifyBound := by
  have hsum := walkP_le_sum bc pi pf
  have h0 := hown words bc pi pf hw hbc
  have hA : ∀ f : Model.LayoutRust → Nat,
      (∀ l, BuiltFor bc.len l → l.stackLog ≤ 30 → f l ≤ smallAllow) →
      ((stA bc pi pf).map fun x => f x.1.1).getD 0 ≤ smallAllow := by
    intro f hf
    rcases e : stA bc pi pf with _ | ⟨a, t1⟩
    · exact Nat.zero_le _
    · have := stA_built e; exact hf _ this.1 this.2.2
  have h1 : ((stA bc pi pf).map fun _ => collectP 2).getD 0 ≤ smallAllow := hA (fun _ => collectP 2) fun _ _ _ =>
    collectP_two
  have h2 : ((stA bc pi pf).map fun x => readOodP x.1.1.stackLog).getD 0 ≤ smallAllow :=
    hA (fun l => readOodP l.stackLog) fun _ _ hs => readOodP_le hs
  have h3 : ((stA bc pi pf).map fun x => vbbP x.1.1 bc).getD 0 ≤ vbbAllow := by
    rcases e : stA bc pi pf with _ | ⟨a, t1⟩
    · exact Nat.zero_le _
    · exact hvbb words bc a.1 hw hbc (stA_built e).1
  have h4 : ((stB bc pi pf).map fun x => powersP (nConstraintsOf x.1.1 + 3)).getD 0 ≤ smallAllow := by
    rcases e : stB bc pi pf with _ | x
    · exact Nat.zero_le _
    · obtain ⟨t1, e1⟩ := stB_stA e
      exact powersP_le (stA_built e1).1
  have h5 : ((stB bc pi pf).map fun x =>
      tableSumcheckP x.1.1.tables x.1.1.tableLogHeights x.2.2.2.1.forms).getD 0 ≤ tsAllow := by
    rcases e : stB bc pi pf with _ | x
    · exact Nat.zero_le _
    · obtain ⟨t1, e1⟩ := stB_stA e
      obtain ⟨t3, e3⟩ := stB_vbb e
      exact hts _ _ bc _ _ _ (stA_built e1).1 e3
  have h6 : ((stC bc pi pf).map fun x => vkP x.1.1.keccak.logSteps).getD 0 ≤ vkAllow := by
    rcases e : stC bc pi pf with _ | x
    · exact Nat.zero_le _
    · obtain ⟨t4, e4⟩ := stC_stB e
      obtain ⟨t1, e1⟩ := stB_stA e4
      exact hvk _ _ (stA_built e1).1
  have h7 : ((stD bc pi pf).map fun x => ringSwitchP x.2.2.2.2.2.2.1.inputs.2.length).getD 0 ≤ ringAllow := by
    rcases e : stD bc pi pf with _ | x
    · exact Nat.zero_le _
    · obtain ⟨y, t6, k, t7, ey, hy, hk⟩ := stD_stC e
      obtain ⟨t4, e4⟩ := stC_stB ey
      obtain ⟨t1, e1⟩ := stB_stA e4
      rw [hy] at e1
      exact hring _ _ _ _ _ _ (stA_built e1).1 hk
  have h8 : ((stE bc pi pf).map fun x => extendP x.1 x.2.2.1 1 1).getD 0 ≤ extendAllow := by
    rcases e : stE bc pi pf with _ | ⟨l, rate, claims, cs⟩
    · exact Nat.zero_le _
    · obtain ⟨hK, hn, -, hs, -⟩ := hsh words bc pi pf l rate claims cs hbc e
      exact extendP_le hK (Nat.le_refl 1) hs hn
  have h9 : ((stE bc pi pf).map fun x => vsoP x.1.stackLog x.2.1 x.2.2.2).getD 0 ≤ vsoAllow := by
    rcases e : stE bc pi pf with _ | ⟨l, rate, claims, cs⟩
    · exact Nat.zero_le _
    · obtain ⟨-, -, hs0, hs1, hr0, hr1, hc, hf⟩ := hsh words bc pi pf l rate claims cs hbc e
      exact hvso _ _ _ hs0 hs1 hr0 hr1 hc hf
  have hs := allow_sum
  have h8' := collectP_eight
  simp only [walkCosts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
  omega

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.stA_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stA_built

/-- info: 'Rv64mc.ProofF.Walk.walkP_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkP_le

end Rv64mc.ProofF.Walk
