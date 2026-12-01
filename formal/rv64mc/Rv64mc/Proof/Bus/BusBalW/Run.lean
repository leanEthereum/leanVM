/-
  Rv64mc.Proof.Bus.BusBalW.Run

  `Model.verifyBusBalanceRust` as the code runs it, split at the cuts its functional proof's groups share: the
  transcript's part up to the third scalar (`headRust`, its values `V1`), the rest from the bytecode's share
  (`fromShare`, at instruction 266), the pure rest from the framework on (`fromFw`, at instruction 364), the side
  loop from side `k` (`sidesRun` over the three sides' parameters `sidePs`, at instruction 477) and the result
  (`resultOf`). The functional proof carries, at each cut, the whole run as the rest of the run from there.

  ## Main definitions

  * `fwLog`, `V1`, `headRust`, `claimsOf`, `SideP`, `sidePs`, `sidesRun`, `resultOf`, `fromFw`, `fromShare`,
    `SideSel`

  ## Main results

  * `vbb_run`, `ofOption_run`, `sidesRun_nil`, `sidesRun_cons`, `sideRust_sel`, `sideRust_none`, `sidePs_length`
-/

import Rv64mc.Model.Bus

namespace Rv64mc.Proof.Bus.BusBalW

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The framework's log-rows of the push and pull sides: the program counter's, `log_memory`, `log_bytecode`. -/
abbrev fwLog (l : LayoutRust) : List ℕ := [0, l.logMemory, l.logBytecode]

/-- **What the transcript's head fixes**, read by the rest: the tuple weights, `beta`, the GKR's point and tree
    values, `memory`, `memory_final`, `bytecode_final`. -/
structure V1 where
  weights : List E
  beta : E
  point : List E
  treeValues : List E
  memory : List E
  memoryFinal : E
  bytecodeFinal : E

/-- **The transcript's head** of `verify_bus_balance`, up to `bytecode_final`: the depth's check, the grind, the
    weights, `beta`, the GKR, the count root's check, `memory`, `memory_final`, `bytecode_final`. -/
def headRust (l : LayoutRust) : TM V1 := do
  let pushLayout := busLayoutRust (fwLog l) l.push
  TM.require (pushLayout.depth < 64)
  TM.grindCheck (busGrindingBitsRust pushLayout.depth)
  let weights ← TM.samples (1 <<< 4)
  let beta ← TM.sample
  let (countRoot, point, treeValues) ← verifyGkrRust pushLayout.depth
  TM.whenChecked (TM.require (countRoot ≠ 0))
  let memory ← TM.nextScalars 2
  let memoryFinal ← TM.nextScalar
  let bytecodeFinal ← TM.nextScalar
  Pure.pure ⟨weights, beta, point, treeValues, memory, memoryFinal, bytecodeFinal⟩

/-- The four claims. -/
def claimsOf (l : LayoutRust) (v : V1) : List ColumnClaim :=
  ([0, 1].map fun column ↦ (⟨column, v.point.take l.logMemory, v.memory.getD column 0⟩ : ColumnClaim)) ++
    [⟨2, v.point.take l.logMemory, v.memoryFinal⟩, ⟨3, v.point.take l.logBytecode, v.bytecodeFinal⟩]

/-- A side's parameters, as the code's `sides` array holds them: its blocks, its bus layout, its framework
    fingerprints, its weights and its `beta`. -/
structure SideP where
  blocks : List BusBlock
  layout : BusLayoutRust
  fps : List E
  weights : List E
  beta : E

instance : Inhabited SideP := ⟨⟨[], ⟨0, [], []⟩, [], [], 0⟩⟩

/-- The three sides: `push`, `pull` (the fingerprints `pushF`, `pullF`, the tuple weights, `beta`) and `count` (no
    framework, the weights `[1]`, `beta = 0`). -/
def sidePs (l : LayoutRust) (weights : List E) (beta : E) (pushF pullF : List E) : List SideP :=
  [⟨l.push, busLayoutRust (fwLog l) l.push, pushF, weights, beta⟩,
    ⟨l.pull, busLayoutRust (fwLog l) l.pull, pullF, weights, beta⟩,
    ⟨l.count, busLayoutRust [] l.count, [], [1], 0⟩]

/-- **The side loop from side `k`**, the forms and the totals so far: each side's `sideRust`, its total pushed. -/
def sidesRun (tables : List TableRust) (point treeValues : List E) :
    List SideP → ℕ → List (List Form) → List E → Option (List (List Form) × List E)
  | [], _, forms, totals => some (forms, totals)
  | s :: ss, k, forms, totals =>
    (sideRust tables point treeValues forms k s.blocks s.layout s.fps s.weights s.beta).bind
      fun r => sidesRun tables point treeValues ss (k + 1) r.1 (totals ++ [r.2])

/-- The result from the side loop's forms and totals. -/
def resultOf (l : LayoutRust) (v : V1) (bytecodePoint : List E) (r : List (List Form) × List E) : BusResultRust :=
  ⟨claimsOf l v, bytecodePoint, v.point, r.1, r.2⟩

/-- **The pure rest from the framework on** (instruction 364): the two fingerprints, the forms, the sides. -/
def fromFw (l : LayoutRust) (v : V1) (share : E) (bytecodePoint : List E) : Option BusResultRust := do
  let memoryIndex := indexMleRust (v.point.take l.logMemory)
  let bytecodeIndex := indexMleRust (v.point.take l.logBytecode)
  let pushF ← frameworkRust v.weights v.memory memoryIndex bytecodeIndex share (gpowRust 0) 1 1
  let pullF ← frameworkRust v.weights v.memory memoryIndex bytecodeIndex share
    (gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) v.memoryFinal v.bytecodeFinal
  let forms0 := List.replicate l.tables.length (List.replicate 3 ({} : Form))
  let r ← sidesRun l.tables v.point v.treeValues (sidePs l v.weights v.beta pushF pullF) 0 forms0 []
  Pure.pure (resultOf l v bytecodePoint r)

/-- **The rest from the bytecode's share** (instruction 266): the share, its sumcheck, its value, the checked
    bytecode evaluation, then `fromFw`. -/
def fromShare (l : LayoutRust) (bc : BytecodeRust) (v : V1) : TM BusResultRust := do
  let share ← TM.nextScalar
  let (slotPoint, claim) ← TM.sumcheck share 3 (List.replicate 4 none)
  let bytecodeValue ← TM.nextScalar
  let bytecodePoint := v.point.take l.logBytecode ++ slotPoint
  TM.whenChecked (do
    let d ← TM.ofOption (dotRust (eqKernelRust slotPoint) v.weights)
    TM.require (claim = d * bytecodeValue)
    let e ← TM.ofOption (evaluateRust bc bytecodePoint)
    TM.require (e = bytecodeValue))
  TM.ofOption (fromFw l v share bytecodePoint)

theorem ofOption_run {α : Type} (o : Option α) (t : TState) : (TM.ofOption o).run t = o.map (·, t) := by
  cases o <;> rfl

private theorem ofOption_some {α : Type} (a : α) : TM.ofOption (some a) = Pure.pure a := rfl

private theorem ofOption_bind {α β : Type} (o : Option α) (f : α → Option β) :
    TM.ofOption (o.bind f) = TM.ofOption o >>= fun a => TM.ofOption (f a) := by
  cases o <;> rfl

/-- **The whole run** is the head's, then the rest from the share. -/
theorem vbb_run (l : LayoutRust) (bc : BytecodeRust) (t : TState) :
    (verifyBusBalanceRust l bc).run t = ((headRust l).run t).bind fun r => (fromShare l bc r.1).run r.2 := by
  have e : verifyBusBalanceRust l bc = headRust l >>= fromShare l bc := by
    simp only [verifyBusBalanceRust, headRust, fromShare, fromFw, sidePs, sidesRun, resultOf, claimsOf,
      bind_assoc, pure_bind, ofOption_bind, Option.bind_eq_bind, Option.pure_def, ofOption_some, Nat.zero_add,
      List.nil_append, List.cons_append, fwLog]
  rw [e]
  simp only [StateT.run, bind, StateT.bind]

theorem sidesRun_nil (tables : List TableRust) (point treeValues : List E) (k : ℕ) (forms : List (List Form))
    (totals : List E) : sidesRun tables point treeValues [] k forms totals = some (forms, totals) := rfl

theorem sidesRun_cons (tables : List TableRust) (point treeValues : List E) (s : SideP) (ss : List SideP) (k : ℕ)
    (forms : List (List Form)) (totals : List E) :
    sidesRun tables point treeValues (s :: ss) k forms totals =
      (sideRust tables point treeValues forms k s.blocks s.layout s.fps s.weights s.beta).bind
        fun r => sidesRun tables point treeValues ss (k + 1) r.1 (totals ++ [r.2]) := rfl

/-- **Side `s`'s selectors and `known`**, as `sideRust` computes them before its blocks: the framework's and the
    tables' `eq_above`s at the point, the framework's `dot` with the fingerprints plus `beta`. -/
def SideSel (point : List E) (s : SideP) (fwSel tabSel : List E) (known : E) : Prop :=
  s.layout.framework.mapM (·.eqAbove point) = some fwSel ∧ s.layout.tables.mapM (·.eqAbove point) = some tabSel ∧
    dotRust fwSel (s.fps.map (s.beta + ·)) = some known

/-- **A side once its selectors are known**: its blocks' fold, then its total. -/
theorem sideRust_sel {tables : List TableRust} {point treeValues : List E} {forms : List (List Form)} {k : ℕ}
    {s : SideP} {fwSel tabSel : List E} {known : E} (h : SideSel point s fwSel tabSel known) :
    sideRust tables point treeValues forms k s.blocks s.layout s.fps s.weights s.beta =
      let r := (tabSel.zip s.blocks).foldl (sideStepRust tables point k s.weights s.beta) (forms, 0)
      some (r.1, treeValues.getD k 0 + known + ((fwSel ++ tabSel).foldl (· + ·) 0 + 1) + r.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [sideRust, h1, h2, Option.bind_eq_bind, Option.bind_some, h3, Option.pure_def]

/-- **A side's selectors are the mirror's or it fails**: unless `SideSel` holds of some values, `sideRust` is
    `none`. -/
theorem sideRust_none {tables : List TableRust} {point treeValues : List E} {forms : List (List Form)} {k : ℕ}
    {s : SideP} (h : ∀ fwSel tabSel known, ¬ SideSel point s fwSel tabSel known) :
    sideRust tables point treeValues forms k s.blocks s.layout s.fps s.weights s.beta = none := by
  simp only [sideRust]
  cases h1 : s.layout.framework.mapM (·.eqAbove point) with
  | none => rfl
  | some fwSel =>
    cases h2 : s.layout.tables.mapM (·.eqAbove point) with
    | none => rfl
    | some tabSel =>
      cases h3 : dotRust fwSel (s.fps.map (s.beta + ·)) with
      | some known => exact absurd ⟨h1, h2, h3⟩ (h fwSel tabSel known)
      | none => simp only [Option.bind_eq_bind, Option.bind_some, h3, Option.bind_none]

theorem sidePs_length (l : LayoutRust) (weights : List E) (beta : E) (pushF pullF : List E) :
    (sidePs l weights beta pushF pullF).length = 3 := rfl

end Rv64mc.Proof.Bus.BusBalW
