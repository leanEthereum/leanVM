/-
  Rv64mc.TacticH.SymTH

  **The executor over `HoldsTH`.** `rv_symT` (`Tactic/SymT.lean`) is generic in the contract, but its side-goal closer
  knows today's `Env.Frame`, `Env.Static` and `Windows` by name, and its `omega` reads only the context's facts that
  share a word with the goal: `WindowsH`'s and `EnvH`'s facts are about `env.alloc.heap`, `env.alloc.bottom`, … (no
  word), so they never reach it. This module adds, without changing the executor (which every proof imports):

  * **`arithH`**: `omega` over the context as `rv_symT` runs it (`arithProve`), with the environment's facts put into
    the goal itself (`¬ F ∨ G`): every `WindowsH`'s `WinFacts` (the windows, the stack limit, the allocator's static
    and its fields' offsets, the heap, the static data), every `env.alloc = AllocEnv.image`'s `ImgFacts` and every
    `Offs` of the context;
  * **walkers that do not unfold**: `env.Static X` through the stores of `X` down to a hypothesis
    (`EnvH.static_setMem`, `static_setByte`, …), `FrameW W m X` through the stores and the callees' frames of the
    context (`FrameW.setMem`, `FrameW.trans`), `WindowsH env t M` from the entry's (`WindowsH.after` with the code
    map `codeWalk` finds, `WindowsH.callee` with the stack top by `arithH`), `noCodeAt M x n` from a `WindowsH`
    (`WindowsH.noCodeAt_of_code`); each matches the memory syntactically, never by `isDefEq` on a store chain (the
    pilot's `rv_staticH`'s `assumption` and `rv_windowsH`'s `simp [*]` timed out there);
  * `HoldsTH.pre`, `HoldsTH.post`, `HoldsH.pre`, `HoldsH.post` unfolded and split, each conjunct closed as above.

  **Tactics.** `rv_symTH hp …` and `rv_autoTH hp …` (`rv_symT`'s and `rv_autoT`'s arguments) run the executor, then
  these closers on every side goal it left (not on the continuations). `rv_closeTH` runs them, then `rv_closeT`'s
  closer, on every goal. `rv_staticTH`, `rv_frameTH`, `rv_windowsTH` run one walker on the main goal, leaving each
  store's apartness or write-set membership, and each callee's write-set inclusion, that they cannot close.

  ## Main definitions

  * `WinFacts`, `ImgFacts`

  ## Main results

  * `WindowsH.winFacts`, `imgFacts`, `WindowsH.noCodeAt_of_code`
  * `EnvH.static_setByte`, `static_setHalfword`, `static_setWord32`, `FrameW.setHalfword`, `FrameW.setWord32`
  * the tactics `rv_symTH`, `rv_autoTH`, `rv_closeTH`, `rv_staticTH`, `rv_frameTH`, `rv_windowsTH`
-/

import Rv64mc.Tactic.SymT
import Rv64mc.CoreH.Contract
import Rv64mc.CoreH.Tactic

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap

/-! ## The facts -/

/-- **What the windows and the environment say of numbers**, as `omega` reads them. -/
def WinFacts (env : EnvH) (top : Word) : Prop :=
  0xa0000000 ≤ env.stackLimit.toNat ∧ env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat ∧
    0xa0000000 ≤ env.alloc.heap ∧ env.alloc.heap % 8 = 0 ∧ 0x10000000 ≤ env.alloc.bottom ∧
    env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
    env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
    env.staticHi.toNat ≤ env.stackLimit.toNat ∧
    (env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap) ∧
    env.alloc.firstSizeOff + 8 ≤ env.alloc.statSize ∧ env.alloc.firstNextOff + 8 ≤ env.alloc.statSize ∧
    env.alloc.bottomOff + 8 ≤ env.alloc.statSize ∧ env.alloc.topOff + 8 ≤ env.alloc.statSize ∧
    env.alloc.pendingOff + 8 ≤ env.alloc.statSize ∧ env.alloc.usedOff + 8 ≤ env.alloc.statSize

theorem WindowsH.winFacts {env : EnvH} {top : Word} {m : MachineState} (h : WindowsH env top m) :
    WinFacts env top := by
  have h1 := h.stackLimit_ge
  have h2 := env.stat_le_stack
  have h3 := h.alloc_ge
  have h4 := env.alloc_fields.1
  have h5 := h.heap_ge
  have h6 := env.alloc_ok.2.1
  have h7 := h.heapEnd_le
  have h8 := h.top_le
  have h9 := env.layout
  have h10 := env.alloc_ok.2.2.2.2
  have hf := env.alloc_fields.2.2.1
  have f1 := (hf env.alloc.firstSizeOff (by simp)).2
  have f2 := (hf env.alloc.firstNextOff (by simp)).2
  have f3 := (hf env.alloc.bottomOff (by simp)).2
  have f4 := (hf env.alloc.topOff (by simp)).2
  have f5 := (hf env.alloc.pendingOff (by simp)).2
  have f6 := (hf env.alloc.usedOff (by simp)).2
  unfold WinFacts
  omega

/-- **The image's allocator, as numbers.** -/
def ImgFacts (ae : AllocEnv) : Prop :=
  ae.heap = 0xa0002008 ∧ ae.statSize = 48 ∧ ae.sizeOff = 0 ∧ ae.nextOff = 8 ∧ ae.firstSizeOff = 8 ∧
    ae.firstNextOff = 16 ∧ ae.bottomOff = 24 ∧ ae.topOff = 32 ∧ ae.pendingOff = 40 ∧ ae.usedOff = 0 ∧
    ae.bottom = 0x20000000 ∧ ae.top = 0x78000000

theorem imgFacts {ae : AllocEnv} (h : ae = AllocEnv.image) : ImgFacts ae := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TacticH.of_not_or {F G : Prop} (h : ¬ F ∨ G) (hf : F) : G := h.resolve_left fun h => h hf

/-- **A store in a window hits no code**, in a memory whose code map is the entry's. -/
theorem WindowsH.noCodeAt_of_code {env : EnvH} {top : Word} {m M : MachineState} (hw : WindowsH env top m)
    (hc : M.code = m.code) {x : Word} {n : Nat} (hx : inWindow x n = true) (hn : 0 < n) :
    RiscvZkvm.Rv64.noCodeAt M x n = true := by
  simpa only [RiscvZkvm.Rv64.noCodeAt, hc] using hw.noCodeAt hx hn

/-! ## Stores narrower than a word -/

theorem EnvH.static_setByte {env : EnvH} {a : Word} {c : BitVec 8} {m : MachineState} (hs : env.Static m)
    (ha : (alignToDword a).toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ (alignToDword a).toNat) :
    env.Static (m.setByte a c) :=
  EnvH.static_setMem hs ha

theorem EnvH.static_setHalfword {env : EnvH} {a : Word} {c : BitVec 16} {m : MachineState} (hs : env.Static m)
    (ha : (alignToDword a).toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ (alignToDword a).toNat) :
    env.Static (m.setHalfword a c) :=
  EnvH.static_setMem hs ha

theorem EnvH.static_setWord32 {env : EnvH} {a : Word} {c : BitVec 32} {m : MachineState} (hs : env.Static m)
    (ha : (alignToDword a).toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ (alignToDword a).toNat) :
    env.Static (m.setWord32 a c) :=
  EnvH.static_setMem hs ha

theorem FrameW.setHalfword {W : Word → Prop} {m m₁ : MachineState} {a : Word} {c : BitVec 16} (h : FrameW W m m₁)
    (ha : W (alignToDword a)) : FrameW W m (m₁.setHalfword a c) :=
  h.setMem ha

theorem FrameW.setWord32 {W : Word → Prop} {m m₁ : MachineState} {a : Word} {c : BitVec 32} (h : FrameW W m m₁)
    (ha : W (alignToDword a)) : FrameW W m (m₁.setWord32 a c) :=
  h.setMem ha

end Rv64mc

namespace Rv64mc.TacticH

open Lean Meta Elab Tactic
open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Tactic.Sym Rv64mc.Tactic.SymT

/-! ## `omega` with the environment's facts -/

/-- The context's `WindowsH env top m` hypotheses: the proof, `env`, `top`, `m`. -/
def windowsHHyps : MetaM (Array (Expr × Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``Rv64mc.WindowsH 3 then
      let a := ty.getAppArgs
      out := out.push (d.toExpr, a[0]!, a[1]!, a[2]!)
  return out

/-- The environment's facts of the context, each with its proof: `WinFacts` of every `WindowsH`, `ImgFacts` of every
`_ = AllocEnv.image`, every `Offs`. -/
def envFacts : MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let fact? : Option Expr ← do
      if ty.isAppOfArity ``Rv64mc.WindowsH 3 then
        pure (some (← mkAppM ``Rv64mc.WindowsH.winFacts #[d.toExpr]))
      else if ty.isAppOfArity ``Eq 3 && ty.appArg!.consumeMData.isConstOf ``Rv64mc.AllocEnv.image then
        pure (some (← mkAppM ``Rv64mc.imgFacts #[d.toExpr]))
      else if ty.isAppOfArity `Rv64mc.ProofF.Heap.Offs 1 then pure (some d.toExpr)
      else pure none
    let some p := fact? | continue
    let t ← instantiateMVars (← inferType p)
    unless out.any (·.2 == t) do out := out.push (p, t)
  return out

/-- **`omega` as `rv_symT` runs it, with the environment's facts**: `¬ F ∨ goal` by `arithProve`, `F` the facts'
conjunction. -/
def arithH (goal : Expr) : MetaM (Option Expr) := do
  let facts ← envFacts
  if facts.isEmpty then return ← withArith (arithProve goal)
  let mut (pF, F) := facts.back!
  for (p, t) in facts.pop.reverse do
    pF := mkApp4 (mkConst ``And.intro) t F p pF
    F := mkApp2 (mkConst ``And) t F
  let g' ← mkAppM ``Or #[mkNot F, goal]
  let some p ← withArith (arithProve g') | return none
  return some (mkApp4 (mkConst ``Rv64mc.TacticH.of_not_or) F goal p pF)

/-- `inWindow x n = true` by `arithH`, as `inWindow_iff`'s bounds. -/
def winH (x : Expr) (n : Nat) : MetaM (Option Expr) := do
  let xn ← mkAppM ``BitVec.toNat #[x]
  let xe ← mkAppM ``HAdd.hAdd #[xn, mkNatLit n]
  let le (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
  let lo ← mkAppM ``And #[← le (mkNatLit 0x10000000) xn, ← le xe (mkNatLit 0x78000000)]
  let hi ← mkAppM ``And #[← le (mkNatLit 0xa0000000) xn, ← le xe (mkNatLit 0xc0000000)]
  let some p ← arithH (← mkAppM ``Or #[lo, hi]) | return none
  return some (← mkAppM ``Iff.mpr #[← mkAppOptM ``Rv64mc.inWindow_iff #[x, mkNatLit n], p])

/-- `noCodeAt M x n = true` from a `WindowsH` of a memory whose code map `M` keeps. -/
def noCodeH (M x : Expr) (n : Nat) : MetaM (Option Expr) := do
  for (hw, _, _, m0) in ← windowsHHyps do
    let some hc ← codeWalk M m0 | continue
    let some hx ← winH x n | return none
    let hn ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit n])
    return some (← mkAppM ``Rv64mc.WindowsH.noCodeAt_of_code #[hw, hc, hx, hn])
  return none

/-- `WindowsH env t M`: an entry's, the code map kept (`codeWalk`), the stack top no higher (`arithH`). -/
def windowsHProof (env t M : Expr) : MetaM (Option Expr) := do
  for (hw, env0, top0, m0) in ← windowsHHyps do
    unless env0 == env do continue
    let some hc ← codeWalk M m0 | continue
    let mut h := hw
    unless t.consumeMData == top0.consumeMData do
      let hleT ← mkAppM ``LE.le #[← mkAppM ``BitVec.toNat #[t], ← mkAppM ``BitVec.toNat #[top0]]
      let some hle ← arithH hleT | continue
      h ← mkAppM ``Rv64mc.WindowsH.callee #[h, hle]
    unless M.consumeMData == m0.consumeMData do
      h ← mkAppM ``Rv64mc.WindowsH.after #[h, hc]
    return some h
  return none

/-! ## The walkers -/

/-- The narrower stores, with their `Static` and `FrameW` lemmas. -/
def narrowStores : List (Name × Name × Name) :=
  [(``MachineState.setByte, ``Rv64mc.EnvH.static_setByte, ``Rv64mc.FrameW.setByte),
    (``MachineState.setHalfword, ``Rv64mc.EnvH.static_setHalfword, ``Rv64mc.FrameW.setHalfword),
    (``MachineState.setWord32, ``Rv64mc.EnvH.static_setWord32, ``Rv64mc.FrameW.setWord32)]

/-- A goal `ty`: `prove`'s proof, or a new goal of `g`'s context. -/
def orGoal (g : MVarId) (ty : Expr) (prove : MetaM (Option Expr)) : MetaM (Expr × List MVarId) := do
  if let some p ← (try prove catch _ => pure none) then return (p, [])
  let h ← newGoal g ty
  return (h, [h.mvarId!])

/-- A hypothesis whose type is exactly `ty` (up to metadata). -/
def exactHyp (ty : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).consumeMData == ty then return some d.toExpr
  return none

/-- `env.Static X` as `(env, X)`, whether as the projection function's application or as a projection. -/
def staticParts? (ty : Expr) : Option (Expr × Expr) :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Rv64mc.EnvH.Static 2 then some (ty.appFn!.appArg!.consumeMData, ty.appArg!.consumeMData)
  else match ty with
    | .app (.proj ``Rv64mc.EnvH 0 env) X => some (env.consumeMData, X.consumeMData)
    | _ => none

/-- A hypothesis `env.Static X`, in either form. -/
def staticHyp (env X : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (e, Y) := staticParts? (← instantiateMVars d.type) then
      if e == env && Y == X then return some d.toExpr
  return none

/-- **`env.Static X`** through the stores of `X` down to a hypothesis, each store's apartness from the static data
by `arithH` or left. -/
partial def staticWalk (g : MVarId) (env X : Expr) : MetaM (Option (Expr × List MVarId)) := do
  let X := X.consumeMData
  let env := env.consumeMData
  if let some h ← staticHyp env X then return some (h, [])
  let apart (a : Expr) : MetaM Expr := do
    let an ← mkAppM ``BitVec.toNat #[a]
    mkAppM ``Or #[← mkAppM ``LT.lt #[an, ← mkAppM ``BitVec.toNat #[← mkAppM ``Rv64mc.EnvH.staticLo #[env]]],
      ← mkAppM ``LE.le #[← mkAppM ``BitVec.toNat #[← mkAppM ``Rv64mc.EnvH.staticHi #[env]], an]]
  if X.isAppOfArity ``MachineState.setMem 3 then
    let some (pN, gs) ← staticWalk g env X.appFn!.appFn!.appArg! | return none
    let ty ← apart X.appFn!.appArg!
    let (pa, gs') ← orGoal g ty (arithH ty)
    return some (← mkAppOptM ``Rv64mc.EnvH.static_setMem #[none, none, X.appArg!, none, pN, pa], gs ++ gs')
  for (c, ls, _) in narrowStores do
    if X.isAppOfArity c 3 then
      let some (pN, gs) ← staticWalk g env X.appFn!.appFn!.appArg! | return none
      let ty ← apart (← mkAppM ``alignToDword #[X.appFn!.appArg!])
      let (pa, gs') ← orGoal g ty (arithH ty)
      return some (← mkAppOptM ls #[none, none, X.appArg!, none, pN, pa], gs ++ gs')
  return none

/-- `W a`, beta-reduced, by `arithH` or left. -/
def memberGoal (g : MVarId) (W a : Expr) : MetaM (Expr × List MVarId) := do
  let ty := (mkApp W a).headBeta
  let (p, gs) ← orGoal g ty (arithH ty)
  return (← mkExpectedTypeHint p (mkApp W a), gs)

/-- **`FrameW W m X`** through the stores of `X` and the callee frames of the context (`FrameW W' N X`), down to
`m`: each store's membership in `W` by `arithH` or left, each callee's write-set inclusion left. -/
partial def frameWalk (g : MVarId) (W m X : Expr) (fuel : Nat := 400) : MetaM (Option (Expr × List MVarId)) := do
  let X := X.consumeMData
  if fuel == 0 then return none
  if X == m.consumeMData then return some (← mkAppM ``Rv64mc.FrameW.refl #[W, m], [])
  if let some h ← exactHyp (mkApp3 (mkConst ``Rv64mc.FrameW) W m X) then return some (h, [])
  if X.isAppOfArity ``MachineState.setMem 3 then
    let some (pN, gs) ← frameWalk g W m X.appFn!.appFn!.appArg! (fuel - 1) | return none
    let (pa, gs') ← memberGoal g W X.appFn!.appArg!
    return some (← mkAppOptM ``Rv64mc.FrameW.setMem #[W, none, none, none, X.appArg!, pN, pa], gs ++ gs')
  for (c, _, lf) in narrowStores do
    if X.isAppOfArity c 3 then
      let some (pN, gs) ← frameWalk g W m X.appFn!.appFn!.appArg! (fuel - 1) | return none
      let (pa, gs') ← memberGoal g W (← mkAppM ``alignToDword #[X.appFn!.appArg!])
      return some (← mkAppOptM lf #[W, none, none, none, X.appArg!, pN, pa], gs ++ gs')
  -- a callee's frame `FrameW W' N X`
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Rv64mc.FrameW 3 && ty.appArg!.consumeMData == X do continue
    let N := ty.appFn!.appArg!
    if N.consumeMData == X then continue
    let some (pN, gs) ← frameWalk g W m N (fuel - 1) | continue
    let W' := ty.appFn!.appFn!.appArg!
    let incT ← withLocalDeclD `a (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun a => do
      mkForallFVars #[a] (← mkArrow (mkApp W' a).headBeta (mkApp W a).headBeta)
    let hinc ← newGoal g incT
    return some (← mkAppM ``Rv64mc.FrameW.trans #[pN, d.toExpr, hinc], gs ++ [hinc.mvarId!])
  return none

/-! ## The closer -/

/-- Run `x`, out of recursion depth or heartbeats restoring the state and giving `none`. -/
def safely {α : Type} (x : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← saveState
  tryCatchRuntimeEx x fun _ => do saved.restore; return none

/-- **The closer over `HoldsTH`'s names**: a goal split at `∧`, `HoldsTH`'s and `HoldsH`'s pre- and postconditions
unfolded, then `WindowsH`, `env.Static`, `FrameW`, `noCodeAt`, a window, an alignment, the code map, a fact about
numbers; what none of these closes is left, or with `fallback` handed to `rv_closeT`'s closer. -/
partial def closeTH (g : MVarId) (fallback : Bool) : MetaM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if ty.isAppOf ``Lprog.Isa.Total then return [g]
  if ty.isAppOfArity ``And 2 then
    let a := ty.appFn!.appArg!
    let b := ty.appArg!
    let ga ← newGoal g a
    let gb ← newGoal g b
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    return (← closeTH ga.mvarId! fallback) ++ (← closeTH gb.mvarId! fallback)
  if [``Rv64mc.HoldsTH.pre, ``Rv64mc.HoldsTH.post, ``Rv64mc.HoldsH.pre, ``Rv64mc.HoldsH.post].any ty.isAppOf then
    let some ty' ← unfoldDefinition? ty | return [g]
    return ← closeTH (← g.replaceTargetDefEq ty'.headBeta) fallback
  let done (p : Option Expr) : MetaM (Option (List MVarId)) := do
    let some p := p | return none
    g.assign p
    return some []
  let walked (r : Option (Expr × List MVarId)) : MetaM (Option (List MVarId)) := do
    let some (p, gs) := r | return none
    g.assign p
    let mut left := []
    for h in gs do left := left ++ (← closeTH h fallback)
    return some left
  let r? : Option (List MVarId) ← safely do
    if ty.isAppOfArity ``Rv64mc.WindowsH 3 then
      let a := ty.getAppArgs
      return ← done (← windowsHProof a[0]! a[1]! a[2]!)
    if let some (env, X) := staticParts? ty then
      return ← walked (← staticWalk g env X)
    if ty.isAppOfArity ``Rv64mc.FrameW 3 then
      let a := ty.getAppArgs
      return ← walked (← frameWalk g a[0]! a[1]! a[2]!)
    if ty.isAppOfArity ``Eq 3 then
      let l := ty.appFn!.appArg!.consumeMData
      let r := ty.appArg!.consumeMData
      if l.isAppOfArity ``MachineState.code 1 && r.isAppOfArity ``MachineState.code 1 then
        return ← done (← codeWalk l.appArg! r.appArg!)
      if r.isConstOf ``Bool.true then
        if l.isAppOfArity ``Rv64mc.inWindow 2 then
          if let some n ← natVal? l.appArg! then return ← done (← winH l.appFn!.appArg! n)
        if l.isAppOfArity ``RiscvZkvm.Rv64.noCodeAt 3 then
          if let some n ← natVal? l.appArg! then return ← done (← noCodeH l.appFn!.appFn!.appArg! l.appFn!.appArg! n)
    if (← arithProp ty).isSome then return ← done (← arithH ty)
    return none
  if let some left := r? then return left
  if fallback then closeSideTSafe g else return [g]

/-- `closeTH` on every goal but the executor's continuations. -/
def closeAll (fallback : Bool) : TacticM Unit := do
  let mut left := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    left := left ++ (← closeTH g fallback)
  setGoals left.toList

/-! ## The tactics -/

/-- **`rv_symTH hp stop [pcs] through [heads] with [facts] using [contracts]`**: `rv_symT`, then the closers over
`HoldsTH`'s names on every side goal it left. -/
syntax (name := rvSymTH) "rv_symTH " term Rv64mc.Tactic.Sym.rvSymArgs : tactic

@[tactic rvSymTH] def evalRvSymTH : Tactic := fun stx => do
  evalRvSymT stx
  closeAll false

/-- **`rv_autoTH hp …`**: `rv_autoT`, then the closers over `HoldsTH`'s names on every side goal it left. -/
syntax (name := rvAutoTH) "rv_autoTH " term Rv64mc.Tactic.Sym.rvSymArgs : tactic

@[tactic rvAutoTH] def evalRvAutoTH : Tactic := fun stx => do
  evalRvAutoT stx
  closeAll false

/-- **`rv_closeTH`**: on every goal, the closers over `HoldsTH`'s names, then `rv_closeT`'s. -/
syntax (name := rvCloseTH) "rv_closeTH" : tactic

@[tactic rvCloseTH] def evalRvCloseTH : Tactic := fun _ => closeAll true

/-- Run `walk` on the main goal of head `c` and arity `n`: its proof, the goals it leaves after the closers. -/
def walkMain (c : Name) (n : Nat) (walk : MVarId → Array Expr → MetaM (Option (Expr × List MVarId))) :
    TacticM Unit := do
  let g ← getMainGoal
  let left ← g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    unless ty.isAppOfArity c n do throwError "the goal is not a `{c}`"
    let some (p, gs) ← walk g ty.getAppArgs | throwError "the walk does not reach a hypothesis"
    g.assign p
    let mut left := []
    for h in gs do left := left ++ (← closeTH h false)
    pure left
  replaceMainGoal left

/-- **`rv_staticTH`**: `env.Static X` through the stores of `X` to a hypothesis, leaving the apartness of each store
`arithH` does not show. -/
syntax (name := rvStaticTH) "rv_staticTH" : tactic

@[tactic rvStaticTH] def evalRvStaticTH : Tactic := fun _ => do
  let g ← getMainGoal
  let left ← g.withContext do
    let some (env, X) := staticParts? (← instantiateMVars (← g.getType)) | throwError "the goal is not `env.Static X`"
    let some (p, gs) ← staticWalk g env X | throwError "the walk does not reach a hypothesis"
    g.assign p
    let mut left := []
    for h in gs do left := left ++ (← closeTH h false)
    pure left
  replaceMainGoal left

/-- **`rv_frameTH`**: `FrameW W m X` through the stores and the callee frames in the context, leaving each store's
`W a` that `arithH` does not show and each callee's `∀ a, W' a → W a`. -/
syntax (name := rvFrameTH) "rv_frameTH" : tactic

@[tactic rvFrameTH] def evalRvFrameTH : Tactic := fun _ =>
  walkMain ``Rv64mc.FrameW 3 fun g a => frameWalk g a[0]! a[1]! a[2]!

/-- **`rv_windowsTH`**: `WindowsH env t M` from a `WindowsH` of the context. -/
syntax (name := rvWindowsTH) "rv_windowsTH" : tactic

@[tactic rvWindowsTH] def evalRvWindowsTH : Tactic := fun _ =>
  walkMain ``Rv64mc.WindowsH 3 fun _ a => do return (← windowsHProof a[0]! a[1]! a[2]!).map (·, [])

end Rv64mc.TacticH

/-- info: 'Rv64mc.WindowsH.winFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.WindowsH.winFacts
