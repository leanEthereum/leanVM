module

public import X86.Auto.SiteAlloc
public import X86.Auto.CallV
public import X86.Auto.ViewFn
public meta import Lean.Elab.Tactic
public meta import X86.Sym

/-!
# Returns: a postcondition's `Eff` from the cuts' changes (`cells_c`, `At2H.leafEffC`, `Eff.keepOn`)

A function's postcondition states its changes as `Eff m d' F` over its own cells `F`. Its cuts carry the changes
since the entry (or since a callee returned) over finer cells, and the return leaf writes the frame and some region
cells. Composing them is `Eff.trans` and `Eff.mono` with a containment `∀ a, InC L a → InC F a`, which `cells_c`
proves: each cell of `L` in a cell of `F` with the same root, the `Wi` and the container's `NoWrap` by `bv_lin`.
`At2H.leafEffC` is a leaf's writes (frame and decided region cells, `wrOkR`) as an `Eff` over any cells containing
them, the registry kept when those cells are apart from it (`Sep.notReg`). `Eff.keepOn`: a mapped cell apart from
the registry and from every changed cell is unchanged.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

/-- **Cells inside cells**: each cell of `L` within cell `i` of `F`, that one not wrapping. -/
theorem inC_sub {L F : List Rng} {I : List Nat}
    (h : All2 (fun i c => ∃ X, F[i]? = some X ∧ Wi c X ∧ NoWrap X.1 X.2) I L) : ∀ a, InC L a → InC F a := by
  intro a ⟨c, hc, ha⟩
  obtain ⟨_, _, X, hX, hw, hn⟩ := forall₂_mem h hc
  exact ⟨X, List.mem_of_getElem? hX, in_wi hw hn ha⟩

section
variable [AllocModel] {d d' : DataMem} {F : List Rng}

/-- A change inside `L` is one inside `F` when each cell of `L` lies in `F` or was not data memory. -/
theorem Eff.mono' {a b : DataMem} {L F : List Rng} (h : Eff a b L)
    (hs : ∀ x ∈ L, ∀ p, In x p → (∃ y ∈ F, In y p) ∨ a.get? p = none) : Eff a b F := by
  refine ⟨fun p hp => h.same p fun hc => hp ?_, h.kept⟩
  rcases hc with ⟨x, hx, hin⟩ | hc | hc
  · rcases hs x hx p hin with h' | h'
    · exact .inl h'
    · exact .inr (.inr h')
  · exact .inr (.inl hc)
  · exact .inr (.inr hc)

/-- A byte of an owned cell is not the registry's. -/
theorem Sep.notReg {own ro : List Rng} (hS : Sep d own ro) : ∀ a, InC own a → ¬ InRange base size a :=
  fun _ ⟨c, hc, h⟩ hr => not_in_apart (hS.nw c (List.mem_append_left _ hc)) base_nw
    (hS.reg c (List.mem_append_left _ hc)) h hr

/-- **A cell no change touched**: mapped, apart from the registry and from each changed cell. -/
theorem Eff.keepOn (he : Eff d d' F) {c : Rng} (hm : Mapped d c.1 c.2) (hn : NoWrap c.1 c.2)
    (hr : Apart c.1 c.2 base size) (hF : ∀ x ∈ F, NoWrap x.1 x.2 ∧ Ap c x) : SameOn d d' c := fun a ha =>
  he.same a fun h => by
    rcases h with ⟨x, hx, h⟩ | h | h
    · exact not_in_ap (hF x hx).2 hn (hF x hx).1 ha h
    · exact not_in_apart hn base_nw hr ha h
    · have := mapped_at hm hn ha
      rw [h] at this
      cases this

/-- The registry kept by a change inside cells apart from it. -/
theorem Eff.live (he : SameOutside d d' fun a => InC F a) (hF : ∀ a, InC F a → ¬ InRange base size a) :
    ∀ q, live d' q = live d q := fun q => by
  rw [live_congr fun i hi => he _ fun h => hF _ h (DispatchKit.inRange_self base_nw hi)]

end

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **A leaf's writes as an `Eff`** over cells `F` holding them (the frame below the return slot, the region cells
`R`), the registry kept when `F` is apart from it. -/
theorem At2H.leafEffC (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {R : List (Nat × Nat × Nat)} {F : List Rng} (hF : ∀ a, InC ((fb m0 fsz, fsz) :: cellsOf A g R) a → InC F a)
    (hreg : ∀ a, InC F a → ¬ InRange base size a) (hr0 : A.rs[0]? = some (17, fsz + 8) := by decide +kernel)
    (hok : wrOkR fsz R S = true := by decide +kernel) :
    Eff st.data.dmem st'.data.dmem F ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q := by
  have hs : SameOutside st.data.dmem st'.data.dmem fun a => InC F a :=
    (At2H.leafCells hA hr0 hm hok).mono fun a h => hF a h
  exact ⟨⟨hs.mono fun _ h => .inl h, hm.kept hA.wf⟩, Eff.live hs hreg⟩

end

/-! ## `cells_c` -/

open Lean Meta Elab Tactic X86.Auto.CallV

/-- `cells_c [f, …]`: a goal `∀ a, InC L a → InC F a` (`L`, `F` literal lists): each cell of `L` in the first cell of
`F` with the same root where `bv_lin [f, …]` proves the `Wi` and the container's `NoWrap`. -/
syntax "cells_c" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cells_c $[[$fs?,*]]?) => do
    let fs : Array Term := (fs?.map (·.getElems)).getD #[]
    withMainContext do
      let goal ← instantiateMVars (← getMainTarget)
      let (L, F) ← forallTelescopeReducing goal fun xs b => do
        unless xs.size == 2 do throwError "cells_c: not `∀ a, InC L a → InC F a`{indentExpr goal}"
        let hL ← whnfR (← inferType xs[1]!)
        let b ← whnfR b
        unless hL.isAppOf ``InC && b.isAppOf ``InC do throwError "cells_c: not InC{indentExpr goal}"
        return (hL.getAppArgs[0]!, b.getAppArgs[0]!)
      let (ls, r1) ← splitList L
      let (fs', r2) ← splitList F
      if r1.isSome || r2.isSome then throwError "cells_c: not literal lists"
      let roots ← fs'.mapM fun c => do rootOf (← whnfR (← cellBase c))
      let mut I : Array Nat := #[]
      for c in ls do
        let r ← rootOf (← whnfR (← cellBase c))
        let mut found : Option Nat := none
        for i in [0:fs'.size] do
          unless r == roots[i]! || (← withReducible (isDefEq r roots[i]!)) do continue
          let X := fs'[i]!
          let wi ← mkAppM ``Wi #[c, X]
          let nw ← mkAppM ``NoWrap #[← cellBase X, ← mkAppM ``Prod.snd #[X]]
          if (← closes wi (← `(tactic| bv_lin [$fs,*]))) &&
              (← closes nw (← `(tactic| ((try dsimp only); bv_lin [$fs,*])))) then
            found := some i
            break
        match found with
        | some i => I := I.push i
        | none => throwError "cells_c: no container for{indentExpr c}"
      evalTactic (← `(tactic| refine X86.Auto.V.inC_sub (I := $(← lit I)) ?_))
      evalTactic (← `(tactic| repeat' (first | exact All2.nil | refine All2.cons ⟨_, rfl, ?_, ?_⟩ ?_)))
      evalTactic (← `(tactic| all_goals ((try dsimp only); bv_lin [$fs,*])))

end

end X86.Auto.V
