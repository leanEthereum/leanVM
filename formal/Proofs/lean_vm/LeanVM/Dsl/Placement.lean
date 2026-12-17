/-
  LeanVM.Dsl.Placement

  A runtime `match` placed as the zkDSL's lowering placed it, without the guest saying how: a `match` right after another chains from it, and arms that hash share the Keccak constants set before them.
-/

module

public import LeanVM.Dsl.Control
public import LeanVM.Dsl.KeccakLogic

/-!
# Placement of a `match`

Two records of the trace change where the back end places a `match`'s values, not what the program computes, and the zkDSL's lowering made both from the program's shape. `B.matchPlaced` makes them the same way, so a guest's `vm_match` (`LeanVM.Dsl.Notation`) writes neither:

* A `match` followed in its block by another one, nothing emitted between them, ends each arm in the dispatch of the next one: its `chain` event (`B.chain`) goes between its targets and its arms. It is recorded when the next `match` is elaborated (`B.placeChain`), at the place the first one noted (`St.lastMatch`); the line markers after it move with the events.
* The arms of a `match` that hash (a `KECCAK` among their statements, found by elaborating them once where the `match` is and dropping the state) read the padding run and a two-to-one hash's closing lane from cells set before the arms (`B.keccakConsts`, the zkDSL lowering's `inlineArms`), unless the `match` is chained from the one before, whose arms it continues.

`spec_matchPlaced`: some arm `j` below the arm count runs, at `x = g^j`, and its fact holds; the two records emit nothing, and the constants are `SET`s whose facts it does not need.
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core LeanVM.Compiler

@[expose] public section

mutual
/-- Whether a statement hashes: a `KECCAK` at any depth. -/
def stmtHashes : Stmt → Bool
  | .atom (.keccak ..) => true
  | .ite _ z n => stmtsHash z || stmtsHash n
  | .match_ _ arms => armsHashStmts arms
  | _ => false

/-- Whether a block hashes. -/
def stmtsHash : List Stmt → Bool
  | [] => false
  | s :: ss => stmtHashes s || stmtsHash ss

/-- Whether some arm hashes. -/
def armsHashStmts : List (List Stmt) → Bool
  | [] => false
  | a :: as => stmtsHash a || armsHashStmts as
end

/-- The state after the previous `match` of the block is chained into the next one, if nothing was emitted since it: its `chain` event inserted where it noted, the later line markers moved with the events; and whether it was. -/
def placeChainSt (st : St) : Bool × St :=
  match st.lastMatch with
  | some (pos, n) =>
    if n == st.out.size then
      (true, { st with
        trace := (st.trace.toList.take pos ++ [Event.chain] ++ st.trace.toList.drop pos).toArray
        lines := st.lines.map fun (k, l) => (if pos ≤ k then k + 1 else k, l) })
    else (false, st)
  | none => (false, st)

namespace B

/-- Chain the previous `match` of the block into the next one, if nothing was emitted since it. -/
def placeChain : B Bool := modifyGet placeChainSt

/-- Whether the arms hash, elaborated where the `match` is: a dry run whose state is dropped. -/
def armsHash {α : Type} (arms : List (B α)) : B Bool := do
  let st ← get
  return ((blocks arms).run st).1.any fun r => stmtsHash r.2

/-- The padding run and a two-to-one hash's closing lane, set before arms that hash (the zkDSL lowering's `inlineArms`), when `set`. -/
def keccakConsts (set : Bool) : B Unit :=
  if set then do
    let _ ← Keccak.padRun
    let _ ← B.const Keccak.twoToOneClose
    pure ()
  else pure ()

/-- `targets = match(log(x), ...)` placed as the zkDSL's lowering placed it: chained from the `match` before it in the block if nothing was emitted between them, the Keccak constants set before arms that hash unless it is chained; then noted as the block's last `match`. Arm `j` runs at `x = g^j` on the target cells. -/
def matchPlaced {τ : Ty} {α : Type} (x : Var τ) (ts : List (Option V))
    (arms : List (List V → B α)) : B (List V) := do
  let chainedIn ← placeChain
  let cells ← targets ts
  let st ← get
  let bodies := arms.map (· cells)
  let hash ← armsHash bodies
  keccakConsts (!chainedIn && hash)
  let _ ← matchArms x bodies
  modify fun st' => { st' with lastMatch := some (st.trace.size, st'.out.size) }
  return cells

end B

/-! ## The logic -/

variable {C : CallRel} {rd : Reader}

theorem spec_placeChain : Spec C rd B.placeChain (fun _ _ => True) :=
  Spec.silent fun st => by
    show (placeChainSt st).2.out = st.out
    unfold placeChainSt
    split
    · split <;> rfl
    · rfl

theorem spec_targets (ts : List (Option V)) : Spec C rd (B.targets ts) (fun _ _ => True) :=
  Spec.silent fun _ => rfl

theorem spec_armsHash {α : Type} (arms : List (B α)) : Spec C rd (B.armsHash arms) (fun _ _ => True) :=
  Spec.silent fun _ => rfl

theorem spec_padRun_any : Spec C rd Keccak.padRun (fun _ _ => True) := fun st => by
  cases h : st.keccakPad with
  | none =>
    rw [padRun_run_none h]
    exact (Spec.mono spec_setPadRun fun _ _ _ => trivial) st
  | some o =>
    rw [padRun_run_some h]
    exact ⟨[], by simp, fun _ _ _ hh => ⟨trivial, by simpa [Stmt.HoldsList] using hh⟩⟩

theorem spec_keccakConsts (set : Bool) : Spec C rd (B.keccakConsts set) (fun _ _ => True) := by
  cases set
  · exact Spec.pure ()  |> fun h => Spec.mono h fun _ _ _ => trivial
  · exact Spec.mono (Spec.bind spec_padRun_any fun _ => Spec.bind (spec_const _) fun _ =>
      Spec.pure ()) fun _ _ _ => trivial

/-- Blocks: they emit nothing where they run, one per action, and each one's statements say what its action's do. -/
theorem spec_blocks {α : Type} {Q : α → Val → Prop} :
    ∀ (ms : List (B α)), (∀ m ∈ ms, Spec C rd m Q) → ∀ st : St,
      ((B.blocks ms).run st).2.out = st.out ∧ (((B.blocks ms).run st).1.length = ms.length ∧
        ∀ r ∈ ((B.blocks ms).run st).1, BlockOK C rd Q r)
  | [], _, _ => ⟨rfl, rfl, by simp [B.blocks, StateT.run, pure, StateT.pure]⟩
  | m :: ms, h, st => by
    obtain ⟨h1, h2⟩ := spec_block (h m (by simp)) st
    obtain ⟨h3, h4, h5⟩ := spec_blocks ms (fun m' hm => h m' (by simp [hm])) ((B.block m).run st).2
    refine ⟨?_, ?_, ?_⟩
    · change ((B.blocks ms).run ((B.block m).run st).2).2.out = st.out
      rw [h3, h1]
    · change (((B.block m).run st).1 :: ((B.blocks ms).run ((B.block m).run st).2).1).length = _
      simp [h4]
    · change ∀ r ∈ ((B.block m).run st).1 :: ((B.blocks ms).run ((B.block m).run st).2).1, _
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h2
      · exact h5 r hr

theorem spec_emitMatch {α : Type} {Q : α → Val → Prop} (x : V) (rs : List (α × List Stmt))
    (h : ∀ r ∈ rs, BlockOK C rd Q r) :
    Spec C rd (B.emit (.match_ x (rs.map (·.2)))) (fun _ σ => ∃ (j : Nat) (hj : j < rs.length),
      σ x = ofK (addressOfIndex j) ∧ Q rs[j].1 σ) := fun st =>
  ⟨[.match_ x (rs.map (·.2))], by change (st.out.push _).toList = _; simp, fun σ next kret hh => by
    simp only [Stmt.HoldsList] at hh
    obtain ⟨j, hj, hx, ha⟩ := (holds_match_iff x _ _ kret).mp hh
    simp only [List.length_map] at hj
    obtain ⟨q, hn⟩ := h rs[j] (List.getElem_mem hj) σ _ kret (by simpa using ha)
    exact ⟨⟨j, hj, hx, q⟩, hn⟩⟩

/-- **A `match`**: some arm `j` below the arm count runs, at `x = g^j`, and its fact holds of its result. -/
theorem spec_matchArms {τ : Ty} {α : Type} (x : Var τ) {arms : List (B α)} {Q : α → Val → Prop}
    (h : ∀ m ∈ arms, Spec C rd m Q) :
    Spec C rd (B.matchArms x arms) (fun rs σ => rs.length = arms.length ∧
      ∃ (j : Nat) (hj : j < rs.length), σ x.v = ofK (addressOfIndex j) ∧ Q rs[j] σ) :=
  Spec.mono (Spec.bindOn (P := fun rs => rs.length = arms.length ∧ ∀ r ∈ rs, BlockOK C rd Q r)
      (spec_blocks arms h) fun rs hrs =>
      Spec.bind (spec_emitMatch x.v rs hrs.2) fun _ => Spec.pure (rs.map (·.1)))
    (by
      rintro _ σ ⟨rs, ⟨hl, -⟩, _, ⟨j, hj, hx, hq⟩, rfl⟩
      exact ⟨by simp [hl], j, by simpa using hj, hx, by simpa using hq⟩)

/-- **A placed `match`**: some arm `j` below the arm count runs, at `x = g^j`, on the target cells, and its fact holds; the placement records emit nothing. -/
theorem spec_matchPlaced {τ : Ty} {α : Type} (x : Var τ) (ts : List (Option V))
    {arms : List (List V → B α)} {Q : α → Val → Prop}
    (h : ∀ cells, ∀ m ∈ arms, Spec C rd (m cells) Q) :
    Spec C rd (B.matchPlaced x ts arms) (fun _ σ =>
      ∃ (j : Nat) (r : α), j < arms.length ∧ σ x.v = ofK (addressOfIndex j) ∧ Q r σ) := by
  unfold B.matchPlaced
  refine Spec.mono (Spec.bind spec_placeChain fun chainedIn =>
    Spec.bind (spec_targets ts) fun cells =>
    Spec.bind spec_get fun st =>
    Spec.bind (spec_armsHash _) fun hash =>
    Spec.bind (spec_keccakConsts _) fun _ =>
    Spec.bind (spec_matchArms (Q := Q) x (arms := arms.map (· cells)) fun m hm => ?_) fun _ =>
    Spec.bind (Spec.silent (m := modify fun st' => { st' with
      lastMatch := some (st.trace.size, st'.out.size) }) fun _ => rfl) fun _ =>
    Spec.pure cells) ?_
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    exact h cells f hf
  · rintro _ σ ⟨_, -, cells, -, _, -, _, -, _, -, rs, ⟨hl, j, hj, hx, hq⟩, -⟩
    exact ⟨j, rs[j], by simpa [hl] using hj, hx, hq⟩

end
end LeanVM.Dsl
