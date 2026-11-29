/-
  LeanVM.Guest.B1.Fwd.PureIn

  `Program.PureIn` as a kernel check: a set of functions placing nothing.
-/

module

public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Common.Find
public meta import Lean.Meta.Basic
public meta import Lean.Elab.Term

namespace LeanVM.Guest.B1.Tables

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

mutual
/-- `Stmt.pure`, a callee's membership by `mem`. -/
def pureBy (mem : String → Bool) : Stmt → Bool
  | .atom a => atomUnplaced a
  | .ite _ z n => pureListBy mem z && pureListBy mem n
  | .match_ _ arms => pureArmsBy mem arms
  | .call f _ _ => mem f
  | .callIf _ f _ => mem f
  | .dispatch _ fs _ _ => fs.all mem
  | .ret _ => true

/-- `Stmt.pureList`, a callee's membership by `mem`. -/
def pureListBy (mem : String → Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => pureBy mem s && pureListBy mem ss

/-- `Stmt.pureArms`, a callee's membership by `mem`. -/
def pureArmsBy (mem : String → Bool) : List (List Stmt) → Bool
  | [] => true
  | a :: as => pureListBy mem a && pureArmsBy mem as
end

mutual
theorem pureBy_eq {S : List String} {mem : String → Bool} (h : ∀ f, mem f = decide (f ∈ S)) :
    ∀ s, pureBy mem s = Stmt.pure S s
  | .atom _ => by simp only [pureBy, Stmt.pure]
  | .ite _ z n => by simp only [pureBy, Stmt.pure, pureListBy_eq h z, pureListBy_eq h n]
  | .match_ _ arms => by simp only [pureBy, Stmt.pure, pureArmsBy_eq h arms]
  | .call f _ _ => by simp only [pureBy, Stmt.pure, h]
  | .callIf _ f _ => by simp only [pureBy, Stmt.pure, h]
  | .dispatch _ fs _ _ => by
      simp only [pureBy, Stmt.pure]
      exact congrArg (fs.all ·) (funext h)
  | .ret _ => by simp only [pureBy, Stmt.pure]

theorem pureListBy_eq {S : List String} {mem : String → Bool} (h : ∀ f, mem f = decide (f ∈ S)) :
    ∀ l, pureListBy mem l = Stmt.pureList S l
  | [] => by simp only [pureListBy, Stmt.pureList]
  | s :: ss => by simp only [pureListBy, Stmt.pureList, pureBy_eq h s, pureListBy_eq h ss]

theorem pureArmsBy_eq {S : List String} {mem : String → Bool} (h : ∀ f, mem f = decide (f ∈ S)) :
    ∀ as, pureArmsBy mem as = Stmt.pureArms S as
  | [] => by simp only [pureArmsBy, Stmt.pureArms]
  | a :: as => by simp only [pureArmsBy, Stmt.pureArms, pureListBy_eq h a, pureArmsBy_eq h as]
end

/-- Membership by the names' encodings is membership. -/
theorem memEnc_eq (S : List String) (f : String) :
    (S.map encS).any (Nat.beq · (encS f)) = decide (f ∈ S) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · intro h
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    rwa [encS_inj (Nat.eq_of_beq_eq_true hb)] at hg
  · exact fun h ↦ List.any_eq_true.mpr ⟨encS f, List.mem_map_of_mem h, Nat.beq_refl _⟩

/-- `Program.PureIn` of the core program, as a check: its functions read at their positions `js`
(`nthR`), a callee's membership by the names' encodings (`encS`). No name is compared with the
program's other names: `pureIn_of_pureInI` reads `S` off the positions by a definitional equality,
which the kernel decides on the string literals as they are. -/
noncomputable def pureInI (S : List String) (js : List ℕ) : Bool :=
  js.all fun j ↦ match nthR coreProgram j with
    | some fn => pureListBy (fun f ↦ (S.map encS).any (Nat.beq · (encS f))) fn.body
    | none => false

theorem pureIn_of_pureInI {S : List String} {js : List ℕ}
    (hS : js.map (fun j ↦ (nthR coreProgram j).map Fn.name) = S.map some) (h : pureInI S js = true) :
    coreProgram.PureIn S := by
  intro g hg fn hf
  obtain ⟨j, hj, e⟩ := List.mem_map.mp (hS ▸ List.mem_map_of_mem (f := some) hg)
  obtain ⟨fn', h1, h2⟩ := Option.map_eq_some_iff.mp e
  rw [coreProgram_find?_nth h1 h2, Option.some.injEq] at hf
  subst hf
  have := List.all_eq_true.mp h j hj
  rw [h1] at this
  exact (pureListBy_eq (memEnc_eq S) _).symm.trans this

end

/-! ## The positions of a list of names -/

public meta section

open Lean Meta in
/-- The string literals of a list term. -/
partial def strLits (e : Expr) : MetaM (List String) := do
  match e.consumeMData.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => match h.consumeMData with
    | .lit (.strVal s) => return s :: (← strLits t)
    | h => throwError "core_idxs%: not a string literal: {h}"
  | (``List.nil, _) => return []
  | _ => throwError "core_idxs%: not a list: {e}"

open Lean Elab Term Meta in
/-- `core_idxs% S`: the positions in `coreProgram` of the functions named in `S`, a list of names
reduced at elaboration, read off the stable names' indices (`Data.N`, `Data.I`). Nothing here is trusted:
`pureIn_of_pureInI` checks them. -/
elab:max "core_idxs% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkApp (mkConst ``List [.zero]) (mkConst ``String)))
  let e ← withTransparency .all <| Meta.reduce e
  let env ← getEnv
  let stable : Std.HashMap String Name := env.constants.fold (init := {}) fun m n c =>
    match n, c with
    | .str p s, .defnInfo d => if p == `LeanVM.Guest.Data.N then
        (match d.value.consumeMData with | .lit (.strVal v) => m.insert v (Name.mkSimple s) | _ => m)
      else m
    | _, _ => m
  let js ← (← strLits e).mapM fun s => do
    let some st := stable.get? s | throwError "core_idxs%: no function {s}"
    let some (.defnInfo d) := env.find? (`LeanVM.Guest.Data.I ++ st)
      | throwError "core_idxs%: no index of {s}"
    let v ← instantiateMVars d.value
    let some j := (if v.isAppOfArity ``OfNat.ofNat 3 then v.appFn!.appArg!.rawNatLit? else v.rawNatLit?)
      | throwError "core_idxs%: {s}'s index is not a numeral"
    return mkNatLit j
  return js.foldr (fun j l => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) j l)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

end
end LeanVM.Guest.B1.Tables
