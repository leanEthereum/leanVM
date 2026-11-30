module

public import X86.Auto.Lin
public import X86.Cfg.Sim2HeapCall

/-!
# Edges modulo affine forms

A leaf's register holds the value a target cut names when the two have one affine form (`linEq`). `relin tg S`
rewrites each register of `tg` that `S` holds in another form to the target's term, and keeps `Match`
(`relin_match`). `relinE σ0 A B S` is the target cut's registers, rewritten into the source's environment by the
edge's substitution; an edge is then the existing check `edgeOk2H` on `relinE σ0 A B S`, so a template survives
operand order, strength reduction and `lea` versus `add`.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- Each register `(r, e)` of `tg` whose value in `S` has `e`'s form, given `e`. -/
def relin (tg : List (Reg64 × Sym)) (S : SState) : SState :=
  tg.foldl (fun S p => match S.reg p.1 with
    | some v => if linEq v p.2 then S.setReg p.1 (some p.2) else S
    | none => S) S

theorem relin_match [Labels] {env : Env} {m : MachineData} :
    ∀ (tg : List (Reg64 × Sym)) {S : SState}, Match env S m → Match env (relin tg S) m
  | [], _, hm => hm
  | p :: tg, S, hm => by
    unfold relin
    rw [List.foldl_cons]
    refine relin_match tg ?_
    split
    · rename_i v hv
      split
      · rename_i he
        exact hm.withReg ((hm.regs p.1 v hv).trans (linEq_eval env he))
      · exact hm
    · exact hm

/-- The target cut's registers in the source's environment, by the edge's substitution. -/
def relinTg (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) : List (Reg64 × Sym) :=
  B.regs.filterMap fun p => (tsub (infer σ0 [] A B S) [] A B p.2).map (p.1, ·)

/-- **A leaf, its registers in the target's forms.** -/
def relinE (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) : SState := relin (relinTg σ0 A B S) S

theorem relinE_match [Labels] {env : Env} {m : MachineData} (σ0 : List (Nat × Sym)) (A B : Cut) {S : SState}
    (hm : Match env S m) : Match env (relinE σ0 A B S) m :=
  relin_match _ hm

/-- Ghost `j` from `B`'s register `p` (`T`, affine in `j` with coefficient `c`) and the leaf's value `v`: `X` with
`c X + T₀ = v`, `T₀` the rest of `T` rewritten by `σ`, when `c` divides the difference's form. -/
def solveOne (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (j : Nat) (p : Reg64 × Sym) : Option Sym := do
  let v ← S.reg p.1
  let T := lin p.2
  let c ← (T.ts.find? fun q => q.1 == .var j).map (·.2)
  let r ← tsub σ [] A B (ofLin ⟨T.c, T.ts.filter fun q => q.1 != .var j⟩)
  let D := (lin v).add ((lin r).scale (M - 1))
  -- residues as signed numbers: `16 j' = 16 j - 16` gives `j' = j - 1`, not `j + (2^60 - 1)`
  let neg := fun (r : Nat) => decide (M / 2 ≤ r)
  let dvd := fun (r : Nat) => if neg r then (M - r) % c == 0 else r % c == 0
  let div := fun (r : Nat) => if neg r then (M - (M - r) / c) % M else r / c
  if c != 0 && !neg c && dvd D.c && D.ts.all (fun q => dvd q.2) then
    some (ofLin ⟨div D.c, D.ts.map fun q => (q.1, div q.2)⟩)
  else none

/-- **The edge's substitution**: `σ0`, then each ghost `B` names only inside an affine form of a register (a pointer
`base + 8 i` without `i`), solved from the leaf (`solveOne`). Untrusted: the edge check decides it. -/
def solveσ (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) : List (Nat × Sym) :=
  let direct := (infer σ0 [] A B S).map (·.1)
  let cand := (B.regs.flatMap fun p => (lin p.2).ts.filterMap fun q => match q.1 with
    | .var j => if decide (18 ≤ j) && !direct.contains j then some j else none
    | _ => none).eraseDups
  σ0 ++ cand.filterMap fun j => (B.regs.findSome? (solveOne (infer σ0 [] A B S) A B S j)).map (j, ·)

end

end X86.Auto
