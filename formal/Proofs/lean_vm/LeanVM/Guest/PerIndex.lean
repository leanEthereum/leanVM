/-
  LeanVM.Guest.PerIndex

  `per_index`: one declaration per index of a range the guest's constants give, and `per_index_all`, the
  statement for every index, from them.
-/

module

public meta import Lean

/-!
# Declarations per index

A check over the guest's sizes or rates is one declaration per index, so the kernel's caches stay
small (`KernelLit.lean`), and its ranges are the guest's constants, so a new size needs no edit:

* `per_index p (i : lo, hi) … : T := e` adds `theorem p_k… : T[i := k…] := e[i := k…]` for each
  `lo ≤ k < hi` of each index, the bounds reduced to numerals. An identifier `i` becomes the numeral
  `k`, and `{i}` in an identifier's name becomes `k` (`«f__L{i}»` is `«f__L7»` at `7`); the doc
  comment is each theorem's.
* `per_index_all x p (i < n) … : T` adds `theorem x (i … : ℕ) (hi : i < n) … : T`, by a `match`
  whose arm at `k…` is `p_k…`; an index `(i : lo, n)` also takes `(hi₀ : lo ≤ i)`.
-/

public meta section

namespace LeanVM.Guest.PerIndex

open Lean Elab Command Term Meta

/-- An index and its range, `(i : lo, hi)`. -/
syntax indexRange := "(" ident " : " term ", " term ")"

/-- An index and its bound, `(i < n)`. -/
syntax indexBound := "(" ident " < " term ")"

/-- `per_index p (i : lo, hi) … : T := e`: `theorem p_k… : T[i := k…] := e[i := k…]` for every index. -/
syntax (name := perIndex) (docComment)? "per_index " ident indexRange+ " : " term " := " term : command

/-- `per_index_all x p (i < n) … : T`: `theorem x (i … : ℕ) (hi : i < n) … : T` from `per_index p`'s
theorems; `(i : lo, n)` adds `(hi₀ : lo ≤ i)`. -/
syntax (name := perIndexAll) (docComment)? "per_index_all " ident ident (atomic(indexBound) <|> indexRange)+
  " : " term : command

/-- A term's value, a numeral once reduced. -/
def natOf (t : Term) : CommandElabM Nat := liftTermElabM do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← reduce (← instantiateMVars e)
  let some n := e.rawNatLit? <|> e.nat? | throwErrorAt t "per_index: {e} does not reduce to a numeral"
  return n

/-- `stx` at the indices `sub`: an identifier of `sub` its numeral, `{i}` in a name `i`'s numeral. -/
def substitute (sub : List (Name × Nat)) (stx : Syntax) : Syntax :=
  Id.run <| stx.replaceM fun s ↦ pure <|
    if !s.isIdent then none
    else if let some k := sub.lookup s.getId then some (Syntax.mkNumLit (toString k))
    else
      let n := s.getId
      let n' := n.componentsRev.foldr (init := Name.anonymous) fun c acc ↦ match c with
        | .str _ t => acc.str (sub.foldl (fun t (i, k) ↦ t.replace s!"\{{i}}" (toString k)) t)
        | c => acc ++ c
      if n' == n then none else some (mkIdentFrom s n')

/-- The name of the declaration at the indices `ks`: `p_k₁_k₂…`. -/
def nameAt (p : Name) (ks : List Nat) : Name :=
  ks.foldl (fun n k ↦ n.appendAfter s!"_{k}") p

/-- The tuples of indices, the first slowest. -/
def tuples : List (List Nat) → List (List Nat)
  | [] => [[]]
  | r :: rs => r.flatMap fun k ↦ (tuples rs).map (k :: ·)

@[command_elab perIndex] def elabPerIndex : CommandElab := fun stx ↦ do
  let doc : Option (TSyntax ``Parser.Command.docComment) := if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let ranges ← stx[3].getArgs.toList.mapM fun r ↦ do
    return (r[1].getId, (← natOf ⟨r[3]⟩), (← natOf ⟨r[5]⟩))
  for ks in tuples (ranges.map fun (_, lo, hi) ↦ List.range' lo (hi - lo)) do
    let sub := (ranges.map (·.1)).zip ks
    let id := mkIdent (nameAt stx[2].getId ks)
    let ty : Term := ⟨substitute sub stx[5]⟩
    let e : Term := ⟨substitute sub stx[7]⟩
    elabCommand (← `($[$doc]? theorem $id : $ty := $e))

@[command_elab perIndexAll] def elabPerIndexAll : CommandElab := fun stx ↦ do
  let doc : Option (TSyntax ``Parser.Command.docComment) := if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let num (k : Nat) : Term := Syntax.mkNumLit (toString k)
  let hole : Term ← `(_)
  let h : Ident := mkIdent `h
  -- each index: its name, its hypotheses, its least value's term and value if it has one, its bound's
  let idx ← stx[4].getArgs.toList.mapM fun b ↦ do
    let i : Ident := ⟨b[1]⟩
    let hi := mkIdent (.mkSimple s!"h{i.getId}")
    let hi₀ := mkIdent (.mkSimple s!"h{i.getId}₀")
    if b.getKind == ``indexRange then
      return (i, hi, some (hi₀, (⟨b[3]⟩ : Term), ← natOf ⟨b[3]⟩), (⟨b[5]⟩ : Term), ← natOf ⟨b[5]⟩)
    else return (i, hi, none, (⟨b[3]⟩ : Term), ← natOf ⟨b[3]⟩)
  -- the indices, then their hypotheses; the match on each index and its hypotheses
  let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  let mut hyps : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  let mut discrs : Array Term := #[]
  for (i, hi, lo, n, _) in idx do
    binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($i : Nat)))
    discrs := discrs.push i
    if let some (hi₀, l, _) := lo then
      hyps := hyps.push (← `(Lean.Parser.Term.bracketedBinderF| ($hi₀ : $l ≤ $i)))
      discrs := discrs.push hi₀
    hyps := hyps.push (← `(Lean.Parser.Term.bracketedBinderF| ($hi : $i < $n)))
    discrs := discrs.push hi
  -- an index's patterns: its value's, then holes for its hypotheses (`h` at the one refuting it)
  let patsOf (lo : Bool) (v h₀ h₁ : Term) : List Term := if lo then [v, h₀, h₁] else [v, h₁]
  let others (j : Nat) (mine : List Term) : Array Term := (List.range idx.length).toArray.flatMap fun i ↦
    if i = j then mine.toArray else (patsOf (idx[i]!).2.2.1.isSome hole hole hole).toArray
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  -- an arm per tuple of indices
  for ks in tuples (idx.map fun (_, _, lo, _, n) ↦ let l := (lo.map (·.2.2)).getD 0; List.range' l (n - l)) do
    let pats := (ks.zip idx).toArray.flatMap fun (k, _, _, lo, _) ↦ (patsOf lo.isSome (num k) hole hole).toArray
    let p := mkIdent (nameAt stx[3].getId ks)
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pats,* => $p:ident))
  -- those below an index's least value, then those past its bound
  for j in List.range idx.length do
    let (_, _, lo, _, n) := idx[j]!
    if let some (_, _, l) := lo then
      for k in List.range l do
        let pats := others j [num k, h, hole]
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pats,* => absurd $h (by decide)))
    let pats := others j (patsOf lo.isSome (← `(_ + $(num n))) hole h)
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pats,* =>
      absurd $h (Nat.not_lt.mpr (Nat.le_add_left $(num n) _))))
  let x : Ident := ⟨stx[2]⟩
  let ty : Term := ⟨stx[6]⟩
  elabCommand
    (← `($[$doc]? theorem $x $(binders ++ hyps)* : $ty := match $[$discrs:term],* with $alts:matchAlt*))

end LeanVM.Guest.PerIndex

end
