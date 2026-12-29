module

public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Layout.FillJob.Block.Ghosts

/-!
# The fills' block closures: an edge's ghosts

The ghosts of an edge from cut `A` to cut `B` at a leaf state (`mkσ`): a register's ghost the leaf's value, a word's
ghost the value the leaf wrote there, a new region's base its alias's key (`absLd`). `B` takes `A`'s regions up to
`pOf cap A B`, `cap B` at most (a piece's regions new at each edge, a load's or a row's, come later). `alNew σ B`:
`B`'s new regions' keys are the ghosts the edge gives their bases.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The ghosts an edge gives -/

/-- `A`'s index of the region whose base ghost is `B`'s region `r`'s. -/
def regIdxOf (A B : Cut2) (r : Nat) : Option Nat := (B.rs[r]?).bind fun q => findVar q.1 A.rs

/-- The regions `B` takes from `A`: its first, as long as `A` has them, `cap B` at most (the regions new at each
edge into `B`, a load's or a row's, though their base ghosts are the same, come later). -/
def pOf (cap : Cut2 → Nat) (A B : Cut2) : Nat :=
  min (cap B) ((List.range B.rs.length).takeWhile fun r => (regIdxOf A B r).isSome).length

/-- `e` with the ghosts `σ` gives in place of theirs. -/
def subst (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .loadx r o i n => .loadx r o (subst σ i) n
  | .bin op w a b => .bin op w (subst σ a) (subst σ b)
  | .un op w a => .un op w (subst σ a)
  | e => e

/-- `B`'s alias key `e` with each load of a region from `p` on, new at the edge, as a load at its address from the
frame's base (region 0, ghost 17): `A` has no such region, or another (at a row's head, the previous row's). -/
def absLd (B : Cut2) (p : Nat) : Sym → Sym
  | .load r o n => if p ≤ r then
      match B.rs[r]? with
      | some (v, _) => .loadx 0 o (.bin .sub .W64 (.var v) (.var 17)) n
      | none => .load r o n
    else .load r o n
  | .bin op w a b => .bin op w (absLd B p a) (absLd B p b)
  | .un op w a => .un op w (absLd B p a)
  | e => e

/-- **The ghosts of an edge from `A` to `B`** at the leaf state `S` (`ex` a call's results): a register's ghost the
leaf's value, a word's ghost the value the leaf wrote there, a new region's base its alias's key (`absLd`). -/
def mkσ (cap : Cut2 → Nat) (ex : List Nat) (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  let σ1 := B.regs.foldl (fun σ q => match q.2 with
    | .var j => if 18 ≤ j ∧ j ∉ ex ∧ (σ.lookup j).isNone then
        (match S.reg q.1 with | some v => σ ++ [(j, v)] | none => σ) else σ
    | _ => σ) []
  let σ2 := B.words.foldl (fun σ w => match w.v with
    | .var j => if 18 ≤ j ∧ (σ.lookup j).isNone then
        match regIdxOf A B w.r with
        | some r' => match findWrite r' w.off (S.mem ++ S.known) with
          | some (v, 0) => σ ++ [(j, v)]
          | _ => σ
        | none => σ
      else σ
    | _ => σ) σ1
  (List.range B.rs.length).foldl (fun σ r => if pOf cap A B ≤ r then
      match B.rs[r]?, B.aliases.find? (·.2.1 == r) with
      | some (v, _), some (key, _, _) => σ ++ [(v, subst σ (absLd B (pOf cap A B) key))]
      | _, _ => σ
    else σ) σ2

/-- Ghost `q.1` after the edge is ghost `q.2` before. -/
def ren (R : List (Nat × Nat)) : List (Nat × Sym) := R.map fun q => (q.1, .var q.2)

/-- A key of only ghosts and literals. -/
def varsOnly : Sym → Bool
  | .var _ => true
  | .lit _ => true
  | .bin _ _ a b => varsOnly a && varsOnly b
  | .un _ _ a => varsOnly a
  | _ => false

/-- `B`'s new regions' keys (from region 13 on) are the ghosts the edge gives their bases. -/
def alNew (σ : List (Nat × Sym)) (B : Cut2) : Bool :=
  B.aliases.all fun q => decide (q.2.1 < 13) || (q.2.2 == 0 && varsOnly q.1 &&
    match B.rs[q.2.1]? with
    | some (v, _) => sv σ v == subst σ q.1
    | none => false)

theorem gOf_of_sv [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {x : Nat} {e : Sym} (h : sv σ x = e) :
    gOf σ env x = e.eval env := by
  unfold gOf
  rw [h]

end

end ProverAsm.Layout.FillJob.Block
