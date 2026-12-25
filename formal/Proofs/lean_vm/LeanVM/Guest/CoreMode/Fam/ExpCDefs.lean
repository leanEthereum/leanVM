/-
  LeanVM.Guest.CoreMode.Fam.ExpCDefs

  Values a body pins to powers of `g` on every returning path, read off its code, and the parameters
  whose exponent bounds every call site carries down.
-/

module

public import LeanVM.Guest.CoreMode.Fam.FamDefs

/-!
# Exponents a body pins, carried down

`valExpB body v lo hi`: on every returning path, `v` is `g^e`, `lo ≤ e < hi`: a `const` of the
body's spine (`constExpS`), or a copy of such a constant on the spine of every arm of a top-level
`match` before any statement that may return (`armExpB`, the values a `match` binds per arm, as
`open_stacked`'s `level_rate`). `valExpRB`: `valExpB`, or a value the spine range checks against
such a constant (`rcExpS`, as `level_queries`' count of iterations), or a product of the spine
(`mulExpS`): of such a value and a constant `g^c` of the spine (`mulRcExpS`, as `pcs_level`'s count
of squeezes, at least `g^2`), or of two values it touches through (`mulTouchExpS`, as `main`'s
counts of slots).
`carryExpB L fn`: every call site of `fn` passes each listed callee `(callee, parameter, lo, hi)` an
argument `fn` pins so (`valExpRB`), or a parameter of its own whose bound it carries so
(`paramExpB`) (`Fam/ResExpC.lean`: every honest instance of the callee then has its parameter's word
`g^e`, `lo ≤ e < hi`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **A spine pins `v` to a constant `g^e`, `lo ≤ e < hi`**: a `const` atom of `v`. -/
noncomputable def constExpS (v : V) (lo hi : ℕ) (sp : List Ev) : Bool :=
  sp.any fun
    | .atom (.const d w) => Res.veq d v && (Res.powOf1 w).any fun e ↦ Nat.ble lo e && Nat.blt e hi
    | _ => false

/-- **A spine pins `v` by a copy** of a constant it pins so (`constExpS`). -/
noncomputable def copyExpS (v : V) (lo hi : ℕ) (sp : List Ev) : Bool :=
  sp.any fun
    | .atom (.copy d s) => Res.veq d v && constExpS s lo hi sp
    | _ => false

/-- **`v` copied from a constant `g^e`, `lo ≤ e < hi`, on the spine of every arm of a top-level
`match`**, before any statement that may return. -/
noncomputable def armExpB (v : V) (lo hi : ℕ) : List Stmt → Bool
  | [] => false
  | s :: ss => (match s with
      | .match_ _ (a :: as) => (a :: as).all fun b ↦ copyExpS v lo hi (spineE b)
      | _ => false) || (Bridge.noRet [s] && armExpB v lo hi ss)

/-- **`v` is `g^e`, `lo ≤ e < hi`, on every returning path of `body`**: a constant of its spine, or
`armExpB`. -/
noncomputable def valExpB (body : List Stmt) (v : V) (lo hi : ℕ) : Bool :=
  constExpS v lo hi (spineE body) || armExpB v lo hi body

/-- **A spine pins `v` by a range check**: a `rangeCheck` of `v` against a value a `const` atom of
the spine sets to `g^e`, `e < hi`, with no lower bound asked. -/
noncomputable def rcExpS (v : V) (lo hi : ℕ) (sp : List Ev) : Bool :=
  Nat.beq lo 0 && sp.any fun
    | .atom (.rangeCheck x _ _ _ k) => Res.veq x v && sp.any fun
      | .atom (.const d w) => Res.veq d k && (Res.powOf w).any fun e ↦
          Nat.blt e hi && Nat.ble e 8589934591
      | _ => false
    | _ => false

/-- **A spine pins `v` by the product of a constant and a range-checked value**: `v` is the
product, in either order, of a constant `g^c` of the spine, `lo ≤ c`, and a value the spine range
checks below `g^(hi - c)` (`rcExpS`), so `v` is `g^e`, `c ≤ e < hi`. -/
noncomputable def mulRcExpS (v : V) (lo hi : ℕ) (sp : List Ev) : Bool :=
  sp.any fun
    | .atom (.mul d a b) => Res.veq d v && sp.any fun
      | .atom (.const k w) =>
          (Res.veq k b && (Res.powOf1 w).any fun c ↦
              Nat.ble lo c && rcExpS a 0 (Nat.sub hi c) sp) ||
            (Res.veq k a && (Res.powOf1 w).any fun c ↦ Nat.ble lo c && rcExpS b 0 (Nat.sub hi c) sp)
      | _ => false
    | _ => false

/-- A spine touches through `v`: an address of the memory. -/
def touchedS (v : V) (sp : List Ev) : Bool := sp.any fun
  | .atom (.touch _ p) => Res.veq p v
  | _ => false

/-- **A spine pins `v` by a product of two values it touches through**, `2^33 ≤ hi`, with no lower
bound asked. -/
def mulTouchExpS (v : V) (lo hi : ℕ) (sp : List Ev) : Bool :=
  Nat.beq lo 0 && Nat.ble 8589934592 hi && sp.any fun
    | .atom (.mul d a b) => Res.veq d v && touchedS a sp && touchedS b sp
    | _ => false

/-- **A spine pins `v` by a product**: `mulRcExpS` or `mulTouchExpS`. -/
noncomputable def mulExpS (v : V) (lo hi : ℕ) (sp : List Ev) : Bool :=
  mulRcExpS v lo hi sp || mulTouchExpS v lo hi sp

/-- **`v` is `g^e`, `lo ≤ e < hi`, on every returning path of `body`**, on a memory of at most
`2^32` words: `valExpB`, or a range check of its spine (`rcExpS`), or a product of its spine
(`mulExpS`). -/
noncomputable def valExpRB (body : List Stmt) (v : V) (lo hi : ℕ) : Bool :=
  valExpB body v lo hi || rcExpS v lo hi (spineE body) || mulExpS v lo hi (spineE body)

/-- **`v` is a parameter of `fn` whose own carried bound** `(fn, parameter, lo', hi')` of `L` is
within `lo, hi`. -/
def paramExpB (L : List (FnId × ℕ × ℕ × ℕ)) (fn : Fn) (v : V) (lo hi : ℕ) : Bool :=
  L.any fun c ↦ c.1 == fn.id && decide (fn.params[c.2.1]? = some v) && Nat.ble lo c.2.2.1 &&
      Nat.ble c.2.2.2 hi

/-- **Every call site of `fn` carries the listed parameters' bounds**: for each
`(callee, parameter, lo, hi)` of `L`, a call of the callee passes at that parameter a value `fn`
pins to `g^e`, `lo ≤ e < hi` (`valExpRB`), or a parameter of `fn` whose own bound `L` carries within
them (`paramExpB`). -/
noncomputable def carryExpB (L : List (FnId × ℕ × ℕ × ℕ)) (fn : Fn) : Bool :=
  Res.sitesB (fun f args _ ↦ L.all fun c ↦ c.1 != f || match args[c.2.1]? with
    | some a => valExpRB fn.body a c.2.2.1 c.2.2.2 || paramExpB L fn a c.2.2.1 c.2.2.2
    | none => false) fn.body

end

end LeanVM.Guest.CoreMode
