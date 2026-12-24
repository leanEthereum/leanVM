module

public import Elf.X64.Sym.Cfg.Call2

/-!
# The ghosts of an edge, read off its leaf

A cut's ghosts from 18 on are free: an edge from `A` to `B` gives each of `B`'s the value the leaf `S` has for it, in
`A`'s terms (`sigmaOf`): a register `(r, .var j)` of `B` the leaf's `r`; the base ghost of a region a register of
`B` points to (`(r, .ptr k 0)`) the leaf's `r`, or `A`'s base ghost when the leaf's `r` points to the same offset of a region of `A` (else
that pointer less the offset: the region is new); a vector register's lane `.var j` the leaf's lane; a word `⟨r, o, n, .var j⟩` of `B` the leaf's write there; the base
ghost of a region only an alias `(x, r, o)` of `B` places, `x` rewritten less `o` (`A`'s base ghost plus the offsets'
difference when `A` has an alias of `x`). A ghost whose value is itself is left out. The
writes' ranges `limOf` are the leaf's writes. These only choose `σ` and `lim`; the checks (`edgeOk2`, `callOk2`)
decide them.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A ghost's binding, unless it is the ghost itself. -/
def bindG (j : Nat) (v : Sym) : List (Nat × Sym) :=
  match v with
  | .var u => if u = j then [] else [(j, v)]
  | _ => [(j, v)]

/-- The ghosts of `B`'s registers and of the regions they point to. -/
def sigmaRegs (A B : Cut) (S : SState) (skip : List Nat) : List (Nat × Sym) :=
  B.regs.flatMap fun q =>
    match q.2, S.reg q.1 with
    | .var j, some v => if 18 ≤ j ∧ !skip.contains j then bindG j v else []
    | .ptr k o, some v => match B.rs[k]? with
      | some (j, _) =>
        if 18 ≤ j ∧ !skip.contains j then
          match v with
          | .ptr k' o' => if o' = o then match A.rs[k']? with
              | some (u, _) => bindG j (.var u)
              | none => []
            else [(j, .ptr k' (o' - o))]
          | _ => if o = 0 then bindG j v else
              if 0 < o then bindG j (.bin .sub .W64 v (.lit o.toNat)) else []
        else []
      | none => []
    | _, _ => []

/-- The ghosts of `B`'s words, under the region ghosts `σ0`. -/
def sigmaWords (σ0 : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState) (skip : List Nat) :
    List (Nat × Sym) :=
  B.words.flatMap fun w =>
    match w.v with
    | .var j =>
      if 18 ≤ j ∧ !skip.contains j then
        match rmap σ0 ex A B w.r with
        | some r' => match findWrite r' w.off (S.mem ++ S.known) with
          | some (v, 0) => bindG j v
          | _ => []
        | none => []
      else []
    | _ => []

/-- The ghosts of `B`'s vector registers' lanes: a lane `.var j` the leaf's lane. -/
def sigmaVregs (B : Cut) (S : SState) (skip : List Nat) : List (Nat × Sym) :=
  B.vregs.flatMap fun q => match S.vreg q.1 with
    | some ls => (List.range q.2.length).flatMap fun k => match q.2[k]? with
      | some (Sym.var j) => if 18 ≤ j ∧ !skip.contains j then bindG j (vlaneAt ls k) else []
      | _ => []
    | none => []

/-- `v` plus `d`. -/
def offS (v : Sym) (d : Int) : Sym :=
  if d = 0 then v else if 0 < d then .bin .add .W64 v (.lit d.toNat) else .bin .sub .W64 v (.lit (-d).toNat)

/-- The base ghosts of `B`'s regions that only an alias `(x, r, o)` of `B` places, unbound by `σ`: `x` rewritten by
`σ` into `A`'s terms, less `o`; when `A` has an alias `(x, r', o')`, `A`'s region's base ghost plus `o' - o`. -/
def sigmaAliases (σ : List (Nat × Sym)) (A B : Cut) (skip : List Nat) : List (Nat × Sym) :=
  B.aliases.flatMap fun a => match B.rs[a.2.1]? with
    | some (j, _) =>
      if 18 ≤ j ∧ !skip.contains j ∧ (σ.lookup j).isNone then
        match tsub σ [] A B a.1 with
        | some v => match A.aliases.lookup v with
          | some (r', o') => match A.rs[r']? with
              | some (u, _) => bindG j (offS (.var u) (o' - a.2.2))
              | none => []
          | none => bindG j (offS v (-a.2.2))
        | none => []
      else []
    | none => []

/-- **The ghosts of an edge** from `A` to `B` at the leaf `S`, but those of `skip` (a call's results). -/
def sigmaOf (A B : Cut2) (S : SState) (skip : List Nat := []) : List (Nat × Sym) :=
  let σ0 := sigmaRegs A.toCut B.toCut S skip ++ sigmaVregs B.toCut S skip
  let σ1 := σ0 ++ sigmaWords σ0 skip A.toCut B.toCut S skip
  σ1 ++ sigmaAliases σ1 A.toCut B.toCut skip

/-- The ranges a leaf wrote. -/
def limOf (S : SState) : List (Nat × Nat × Nat) := S.mem.map fun w => (w.r, w.off, w.off + w.n)

end

end NativeRustcX64.Sym.Cfg
