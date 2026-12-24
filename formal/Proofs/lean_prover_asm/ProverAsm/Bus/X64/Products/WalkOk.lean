module

public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Walk

/-!
# `gkr::prove_products_with`: the check of a walk's leaves

A walk from a cut `A` ends at cuts of `Bs`, at calls that return to a cut of `Bs`, or at the calls
of stop entries (`stops`, each walked to its stop entry apart, `stop_call`). `walkOk callee stops A
Bs` checks every leaf: at a cut, `edgeOk2` under the ghosts the leaf gives (`σOf`), the regions it
inherits (`pOf`), its writes' ranges (`limOf`); at a call returning to `i`, `callOk2` with the
callee's results and ranges `callee i` (`Callee`); else at a stop of `stops`. `walkOk_edge` and
`walkOk_call` give a leaf's check for `At2.next` and `At2.call`.

`σOf` is a search, not a trusted part: a wrong `σ` fails the check. It reads the target's registers
and words that are a ghost off the leaf's values, the bases of the regions that a pointer register
or an alias of the target places, and a region's base ghost that is a region of `A`, three times
over (a region's base may come from a word's ghost).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `σ` with the ghost `j` the value `s`, unless `σ` has `j` or `s` is `j` itself. -/
def setσ (σ : List (Nat × Sym)) (j : Nat) (s : Sym) : List (Nat × Sym) :=
  if s == .var j || (σ.lookup j).isSome then σ else (j, s) :: σ

/-- `s` with its ghosts by `σ` (`none` if it reads memory). -/
def substσ (σ : List (Nat × Sym)) : Sym → Option Sym
  | .lit n => some (.lit n)
  | .var j => some (sv σ j)
  | .label l => some (.label l)
  | .bin op w a b => match substσ σ a, substσ σ b with
    | some a', some b' => some (.bin op w a' b')
    | _, _ => none
  | .un op w a => (substσ σ a).map (.un op w)
  | _ => none

/-- The ghosts of an edge from `A` to `B`, off the leaf `S`, but the ghosts `ex` (a call's
results): `B`'s registers and words that are a ghost, its pointer registers' (but RSP, which a
call's leaf holds 8 below) and its aliases' regions, and a region's base ghost that is a region of `A`. -/
def σOf (ex : List Nat) (A B : Cut2) (S : SState) : List (Nat × Sym) := Id.run do
  let mut σ : List (Nat × Sym) := []
  for _ in [0, 1, 2] do
    for (r, v) in B.regs do
      match v, S.reg r with
      | .var j, some s => unless ex.contains j do σ := setσ σ j s
      | _, _ => pure ()
    for w in B.words do
      match w.v, rmap σ ex A.toCut B.toCut w.r with
      | .var j, some r' => match findWrite r' w.off (S.mem ++ S.known) with
        | some (s, 0) => unless ex.contains j do σ := setσ σ j s
        | _ => pure ()
      | _, _ => pure ()
    for (r, v) in B.regs do
      match v, S.reg r with
      | .ptr k o, some s =>
        if r == .rsp then continue
        match regOk σ ex A.toCut B.toCut S (r, .ptr k o), B.rs[k]? with
        | false, some (u, _) =>
          σ := (u, if o = 0 then s else .bin .sub .W64 s (.lit o.toNat)) :: σ.filter (·.1 != u)
        | _, _ => pure ()
      | _, _ => pure ()
    for (a, k, o) in B.aliases do
      match B.rs[k]?, substσ σ a with
      | some (u, _), some s =>
        if (σ.lookup u).isNone && (findVar u A.rs).isNone then
          σ := (u, if o = 0 then s else .bin .add .W64 s (.lit ((-o) % 2 ^ 64).toNat)) :: σ
      | _, _ => pure ()
    for q in B.rs do
      match σ.lookup q.1 with
      | some s => match S.toPtr s with
        | some (r', 0) => match A.rs[r']? with
          | some (u, _) => σ := (q.1, .var u) :: σ.filter (·.1 != q.1)
          | none => pure ()
        | _ => pure ()
      | none => pure ()
  return σ

/-- The regions `B` inherits under `σ`: its first that map to one of `A`'s. -/
def pOf (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) : Nat :=
  ((List.range B.rs.length).takeWhile fun r => (rmap σ ex A.toCut B.toCut r).isSome).length

/-- The leaf's writes' ranges: per region it writes, from its lowest write to its highest. -/
def limOf (S : SState) : List (Nat × Nat × Nat) :=
  (S.mem.map (·.r)).eraseDups.map fun r =>
    let ws := S.mem.filter (·.r == r)
    (r, (ws.map (·.off)).foldl min (ws.headD ⟨0, 0, 0, .lit 0⟩).off, (ws.map fun w => w.off + w.n).foldl max 0)

/-- A callee's results (registers, words of `A`'s regions) and the ranges of `A` it writes. -/
structure Callee where
  res : List (Reg64 × Nat) := []
  resM : List (Nat × Nat × Nat) := []
  clim : List (Nat × Nat × Nat) := []

/-- The edge from `A` to `B` of the leaf `S`. -/
def edgeE (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (σOf [] A B S) A B (pOf (σOf [] A B S) [] A B) S (limOf S)

/-- The call's edge from `A` to `B` of the leaf `S`, the callee `c`. -/
def callE (c : Callee) (A B : Cut2) (S : SState) : Bool :=
  let ex := exOf c.res c.resM
  callOk2 (σOf ex A B S) c.res c.resM A B (pOf (σOf ex A B S) ex A B) S (limOf S) c.clim []

/-- A leaf from `A`: at a cut of `Bs`, its edge; at a call returning to a cut of `Bs`, the call's
edge; at a stop of `stops`. -/
def leafOk (callee : Nat → Callee) (stops : List Nat) (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => edgeE A B l.S
    | none => stops.contains n
  | .call _ n => match Bs.find? (·.i == n) with
    | some B => callE (callee n) A B l.S
    | none => false
  | _ => false

/-- A walk from `A` whose every leaf is `leafOk`. -/
def walkOk (callee : Nat → Callee) (stops : List Nat) (A : Cut2) (Bs : List Cut2) :
    Option (List Leaf) → Bool
  | some lv => lv.all (leafOk callee stops A Bs)
  | none => false

variable {callee : Nat → Callee} {stops : List Nat} {A : Cut2} {Bs : List Cut2} {lv : List Leaf}
  {l : Leaf} {n : Nat} {B : Cut2}

/-- **A leaf's edge**: a leaf of a `walkOk` walk at a cut `B` of `Bs`. -/
theorem walkOk_edge (h : walkOk callee stops A Bs (some lv) = true) (hl : l ∈ lv)
    (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = some B) :
    edgeOk2 (σOf [] A B l.S) A B (pOf (σOf [] A B l.S) [] A B) l.S (limOf l.S) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, hs, hB] at h'
  exact h'

/-- **A call leaf's edge**: a leaf of a `walkOk` walk at a call returning to a cut `B` of `Bs`. -/
theorem walkOk_call {lb : Label} (h : walkOk callee stops A Bs (some lv) = true) (hl : l ∈ lv)
    (hs : l.stop = .call lb n) (hB : Bs.find? (·.i == n) = some B) :
    callE (callee n) A B l.S = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, hs, hB] at h'
  exact h'

/-- **A leaf at no cut of `Bs`** is at a stop of `stops`. -/
theorem walkOk_stop (h : walkOk callee stops A Bs (some lv) = true) (hl : l ∈ lv)
    (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = none) : n ∈ stops := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, hs, hB] at h'
  exact List.contains_iff_mem.mp h'

end

end ProverAsm.Bus.X64.Products
