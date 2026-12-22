module

public import ProverAsm.Bus.X64.Products.BL.Cuts
public import ProverAsm.Bus.X64.Products.R.Cuts

/-!
# `BL`'s edges: the check of a walk's leaves

A walk from a cut of tree `t` ends at a cut of `cuts t`, at the next tree's head (`next t`: `hd 1`,
`hd 2`, then `R`'s `rt`), at a call, or at one of the stops a cut's facts refute (`refuted`: 403,
a fourth group of sixteen headers, `D ≥ 64`; 536, a capacity of `2^64 - 1`). `walkOk A Bs`
checks every leaf at a cut of `Bs`: `edgeOk2` under the ghosts the leaf gives (`σOf`), the
regions it inherits (`pOf`), its writes' ranges (`limOf`). `walkOk_edge` gives a leaf's `edgeOk2`
for `At2.next`.

`σOf` is a search, not a trusted part: a wrong `σ` fails `edgeOk2`. It reads the target's
registers and words that are a ghost off the leaf's values, then the regions' bases, three times
over (a region's base may come from a word's ghost).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `σ` with the ghost `j` the value `s`, unless `σ` has `j` or `s` is `j` itself. -/
def setσ (σ : List (Nat × Sym)) (j : Nat) (s : Sym) : List (Nat × Sym) :=
  if s == .var j || (σ.lookup j).isSome then σ else (j, s) :: σ

/-- The ghosts of an edge from `A` to `B`, off the leaf `S`: `B`'s registers and words that are
a ghost, its pointer registers' regions, and a region's base ghost that is a region of `A`. -/
def σOf (A B : Cut2) (S : SState) : List (Nat × Sym) := Id.run do
  let mut σ : List (Nat × Sym) := []
  for _ in [0, 1, 2] do
    for (r, v) in B.regs do
      match v, S.reg r with
      | .var j, some s => σ := setσ σ j s
      | _, _ => pure ()
    for w in B.words do
      match w.v, rmap σ [] A.toCut B.toCut w.r with
      | .var j, some r' => match findWrite r' w.off (S.mem ++ S.known) with
        | some (s, 0) => σ := setσ σ j s
        | _ => pure ()
      | _, _ => pure ()
    for (r, v) in B.regs do
      match v, S.reg r with
      | .ptr k o, some s =>
        match regOk σ [] A.toCut B.toCut S (r, .ptr k o), B.rs[k]? with
        | false, some (u, _) =>
          σ := (u, if o = 0 then s else .bin .sub .W64 s (.lit o.toNat)) :: σ.filter (·.1 != u)
        | _, _ => pure ()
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
def pOf (σ : List (Nat × Sym)) (A B : Cut2) : Nat :=
  ((List.range B.rs.length).takeWhile fun r => (rmap σ [] A.toCut B.toCut r).isSome).length

/-- The leaf's writes' ranges: per region it writes, from its lowest write to its highest. -/
def limOf (S : SState) : List (Nat × Nat × Nat) :=
  (S.mem.map (·.r)).eraseDups.map fun r =>
    let ws := S.mem.filter (·.r == r)
    (r, (ws.map (·.off)).foldl min (ws.headD ⟨0, 0, 0, .lit 0⟩).off, (ws.map fun w => w.off + w.n).foldl max 0)

/-- The edge from `A` to `B` of the leaf `S`. -/
def edgeE (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (σOf A B S) A B (pOf (σOf A B S) A B) S (limOf S)

/-- The head after tree `t`: tree `t + 1`'s, or `R`'s `rt` after tree 2. -/
def next (t : Nat) : Cut2 := if t < 2 then hd (t + 1) else rt

/-- The cuts a walk of tree `t` ends at. -/
def tgts (t : Nat) : List Cut2 := cuts t ++ [next t]

/-- The stops a cut's facts refute: 403 (`D ≥ 64`), 536 (a capacity of `2^64 - 1`). -/
def refuted : List Nat := [403, 536]

/-- A leaf from `A`: at a cut of `Bs`, its edge; else at a refuted stop, or not at a cut. -/
def leafOk (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => edgeE A B l.S
    | none => refuted.contains n
  | _ => true

/-- A walk from `A` whose every leaf is `leafOk`. -/
def walkOk (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all (leafOk A Bs)
  | none => false

/-- **A leaf's edge**: a leaf of a `walkOk` walk at a cut `B` of `Bs`. -/
theorem walkOk_edge {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : walkOk A Bs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) {n : Nat} (hs : l.stop = .at n) {B : Cut2}
    (hB : Bs.find? (·.i == n) = some B) :
    edgeOk2 (σOf A B l.S) A B (pOf (σOf A B l.S) A B) l.S (limOf l.S) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, hs, hB] at h'
  exact h'

/-- **A leaf at no cut of `Bs`** is at a refuted stop. -/
theorem walkOk_refuted {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : walkOk A Bs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = none) :
    n ∈ refuted := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, hs, hB] at h'
  exact List.contains_iff_mem.mp h'

/-! ## The refuted stops -/

/-- `D`'s bits `112` are `48`: the walk from `c389` reaches 403 when this is false. -/
def d112eq : SBool := .cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 26)) (.lit 112)) (.lit 48)

/-- The `fours`' capacity (ghost 93) is `2^64 - 1`: the walk from `c505` reaches 536 when this is
true. -/
def capMax : SBool := .cmp .eq .W64 (.var 93) (.lit 18446744073709551615)

section
variable [Kraken.Labels]

/-- A leaf's first condition holds. -/
theorem condsOk_head {env : Env} {cs : List (SBool × Bool)} {c : SBool × Bool} (h : cs.head? = some c)
    (hc : CondsOk env cs) : c.1.eval env = c.2 := by
  cases cs with
  | nil => cases h
  | cons c' cs => cases h; exact hc.1

/-- **403 is refuted**: with `48 ≤ D < 64`, `D`'s bits `112` are `48`. -/
theorem stop403 {env : Env} {l : Leaf} (h : l.conds.head? = some (d112eq, false)) (hc : CondsOk env l.conds)
    (h48 : 48 ≤ (env.vars 26).toNat) (h64 : (env.vars 26).toNat < 64) : False := by
  have h1 := condsOk_head h hc
  obtain ⟨n, hn, hD⟩ : ∃ n, n = (env.vars 26).toNat ∧ env.vars 26 = BitVec.ofNat 64 n :=
    ⟨_, rfl, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  rw [← hn] at h48 h64
  simp only [d112eq, SBool.eval, Sym.eval, hD] at h1
  revert h1
  interval_cases n <;> decide

/-- **536 is refuted**: a capacity below `2^63` is not `2^64 - 1`. -/
theorem stop536 {env : Env} {l : Leaf} (h : l.conds.head? = some (capMax, true)) (hc : CondsOk env l.conds)
    (hcap : (env.vars 93).toNat < 2 ^ 63) : False := by
  have h1 := condsOk_head h hc
  have h2 : env.vars 93 = BitVec.ofNat 64 18446744073709551615 := by
    simp only [capMax, SBool.eval, Sym.eval, CmpOp.apply, low, beq_iff_eq, Width.bits, BitVec.setWidth_eq] at h1
    exact h1
  rw [h2] at hcap
  exact absurd hcap (by decide)

end

end

end ProverAsm.Bus.X64.Products.BL
