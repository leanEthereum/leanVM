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

/-- The target cut's registers in the source's environment, by the edge's substitution `σ`. -/
def relinTg (σ : List (Nat × Sym)) (A B : Cut) : List (Reg64 × Sym) :=
  B.regs.filterMap fun p => (tsub σ [] A B p.2).map (p.1, ·)

/-- A write at `(r, off)` of `tg` whose value has the target's form, given the target's term. -/
def relinW1 (tg : List (Nat × Nat × Sym)) (w : Write) : Write :=
  match tg.find? (fun q => q.1 == w.r && q.2.1 == w.off) with
  | some q => if linEq w.v q.2.2 then { w with v := q.2.2 } else w
  | none => w

/-- Each write of `S` whose value has the form of the target word `tg` names at its place, given that term (`addq
$8, 8(%rsp)` leaves `8 + q`, the template names `q + 8`). -/
def relinW (tg : List (Nat × Nat × Sym)) (S : SState) : SState := { S with mem := S.mem.map (relinW1 tg) }

theorem relinW1_shape (tg : List (Nat × Nat × Sym)) (w : Write) :
    (relinW1 tg w).r = w.r ∧ (relinW1 tg w).off = w.off ∧ (relinW1 tg w).n = w.n := by
  unfold relinW1
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem relinW1_eval [Labels] (env : Env) (tg : List (Nat × Nat × Sym)) (w : Write) :
    (relinW1 tg w).v.eval env = w.v.eval env := by
  unfold relinW1
  split
  · split
    · rename_i h
      exact (linEq_eval env h).symm
    · rfl
  · rfl

theorem findWrite_relinW [Labels] (env : Env) (tg : List (Nat × Nat × Sym)) (r i : Nat) :
    ∀ ws : List Write, (findWrite r i (ws.map (relinW1 tg))).map (fun p => byteOf (p.1.eval env) p.2) =
      (findWrite r i ws).map (fun p => byteOf (p.1.eval env) p.2)
  | [] => rfl
  | w :: ws => by
    obtain ⟨h1, h2, h3⟩ := relinW1_shape tg w
    simp only [List.map_cons, findWrite, h1, h2, h3]
    split
    · simp only [Option.map_some, relinW1_eval]
    · exact findWrite_relinW env tg r i ws

theorem relinW_match [Labels] {env : Env} {m : MachineData} (tg : List (Nat × Nat × Sym)) {S : SState}
    (hm : Match env S m) : Match env (relinW tg S) m where
  regs := hm.regs
  flags := hm.flags
  regions := hm.regions
  mem r b n hb i hi := by
    rw [hm.mem r b n hb i hi]
    unfold memByte
    have := findWrite_relinW env tg r i S.mem
    show _ = match findWrite r i (S.mem.map (relinW1 tg)) with
      | some (v, t) => some (byteOf (v.eval env) t)
      | none => env.mem0.get? (b + BitVec.ofNat 64 i)
    cases h1 : findWrite r i S.mem <;> cases h2 : findWrite r i (S.mem.map (relinW1 tg)) <;>
      rw [h1, h2] at this <;> simp_all
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside
  vregs := hm.vregs
  aligned := hm.aligned
  df := hm.df
  known := hm.known

/-- The target cut's words in the source's environment, by the edge's substitution `σ`: `(region, offset, term)`. -/
def relinTgW (σ : List (Nat × Sym)) (A B : Cut) : List (Nat × Nat × Sym) :=
  B.words.filterMap fun w => match rmap σ [] A B w.r, tsub σ [] A B w.v with
    | some r', some t => some (r', w.off, t)
    | _, _ => none

/-- **A leaf, its registers and words in the target's forms.** -/
def relinE (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) : SState :=
  let σ := infer σ0 [] A B S
  relinW (relinTgW σ A B) (relin (relinTg σ A B) S)

/-- The inference's view of a leaf: `relinE`, or its registers only (`w = false`: the templates of skeletons written
before words were compared modulo affine forms). -/
def relinEI (w : Bool) (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) : SState :=
  if w then relinE σ0 A B S else relin (relinTg (infer σ0 [] A B S) A B) S

theorem relinE_match [Labels] {env : Env} {m : MachineData} (σ0 : List (Nat × Sym)) (A B : Cut) {S : SState}
    (hm : Match env S m) : Match env (relinE σ0 A B S) m :=
  relinW_match _ (relin_match _ hm)

/-- `X` with `c X + T₀ = v` for a target term `T` affine in ghost `j` with coefficient `c`, `T₀` the rest of `T`
rewritten by `σ`, when `c` divides the difference's form. -/
def solveLin (σ : List (Nat × Sym)) (A B : Cut) (j : Nat) (T : Sym) (v : Sym) : Option Sym := do
  let T := lin T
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

/-- Ghost `j` from `B`'s register `p` (its term affine in `j`) and the leaf's value. -/
def solveOne (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (j : Nat) (p : Reg64 × Sym) : Option Sym := do
  let v ← S.reg p.1
  solveLin σ A B j p.2 v

/-- Ghost `j` from `B`'s frame or region word `w` (its term affine in `j`: a counter kept decremented, `rounds - 1`)
and the leaf's bytes there, one write whole. -/
def solveOneW (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (j : Nat) (w : Write) : Option Sym := do
  let r' ← rmap σ [] A B w.r
  let ws := S.mem ++ S.known
  let (v, i) ← findWrite r' w.off ws
  if i == 0 && (List.range w.n).all (fun t => findWrite r' (w.off + t) ws == some (v, t)) then
    solveLin σ A B j w.v v else none

/-- The ghosts from 18 on a term names, outside `direct`. -/
def ghostsAff (direct : List Nat) (t : Sym) : List Nat := (lin t).ts.filterMap fun q => match q.1 with
  | .var j => if decide (18 ≤ j) && !direct.contains j then some j else none
  | _ => none

/-- **The edge's substitution**: `σ0`, then each ghost `B` names only inside an affine form of a register or a word (a
pointer `base + 8 i` without `i`; with `words`, a counter kept as `n - 1`), solved from the leaf (`solveOne`,
`solveOneW`).
Untrusted: the edge check decides it. -/
def solveσ (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) (words : Bool := false) : List (Nat × Sym) :=
  let σ := infer σ0 [] A B S
  let direct := σ.map (·.1)
  let cand :=
    (B.regs.flatMap (fun p => ghostsAff direct p.2) ++ if words then B.words.flatMap fun w => ghostsAff direct w.v
      else []).eraseDups
  σ0 ++ cand.filterMap fun j => ((B.regs.findSome? (solveOne σ A B S j)).orElse fun _ =>
    B.words.findSome? (solveOneW σ A B S j)).map (j, ·)

end

end X86.Auto
