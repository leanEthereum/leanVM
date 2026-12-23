module

public import ProverAsm.Bus.X64.Sort.QsK.Edges
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# A 16-byte quicksort's code, by its walks

`Code s`: a monomorph of shape `s`, its labels (`heapsort`, `median3_rec`, itself), its order `Le` with the condition
its ancestor test branches on (`anC`), and its walks from the shared cuts (`QsK.Cuts`) with their checks, which each
monomorph's module decides on its walks. The two monomorphs' walks differ in their leaves' number, order and
conditions (`(usize, usize)`'s head picks the median of three by branches); a walk is then checked leaf by leaf
(`lpOk`, `m3Ok`, `anOk`): its stop, the conditions the step needs (`condB`), the ghosts the edge gives (`σHas`) and
the edge's checks into every cut the step may take it to.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.Finish (tailOk)

@[expose] public section

/-! ## Conditions -/

/-- `x ≥ 33`. -/
def ge33 (x : Sym) : SBool := .not (.cmp .ult .W64 x (.lit 33))

/-- The limit's low 32 bits are `0`. -/
def limZ : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 22) (.var 22)) (.lit 0)

/-- The ancestor pivot is none. -/
def ancZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0)

/-- The leaf's conditions say `c` is `b`, directly or negated. -/
def condB (c : SBool) (b : Bool) (lf : Leaf) : Bool :=
  lf.conds.contains (c, b) || lf.conds.contains (.not c, !b)

/-! ## Ghosts -/

/-- The ghosts `20` to `23` an edge gives: `v`, `n`, the limit, the ancestor pivot. -/
def σHas (σ : List (Nat × Sym)) (v n l a : Sym) : Bool :=
  sv σ 20 == v && sv σ 21 == n && sv σ 22 == l && sv σ 23 == a

/-- The ghosts an edge into the loop's head gives: `σHas`, and the candidates `v[4 (n / 8)]`, `v[7 (n / 8)]` from
`v` and `n`. -/
def σLp (σ : List (Nat × Sym)) (v n l a : Sym) : Bool :=
  σHas σ v n l a && sv σ 25 == vBOf v n && sv σ 26 == vCOf v n

/-- The limit kept, as the code computes it: itself or its low 32 bits. -/
def keep22 (x : Sym) : Bool := x == .var 22 || x == .un .trunc .W32 (.var 22)

/-- The limit decremented, as the code computes it. -/
def dec22 (x : Sym) : Bool :=
  x == .bin .sub .W32 (.var 22) (.lit 1) || x == .bin .sub .W32 (.un .trunc .W32 (.var 22)) (.lit 1)

/-- A median's candidate: `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]`, whichever comparisons pick. -/
def cand : Sym → Bool
  | .ite _ a b => cand a && cand b
  | x => x == .var 20 || x == vBOf (.var 20) (.var 21) || x == vCOf (.var 20) (.var 21)

/-- The pivot's offset in `v`: a candidate less `v`. -/
def pivOff : Sym → Bool
  | .bin .sub .W64 x (.var 20) => cand x
  | _ => false

/-- An edge's ghosts after the head's choice of the pivot: `v`, `n`, the ancestor pivot kept, the limit decremented,
the pivot's offset `piv`'s. -/
def σPiv (σ : List (Nat × Sym)) (piv : Sym → Bool) : Bool :=
  sv σ 20 == .var 20 && sv σ 21 == .var 21 && dec22 (sv σ 22) && sv σ 23 == .var 23 && piv (sv σ 24)

/-- An edge into a cut with the pivot's address (ghost 29): it is `v` plus the pivot's offset. -/
def al29 (B : Cut2) (σ : List (Nat × Sym)) : Bool :=
  !(B.rs.any (·.1 == 29)) || sv σ 29 == .bin .add .W64 (sv σ 20) (sv σ 24)

/-! ## The walks' leaves -/

variable (s : Shape)

/-- An edge into `B` from `A` at the leaf `lf`: its check, the ghosts `20` to `24` `σPiv`. -/
def edgeP (A B : Cut2) (piv : Sym → Bool) (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 1 lf.S (limOf A) && σPiv (σOf B lf.S) piv && al29 B (σOf B lf.S)

/-- A leaf of the loop's head: the tail call of `heapsort` (`lH`) on `v`, `n`; the call of `median3_rec` (`lM`) on
the three runs of `n / 8` at the candidates; or, the limit not spent, the pivot a candidate, to the ancestor test
(an ancestor pivot) or a partition. -/
def lpOk (lH lM : Label) (lf : Leaf) : Bool :=
  match lf.stop with
  | .out l => l == lH && tailOk s.F (lp s).toCut lf.S (limOf (lp s)) && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some (.var 21)
  | .call l i => l == lM && i == s.iM3 && condB limZ false lf &&
      callOk2 (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] (lp s) (m3 s) 1 lf.S (limOf (lp s)) [] [] &&
      σHas (σOf (m3 s) lf.S [28]) (.var 20) (.var 21) (sv (σOf (m3 s) lf.S [28]) 22) (.var 23) &&
      keep22 (sv (σOf (m3 s) lf.S [28]) 22) &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some (vBOf (.var 20) (.var 21)) && lf.S.reg .rdx == some (vCOf (.var 20) (.var 21)) &&
      lf.S.reg .rcx == some (q8Of (.var 21))
  | .at i => condB limZ false lf &&
      ((i == s.iAn && condB ancZ false lf && edgeP (lp s) (an s) pivOff lf && edgeP (lp s) (anB s) pivOff lf) ||
        (i == s.iPl && edgeP (lp s) (pl0 s) pivOff lf && edgeP (lp s) (plA s) pivOff lf &&
          sv (σOf (pl0 s) lf.S) 24 == sv (σOf (plA s) lf.S) 24))
  | _ => false

/-- The pivot's offset after `median3_rec`: its result less `v`. -/
def m3Off (x : Sym) : Bool := x == .bin .sub .W64 (.var 28) (.var 20)

/-- A leaf after `median3_rec`: to the ancestor test (an ancestor pivot) or a partition. -/
def m3Ok (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
      (i == s.iAn && condB ancZ false lf && edgeP (m3 s) (an s) m3Off lf && edgeP (m3 s) (anB s) m3Off lf) ||
        (i == s.iPl && edgeP (m3 s) (pl0 s) m3Off lf && edgeP (m3 s) (pl1 s) m3Off lf &&
          edgeP (m3 s) (plA s) m3Off lf)
  | _ => false

/-- The ghosts kept. -/
def same24 (x : Sym) : Bool := x == .var 24

/-- An edge from the ancestor test, its ghosts kept. -/
def edgeK (A B : Cut2) (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 1 lf.S (limOf A) &&
    (sv (σOf B lf.S) 20 == .var 20 && sv (σOf B lf.S) 21 == .var 21 && sv (σOf B lf.S) 22 == .var 22 &&
      sv (σOf B lf.S) 23 == .var 23 && sv (σOf B lf.S) 24 == .var 24) && al29 B (σOf B lf.S)

/-- A leaf of the ancestor test `A` (`an`, `anB`), its condition `anC`: the pivot at most the ancestor pivot, to the
equal partition; else to the partition. -/
def anOk (A : Cut2) (anC : SBool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
      (i == s.iPe && condB anC true lf && edgeK A (pe0 s) lf && edgeK A (pe1 s) lf && edgeK A (peA s) lf) ||
        (i == s.iPl && condB anC false lf && edgeK A (pl0 s) lf && edgeK A (pl1 s) lf && edgeK A (plA s) lf)
  | _ => false

/-- **A monomorph of the 16-byte quicksort** of shape `s`: its code, jump table and labels; its order on pairs of
`usize`s, as the ancestor test computes it; and its walks with their checks. -/
structure Code (s : Shape) where
  code : List Directive
  jt : List (Nat × Nat)
  /-- `heapsort`'s, `median3_rec`'s and its own label. -/
  lH : Label
  lM : Label
  lQ : Label
  /-- The order, a total preorder. -/
  Le : Nat × Nat → Nat × Nat → Prop
  le_trans : ∀ a b c, Le a b → Le b c → Le a c
  le_total : ∀ a b, Le a b ∨ Le b a
  /-- The ancestor test's condition: the pivot (region 1) at most the ancestor pivot (region 2). -/
  anC : SBool
  hanC : ∀ [Kraken.Labels] (E : Env), anC.eval E = true ↔
    Le ((E.load 1 0 8).toNat, (E.load 1 8 8).toNat) ((E.load 2 0 8).toNat, (E.load 2 8 8).toNat)
  /-- The entry: from `33` elements to the loop's head, else to the small sort. -/
  wE : ∃ S0 S1, run code jt (cuts s) (entry s).i (entry s).S =
      some [⟨[(ge33 (.var 4), true)], S0, .at s.iLp⟩, ⟨[(ge33 (.var 4), false)], S1, .at s.iSs⟩] ∧
    edgeOk2 (σOf (lp s) S0) (entry s) (lp s) 1 S0 (limOf (entry s)) = true ∧
    σLp (σOf (lp s) S0) (.var 5) (.var 4) (.un .trunc .W32 (.var 2)) (.var 3) = true ∧
    edgeOk2 (σOf (ss s) S1) (entry s) (ss s) 1 S1 (limOf (entry s)) = true ∧
    sv (σOf (ss s) S1) 20 = .var 5 ∧ sv (σOf (ss s) S1) 21 = .var 4
  /-- The loop's head. -/
  wLp : ∃ lv, run code jt (cuts s) (lp s).i (lp s).S = some lv ∧ lv.all (lpOk s lH lM) = true
  /-- After `median3_rec`. -/
  wM3 : ∃ lv, run code jt (cuts s) (m3 s).i (m3 s).S = some lv ∧ lv.all (m3Ok s) = true
  /-- The ancestor test. -/
  wAn : ∃ lv, run code jt (cuts s) (an s).i (an s).S = some lv ∧ lv.all (anOk s (an s) anC) = true
  wAnB : ∃ lv, run code jt (cuts s) (anB s).i (anB s).S = some lv ∧ lv.all (anOk s (anB s) anC) = true

end

end ProverAsm.Bus.X64.Sort.QsK
