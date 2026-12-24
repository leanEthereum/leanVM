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

/-! ## The partition's leaves -/

/-- A sum of ghosts. -/
def gs : Sym → Bool
  | .var _ => true
  | .bin op w a b => decide (op = .add) && decide (w = .W64) && gs a && gs b
  | _ => false

/-- A sum of ghosts' value over the ghosts `g`. -/
def gev : Sym → (Nat → BitVec 64) → BitVec 64
  | .var j, g => g j
  | .bin _ _ a b, g => gev a g + gev b g
  | _, _ => 0

/-- Word `j` of a turn's element: the slice's next after the gap (region 1 from `16`), or the copy (ghost `45 + j`). -/
def xW (copy : Bool) (j : Nat) : Sym := if copy then .var (45 + j) else .load 1 (16 + 8 * j) 8

/-- A turn's writes: the gap (region 1 from `0`) takes the element at the count (region 2), which takes the turn's
element; or, the count at the gap (`same`), the gap takes the turn's element. The next element (region 1 from `16`, but
on the copy) is not written. -/
def turnW (same copy : Bool) (ws : List Write) : Bool :=
  (List.range 16).all fun t =>
    (copy || findWrite 1 (16 + t) ws == none) &&
      if same then findWrite 1 t ws == some (xW copy (t / 8), t % 8)
      else findWrite 1 t ws == some (.load 2 (8 * (t / 8)) 8, t % 8) && findWrite 2 t ws == some (xW copy (t / 8), t % 8)

/-- The ghosts `js` kept. -/
def keeps (σ : List (Nat × Sym)) (js : List Nat) : Bool := js.all fun j => sv σ j == .var j

/-- The next element after an unrolled turn's two: `32 + g44`. -/
def nx32 : Sym := .bin .add .W64 (.lit 32) (.var 44)

/-- The gap after an unrolled turn's two. -/
def gap32 : Sym := .bin .add .W64 nx32 (.lit (2 ^ 64 - 16))

/-- The next element after a tail turn. -/
def nx16 : Sym := .bin .add .W64 (.var 44) (.lit 16)

/-- The end, `v + 16 n`, from `16 n` (ghost 38). -/
def endA : Sym := .bin .add .W64 (.var 20) (.var 38)

/-- A tail turn's element: the next, or the copy at the end. -/
def x37 (nx e : Sym) : Sym := .ite (.cmp .eq .W64 nx e) (.ptr 0 s.copyO) nx

/-- The unrolled loop's test, `32 + g44 < g32`. -/
def unrC : SBool := .cmp .ult .W64 nx32 (.var 32)

/-- The tail loop's test, `g44 ≠ g39`. -/
def tlC : SBool := .not (.cmp .eq .W64 (.var 44) (.var 39))

/-- **A turn's edge** from `A` into `B`: its check; `v`, `n`, the limit, the ancestor pivot, the pivot's offset, its
words and the copy's kept; the turn's writes; the count after it (`B`'s count `kB` under the edge's ghosts) `A`'s
count `kA` plus the turn element's bit, by `cntOk`. -/
def tEdge (cntOk : Bool → Sym → Sym → Sym → Sym → Bool) (A B : Cut2) (eq same copy : Bool) (kA kB : Sym)
    (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 1 lf.S (limOf A) && keeps (σOf B lf.S) [20, 21, 22, 23, 24, 33, 34, 45, 46] &&
    turnW same copy lf.S.mem && cntOk eq kA (xW copy 0) (xW copy 1) (substG (σOf B lf.S) kB) &&
    (!(B.rs.any (·.1 == 36)) || sv (σOf B lf.S) 36 == substG (σOf B lf.S) (leftOf kB)) &&
    (!(B.rs.any (·.1 == 40)) || sv (σOf B lf.S) 40 == substG (σOf B lf.S) cntA)

/-- The unrolled loop's first turn's cut, `m1` or `e1`. -/
def t1 (eq same : Bool) : Cut2 := if eq then e1 s same else m1 s same

/-- Its second's, `m2` or `e2`. -/
def t2 (eq same : Bool) : Cut2 := if eq then e2 s same else m2 s same

/-- The tail loop's cut, `t` or `u`, on an element or the copy. -/
def tt (eq copy same : Bool) : Cut2 :=
  if eq then (if copy then tailC s s.iU s.uR (pushW s ++ copyW s) same else tailE s s.iU s.uR (pushW s ++ copyW s) same)
  else if copy then tailC s s.iT s.tR (pushW s ++ s.ltW ++ copyW s) same
  else tailE s s.iT s.tR (pushW s ++ s.ltW ++ copyW s) same

/-- The count at the second turn's cut. -/
def k2Of (eq : Bool) : Sym := if eq then s.k2e else s.k2

/-- The cut after the partition, `fs` or `fe`. -/
def fnC (eq zero : Bool) : Cut2 :=
  if eq then fin s s.iFe s.feR (pushW s) zero else fin s s.iFs s.fsR (pushW s ++ s.ltW) zero s.iRq

/-- A leaf of the first turn's cut (`same`): to the second turn's, the gap the element. -/
def t1Ok (cntOk : Bool → Sym → Sym → Sym → Sym → Bool) (eq same : Bool) (lf : Leaf) : Bool :=
  lf.stop == .at (t2 s eq true).i &&
    [true, false].all fun same' =>
      tEdge cntOk (t1 s eq same) (t2 s eq same') eq same false (.var 30) (k2Of s eq) lf &&
        sv (σOf (t2 s eq same') lf.S) 31 == .var 44 && sv (σOf (t2 s eq same') lf.S) 44 == .var 44 &&
        keeps (σOf (t2 s eq same') lf.S) [32, 38]

/-- A leaf of the second turn's cut: to the first's (`32 + g44 < g32`) or the tail loop's. -/
def t2Ok (cntOk : Bool → Sym → Sym → Sym → Sym → Bool) (eq same : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    (i == (t1 s eq true).i && condB unrC true lf &&
      [true, false].all fun same' =>
        tEdge cntOk (t2 s eq same) (t1 s eq same') eq same false (k2Of s eq) (.var 30) lf &&
          sv (σOf (t1 s eq same') lf.S) 31 == gap32 && sv (σOf (t1 s eq same') lf.S) 44 == nx32 &&
          keeps (σOf (t1 s eq same') lf.S) [32, 38]) ||
    (i == (tt s eq false true).i && condB unrC false lf &&
      [true, false].all fun copy' => [true, false].all fun same' =>
        tEdge cntOk (t2 s eq same) (tt s eq copy' same') eq same false (k2Of s eq) (.var 30) lf &&
          sv (σOf (tt s eq copy' same') lf.S) 31 == gap32 && sv (σOf (tt s eq copy' same') lf.S) 44 == nx32 &&
          sv (σOf (tt s eq copy' same') lf.S) 37 == x37 s nx32 endA && sv (σOf (tt s eq copy' same') lf.S) 39 == endA)
  | _ => false

/-- `y < n` (ghost 21), its `y`. -/
def ultN : SBool → Option Sym
  | .cmp .ult .W64 y (.var 21) => some y
  | _ => none

theorem ultN_eq {c : SBool} {y : Sym} (h : ultN c = some y) : c = .cmp .ult .W64 y (.var 21) := by
  unfold ultN at h; split at h <;> simp_all

/-- A leaf of the tail loop's cut: to itself (`g44 ≠ g39`) or the partition's end. -/
def ttOk (cntOk : Bool → Sym → Sym → Sym → Sym → Bool) (eq copy same : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    (i == (tt s eq false true).i && condB tlC true lf &&
      [true, false].all fun copy' => [true, false].all fun same' =>
        tEdge cntOk (tt s eq copy same) (tt s eq copy' same') eq same copy (.var 30) (.var 30) lf &&
          sv (σOf (tt s eq copy' same') lf.S) 31 == .var 44 && sv (σOf (tt s eq copy' same') lf.S) 44 == nx16 &&
          sv (σOf (tt s eq copy' same') lf.S) 37 == x37 s nx16 (.var 39) && keeps (σOf (tt s eq copy' same') lf.S) [39]) ||
    (i == (fnC s eq true).i && condB tlC false lf &&
      [true, false].all fun zero => tEdge cntOk (tt s eq copy same) (fnC s eq zero) eq same copy (.var 30) (.var 30) lf)
  | .stuck _ => condB tlC false lf && lf.conds.any fun c => !c.2 && match ultN c.1 with
      | some y => cntOk eq (.var 30) (xW copy 0) (xW copy 1) y
      | none => false
  | _ => false

/-- The partition's start: `v + 32 < v + 16 n - 16`, the unrolled loop runs. -/
def plC : SBool :=
  .cmp .ult .W64 (.bin .add .W64 (.var 20) (.lit 32))
    (.bin .add .W64 (.lit (2 ^ 64 - 16)) (.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 21) (.lit 4))))

/-- The pivot's swap to `v[0]` (region 1), from region `r` at `o`; `v[1]` not written unless the pivot was there. -/
def plW (r o : Nat) (ws : List Write) : Bool :=
  (List.range 16).all fun t =>
    findWrite 1 t ws == some (.load r (o + 8 * (t / 8)) 8, t % 8) &&
      (r == 1 && o == 0 || findWrite r (o + t) ws == some (.load 1 (8 * (t / 8)) 8, t % 8)) &&
      (r == 1 && o == 16 || findWrite 1 (16 + t) ws == none)

/-- The partition's start (`eq`: the equal partition's) with the pivot at `o` in region `r`. -/
def pcOf (eq : Bool) (r : Nat) (o : Int) : Cut2 := pc s (if eq then s.iPe else s.iPl) r o

/-- A leaf of a partition's start: the pivot to `v[0]`, `v[1]` to the copy, to the first turn's cut, the gap and the
count at `v[1]` (`v + 16`); its other way, fewer than `3` elements, does not happen. -/
def plOk (pw2 eq : Bool) (r : Nat) (o : Int) (lf : Leaf) : Bool :=
  (condB plC false lf && lf.stop matches .at _) ||
    (lf.stop == .at (t1 s eq true).i && condB plC true lf &&
      edgeOk2 (σOf (t1 s eq true) lf.S) (pcOf s eq r o) (t1 s eq true) 1 lf.S (limOf (pcOf s eq r o)) &&
      keeps (σOf (t1 s eq true) lf.S) [20, 21, 23, 24] && keep22 (sv (σOf (t1 s eq true) lf.S) 22) &&
      sv (σOf (t1 s eq true) lf.S) 30 == .lit 0 &&
      sv (σOf (t1 s eq true) lf.S) 31 == .bin .add .W64 (.bin .add .W64 (.var 20) (.lit 32)) (.lit (2 ^ 64 - 16)) &&
      sv (σOf (t1 s eq true) lf.S) 44 == .bin .add .W64 (.var 20) (.lit 32) &&
      sv (σOf (t1 s eq true) lf.S) 32 ==
        .bin .add .W64 (.lit (2 ^ 64 - 16)) (.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 21) (.lit 4))) &&
      sv (σOf (t1 s eq true) lf.S) 38 == .bin .shl .W64 (.var 21) (.lit 4) &&
      sv (σOf (t1 s eq true) lf.S) 33 == .load r o.toNat 8 &&
      (!pw2 || sv (σOf (t1 s eq true) lf.S) 34 == .load r (o.toNat + 8) 8) &&
      sv (σOf (t1 s eq true) lf.S) 45 == .load 1 (if o == 16 then 0 else 16) 8 &&
      sv (σOf (t1 s eq true) lf.S) 46 == .load 1 (if o == 16 then 8 else 24) 8 && plW r o.toNat lf.S.mem)

/-- The pivot's words, ghosts `33` and (`pw2`) `34`. -/
def PivW (pw2 : Bool) (g : Nat → BitVec 64) (p : Nat × Nat) : Prop :=
  g 33 = BitVec.ofNat 64 p.1 ∧ (pw2 = true → g 34 = BitVec.ofNat 64 p.2)

/-! ## The partition's end and the call -/

/-- `x < 33`. -/
def lt33 (x : Sym) : SBool := .cmp .ult .W64 x (.lit 33)

/-- The count below `n`. -/
def ultK : SBool := .cmp .ult .W64 (.var 30) (.var 21)

/-- The pivot back to the count: `v[0]` (region 1) and the element at the count (region 2) exchanged, or, the count
`0`, `v[0]` kept. -/
def swapW (zero : Bool) (ws : List Write) : Bool :=
  (List.range 16).all fun t =>
    if zero then findWrite 1 t ws == some (.load 1 (8 * (t / 8)) 8, t % 8)
    else findWrite 1 t ws == some (.load 2 (8 * (t / 8)) 8, t % 8) && findWrite 2 t ws == some (.load 1 (8 * (t / 8)) 8, t % 8)

/-- The right part's start, `v + 16 (k + 1)`, as `fe` computes it. -/
def vR : Sym := .bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.var 30) (.lit 1)) (.lit 4)) (.var 20)

/-- The right part's length, `n - (k + 1)`. -/
def nR : Sym := .bin .sub .W64 (.var 21) (.bin .add .W64 (.var 30) (.lit 1))

/-- A leaf of `fs`: the count below `n` (else the bounds check's panic), the pivot back to the count, the call of
`quicksort` on the left part `v[0..k)` with the ancestor pivot and the limit, back at `rq` with the pivot's address,
the right part and its length. -/
def fsOk (lQ : Label) (zero : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .stuck _ => condB ultK false lf
  | .call l i => l == lQ && i == s.iRq && condB ultK true lf &&
      callOk2 (σOf (rq s) lf.S []) [] [] (fnC s false zero) (rq s) 1 lf.S (limOf (fnC s false zero))
        (if zero then [] else [(1, 0, 16)]) [] &&
      swapW zero lf.S.mem && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some (.var 30) && lf.S.reg .rdx == some (.var 23) &&
      ((lf.S.reg .rcx).map keep22 == some true) &&
      sv (σOf (rq s) lf.S []) 41 == cntA && sv (σOf (rq s) lf.S []) 42 == .bin .add .W64 (.lit 16) cntA &&
      sv (σOf (rq s) lf.S []) 43 == .bin .add .W64 (.un .not .W64 (.var 30)) (.var 21) &&
      keep22 (sv (σOf (rq s) lf.S []) 22)
  | _ => false

/-- A leaf after the call: to the loop's head on the right part from `33` elements, the ancestor pivot the pivot,
else to the small sort. -/
def rqOk (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    (i == s.iLp && condB (ge33 (.var 43)) true lf &&
      edgeOk2 (σOf (lp s) lf.S) (rq s) (lp s) 1 lf.S (limOf (rq s)) &&
      σLp (σOf (lp s) lf.S) (.var 42) (.var 43) (sv (σOf (lp s) lf.S) 22) (.var 41) &&
      keep22 (sv (σOf (lp s) lf.S) 22)) ||
    (i == s.iSs && condB (ge33 (.var 43)) false lf &&
      edgeOk2 (σOf (ss s) lf.S) (rq s) (ss s) 1 lf.S (limOf (rq s)) &&
      sv (σOf (ss s) lf.S) 20 == .var 42 && sv (σOf (ss s) lf.S) 21 == .var 43)
  | _ => false

/-- A leaf of `fe`: the pivot back to the count; to the loop's head on the right part from `33` elements, no ancestor
pivot, else to the small sort. -/
def feOk (zero : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => swapW zero lf.S.mem &&
    ((i == s.iLp && condB (lt33 nR) false lf &&
      edgeOk2 (σOf (lp s) lf.S) (fnC s true zero) (lp s) 1 lf.S (limOf (fnC s true zero)) &&
      σLp (σOf (lp s) lf.S) vR nR (sv (σOf (lp s) lf.S) 22) (.lit 0) && keep22 (sv (σOf (lp s) lf.S) 22)) ||
    (i == s.iSs && condB (lt33 nR) true lf &&
      edgeOk2 (σOf (ss s) lf.S) (fnC s true zero) (ss s) 1 lf.S (limOf (fnC s true zero)) &&
      sv (σOf (ss s) lf.S) 20 == vR && sv (σOf (ss s) lf.S) 21 == nR))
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
  /-- The count after a turn: `cntOk eq k x0 x1 k'` says `k'` is `k` plus the bit of the turn's element `x` (words
  `x0`, `x1`) against the pivot (`PivW`): `is_less(x, p)`, or `!is_less(p, x)` in the equal partition (`eq`). -/
  cntOk : Bool → Sym → Sym → Sym → Sym → Bool
  /-- The order reads the pivot's second word. -/
  pw2 : Bool
  hcnt : ∀ [Kraken.Labels] (E : Env) (eq : Bool) (k x0 x1 k' : Sym) (p x : Nat × Nat), cntOk eq k x0 x1 k' = true →
    PivW pw2 E.vars p → x0.eval E = BitVec.ofNat 64 x.1 → x1.eval E = BitVec.ofNat 64 x.2 → x.1 < 2 ^ 64 →
    x.2 < 2 ^ 64 → p.1 < 2 ^ 64 → p.2 < 2 ^ 64 → (k'.eval E = k.eval E + 1 ∧ (if eq then Le x p else ¬Le p x)) ∨
      (k'.eval E = k.eval E ∧ ¬(if eq then Le x p else ¬Le p x))
  /-- The second turn's count is a sum of ghosts. -/
  hk2 : ∀ eq, gs (k2Of s eq) = true
  /-- The partitions' starts. -/
  wPc : ∀ eq r o, (r, o) ∈ [((1 : Nat), (0 : Int)), (1, 16), (2, 0)] → ∃ lv,
    run code jt (cuts s) (pcOf s eq r o).i (pcOf s eq r o).S = some lv ∧ lv.all (plOk s pw2 eq r o) = true
  /-- The partition's turns. -/
  wT1 : ∀ eq same, ∃ lv, run code jt (cuts s) (t1 s eq same).i (t1 s eq same).S = some lv ∧
    lv.all (t1Ok s cntOk eq same) = true
  wT2 : ∀ eq same, ∃ lv, run code jt (cuts s) (t2 s eq same).i (t2 s eq same).S = some lv ∧
    lv.all (t2Ok s cntOk eq same) = true
  wTT : ∀ eq copy same, ∃ lv, run code jt (cuts s) (tt s eq copy same).i (tt s eq copy same).S = some lv ∧
    lv.all (ttOk s cntOk eq copy same) = true
  /-- The partition's end, the call and the loop's back edges. -/
  wFs : ∀ zero, ∃ lv, run code jt (cuts s) (fnC s false zero).i (fnC s false zero).S = some lv ∧
    lv.all (fsOk s lQ zero) = true
  wRq : ∃ lv, run code jt (cuts s) (rq s).i (rq s).S = some lv ∧ lv.all (rqOk s) = true
  wFe : ∀ zero, ∃ lv, run code jt (cuts s) (fnC s true zero).i (fnC s true zero).S = some lv ∧
    lv.all (feOk s zero) = true

end

end ProverAsm.Bus.X64.Sort.QsK
