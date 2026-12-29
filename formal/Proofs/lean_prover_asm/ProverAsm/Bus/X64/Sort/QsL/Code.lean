module

public import ProverAsm.Bus.X64.Sort.QsL.PivStep
public import ProverAsm.Bus.X64.Sort.QsL.Edges
public import ProverAsm.Bus.X64.Sort.Qs.Turn
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# A Lomuto `quicksort`'s code, by its walks

`Code s`: a monomorph of shape `s`, its code, jump table, its callees' labels, and its walks from the cuts with their
checks, which its own module decides on its walks. A walk is checked leaf by leaf (`lpOk`, `m3Ok`, `anOk`): its stop,
the conditions the step needs (`condB`), the ghosts the edge gives (`σOf`) and the edge's checks into every cut the
step may take it to.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.Finish (tailOk)

@[expose] public section

/-! ## Conditions -/

/-- The entry's test: `33` elements or more. -/
def c33 : SBool := .not (.cmp .ult .W64 (.var 4) (.lit 33))

/-- The limit's low 32 bits are `0`. -/
def limZ : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 22) (.var 22)) (.lit 0)

/-- The ancestor pivot is none. -/
def ancZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0)

/-- The ancestor test: the ancestor pivot's key (region 2) not below the pivot's (region 1). -/
def anLe (s : Shape) : SBool := .not (.cmp .ult .W64 (.load 2 s.ko 8) (.load 1 s.ko 8))

/-- The leaf's conditions say `c` is `b`, directly or negated. -/
def condB (c : SBool) (b : Bool) (lf : Leaf) : Bool :=
  lf.conds.contains (c, b) || lf.conds.contains (.not c, !b)

/-! ## Ghosts -/

/-- The ghosts `20` to `23` an edge gives: `v`, `n`, the limit, the ancestor pivot. -/
def σHas (σ : List (Nat × Sym)) (v n l a : Sym) : Bool :=
  sv σ 20 == v && sv σ 21 == n && sv σ 22 == l && sv σ 23 == a

/-- The limit kept, as the code computes it: itself or its low 32 bits. -/
def keep22 (x : Sym) : Bool := x == .var 22 || x == .un .trunc .W32 (.var 22)

/-- The limit decremented, as the code computes it. -/
def dec22 (x : Sym) : Bool :=
  x == .bin .sub .W32 (.var 22) (.lit 1) || x == .bin .sub .W32 (.un .trunc .W32 (.var 22)) (.lit 1)

/-- An edge's ghosts after the head's choice of the pivot: `v`, `n`, the ancestor pivot kept, the limit decremented,
the pivot's offset `piv`'s. -/
def σPiv (σ : List (Nat × Sym)) (piv : Sym → Bool) : Bool :=
  sv σ 20 == .var 20 && sv σ 21 == .var 21 && dec22 (sv σ 22) && sv σ 23 == .var 23 && piv (sv σ 24)

/-- An edge into a cut with the pivot's address (ghost 29): it is `v` plus the pivot's offset. -/
def al29 (B : Cut2) (σ : List (Nat × Sym)) : Bool :=
  !(B.rs.any (·.1 == 29)) || sv σ 29 == .bin .add .W64 (sv σ 20) (sv σ 24)

/-! ## The walks' leaves -/

variable (s : Shape)

/-- An edge into `B` from `A` at the leaf `lf` after the pivot's choice: its check, the ghosts `σPiv`. -/
def edgeP (A B : Cut2) (piv : Sym → Bool) (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 1 lf.S limF && σPiv (σOf B lf.S) piv && al29 B (σOf B lf.S)

/-- The edges into the partitions' starts `P r o`, the pivot's offset `piv`'s and the same in each. -/
def edgesPc (A : Cut2) (P : Nat → Int → Cut2) (piv : Sym → Bool) (lf : Leaf) : Bool :=
  edgeP A (P 1 0) piv lf && edgeP A (P 1 s.sz) piv lf && edgeP A (P 2 0) piv lf &&
    sv (σOf (P 1 0) lf.S) 24 == sv (σOf (P 2 0) lf.S) 24 && sv (σOf (P 1 s.sz) lf.S) 24 == sv (σOf (P 2 0) lf.S) 24

/-- The edges into the ancestor test, the pivot's offset `piv`'s and the same in each. -/
def edgesAn (A : Cut2) (piv : Sym → Bool) (lf : Leaf) : Bool :=
  condB ancZ false lf && edgeP A (anC s false) piv lf && edgeP A (anC s true) piv lf &&
    sv (σOf (anC s false) lf.S) 24 == sv (σOf (anC s true) lf.S) 24

/-- A leaf of the loop's head: the tail call of `heapsort` (`lH`) on `v`, `n`; the call of `median3_rec` (`lM`) on
the three runs of `n / 8` at the candidates; or, the limit not spent, the pivot a candidate (`pick3`), to the
ancestor test (an ancestor pivot) or the partition. -/
def lpOk (lH lM : Label) (lf : Leaf) : Bool :=
  match lf.stop with
  | .out l => l == lH && tailOk 96 (lp s).toCut lf.S limF && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some (.var 21)
  | .call l i => l == lM && i == s.iM3 && condB limZ false lf &&
      callOk2 (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] (lp s) (m3 s) 1 lf.S limF [] [] &&
      σHas (σOf (m3 s) lf.S [28]) (.var 20) (.var 21) (sv (σOf (m3 s) lf.S [28]) 22) (.var 23) &&
      keep22 (sv (σOf (m3 s) lf.S [28]) 22) &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some s.vB && lf.S.reg .rdx == some s.vC && lf.S.reg .rcx == some (q8Of (.var 21))
  | .at i => condB limZ false lf &&
      ((i == s.iAn && edgesAn s (lp s) (pick3 s) lf) || (i == s.iPl && edgesPc s (lp s) (pl s) (pick3 s) lf))
  | _ => false

/-- The pivot's offset after `median3_rec`: its result less `v`. -/
def m3Off (x : Sym) : Bool := x == .bin .sub .W64 (.var 28) (.var 20)

/-- A leaf after `median3_rec`: to the ancestor test (an ancestor pivot) or the partition. -/
def m3Ok (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => (i == s.iAn && edgesAn s (m3 s) m3Off lf) || (i == s.iPl && edgesPc s (m3 s) (pl s) m3Off lf)
  | _ => false

/-- An edge from the ancestor test, its ghosts kept. -/
def edgeK (A B : Cut2) (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 1 lf.S limF &&
    (sv (σOf B lf.S) 20 == .var 20 && sv (σOf B lf.S) 21 == .var 21 && sv (σOf B lf.S) 22 == .var 22 &&
      sv (σOf B lf.S) 23 == .var 23 && sv (σOf B lf.S) 24 == .var 24) && al29 B (σOf B lf.S)

/-- A leaf of the ancestor test `A`: the pivot at most the ancestor pivot (`anLe`), to the equal partition; else to
the partition. -/
def anOk (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
      (i == s.iPe && condB (anLe s) true lf && edgeK A (pe s 1 0) lf && edgeK A (pe s 1 s.sz) lf &&
          edgeK A (pe s 2 0) lf) ||
        (i == s.iPl && condB (anLe s) false lf && edgeK A (pl s 1 0) lf && edgeK A (pl s 1 s.sz) lf &&
          edgeK A (pl s 2 0) lf)
  | _ => false

/-- A turn's cut: of the equal partition (`eq`), on the copy (`last`), the count at the gap (`same`). -/
def tcut (s : Shape) (eq last same : Bool) : Cut2 :=
  match last, eq with
  | false, false => ml s same
  | false, true => me s same
  | true, false => tl s same
  | true, true => te s same

/-- A turn's element's word `j`: the next element's (region 1 from `sz`), or the copy's (ghost `45 + j`). -/
def xW (s : Shape) (last : Bool) (j : Nat) : Sym := if last then .var (45 + j) else .load 1 (s.sz + 8 * j) 8

/-- A turn's writes: the next element unwritten (but at the last turn); the gap takes the count's element and the
count the turn's element, or the gap the turn's element. -/
def turnW (s : Shape) (same last : Bool) (ws : List Write) : Bool :=
  (List.range s.sz).all fun t =>
    (last || findWrite 1 (s.sz + t) ws == none) &&
      (if same then findWrite 1 t ws == some (xW s last (t / 8), t % 8)
      else findWrite 1 t ws == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
        findWrite 2 t ws == some (xW s last (t / 8), t % 8))

/-! ## The partition's turns -/

/-- The turns' loop goes on: the next element's successor before the end. -/
def moreC (s : Shape) : SBool := .cmp .ult .W64 (.bin .add .W64 (.lit s.sz) (.var 44)) (.var 32)

/-- The last turns' loop goes on: its counter not spent. -/
def lastC (s : Shape) : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit (2 ^ 64 - s.sz)) (.var 39)) (.lit 0))

/-- A counter decremented by an element. -/
def decSz (s : Shape) (j : Nat) : Sym := .bin .add .W64 (.lit (2 ^ 64 - s.sz)) (.var j)

/-- The element after the next. -/
def nextA (s : Shape) : Sym := .bin .add .W64 (.lit s.sz) (.var 44)

/-- The last turn's element: the copy, when no element is left; else the next. -/
def next37 (s : Shape) : Sym := .ite ancZ34 (.ptr 0 8) (nextA s)
where ancZ34 : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 34) (.var 34)) (.lit 0)

/-- The ghosts `js` kept. -/
def keeps (σ : List (Nat × Sym)) (js : List Nat) : Bool := js.all fun j => sv σ j == .var j

/-- The ghosts a turn keeps: `v`, `n`, the limit, the ancestor pivot, the pivot's key, the copy's words. -/
def keptT (s : Shape) : List Nat := [20, 21, 22, 23, 33] ++ (List.range (s.sz / 8)).map (45 + ·)

/-- An edge of a turn of `A` (on the copy: `last`) into the next turn's cut `B` (`last'`), or (`fin`) into the pivot's
swap back `B`: its check, the ghosts kept, the writes, the count; the gap and the next element advanced; the count's
element. -/
def tEdge (s : Shape) (A B : Cut2) (eq last same : Bool) (lf : Leaf) : Bool :=
  let σ := σOf B lf.S
  edgeOk2 σ A B 1 lf.S (limOf A) && keeps σ [20, 21, 22, 23] && turnW s same last lf.S.mem &&
    sv σ 30 == s.cntOf eq (xW s last (s.ko / 8)) &&
    (!(B.rs.any (·.1 == 36)) || sv σ 36 == substG σ s.leftA) &&
    (!(B.rs.any (·.1 == 40)) || sv σ 40 == substG σ s.cntA)

/-- Into the next turn: the ghosts a turn keeps, the gap and the next element advanced; before the last turn the end
and the counters, into it the copy's address and its counters. -/
def tNext (s : Shape) (last' : Bool) (σ : List (Nat × Sym)) : Bool :=
  keeps σ (keptT s) && sv σ 44 == nextA s && sv σ 31 == .bin .add .W64 (sv σ 44) (.lit (2 ^ 64 - s.sz)) &&
    (if last' then sv σ 37 == next37 s && sv σ 38 == .var 34 && sv σ 39 == .var 35
    else sv σ 32 == .var 32 && sv σ 34 == decSz s 34 && sv σ 35 == decSz s 35)

/-- A leaf of a turn's cut `tcut eq last same`: before the last turn, to the next turn (`moreC`) or the last; at the
last, to the pivot's swap back, or (ruled out) the last again or a bounds check's failure, the count past `n`. -/
def tOk (eq last same : Bool) (lf : Leaf) : Bool :=
  let A := tcut s eq last same
  match lf.stop with
  | .at i =>
    if last then
      (i == (tcut s eq true true).i && condB (lastC s) true lf) ||
        (i == (if eq then s.iFe else s.iFs) && condB (lastC s) false lf &&
          [true, false].all fun z => tEdge s A ((if eq then fe s else fs s) z) eq true same lf)
    else
      (i == (tcut s eq false true).i && condB (moreC s) true lf &&
          [true, false].all fun sm => tEdge s A (tcut s eq false sm) eq false same lf &&
            tNext s false (σOf (tcut s eq false sm) lf.S)) ||
        (i == (tcut s eq true true).i && condB (moreC s) false lf &&
          [true, false].all fun sm => tEdge s A (tcut s eq true sm) eq false same lf &&
            tNext s true (σOf (tcut s eq true sm) lf.S))
  | .stuck _ => last && condB (.cmp .ult .W64 (s.cntOf eq (xW s true (s.ko / 8))) (.var 21)) false lf
  | _ => false

/-! ## The partition's start -/

/-- The partition's start's writes: the pivot to `v[0]`, `v[0]` to the pivot's place (region 2, or `v[1]`), `v[1]`
kept but when it is the pivot. -/
def pcW (s : Shape) (r : Nat) (o : Int) (ws : List Write) : Bool :=
  (List.range s.sz).all fun t =>
    let lw := fun (r' o' : Nat) => some (Sym.load r' (o' + 8 * (t / 8)) 8, t % 8)
    if r == 2 then findWrite 2 t ws == lw 1 0 && findWrite 1 t ws == lw 2 0 && findWrite 1 (s.sz + t) ws == none
    else if o == 0 then (findWrite 1 t ws == none || findWrite 1 t ws == lw 1 0) && findWrite 1 (s.sz + t) ws == none
    else findWrite 1 t ws == lw 1 s.sz && findWrite 1 (s.sz + t) ws == lw 1 0

/-- Where the partition's start copies `ys[0]` from in region 1: `v[0]` when the pivot was `v[1]`, else `v[1]`. -/
def cpo (s : Shape) (o : Int) : Nat := if o == (s.sz : Int) then 0 else s.sz

/-- The leaf of a partition's start `part s i r o`: into the first turn, `k = 0`, the gap `v + sz`, the next element,
the end, the counters, the pivot's key, the copy's words; its writes. -/
def pcOk (eq : Bool) (r : Nat) (o : Int) (lf : Leaf) : Bool :=
  let A := part s (if eq then s.iPe else s.iPl) r o
  let B := tcut s eq false true
  let σ := σOf B lf.S
  lf.stop == .at B.i && edgeOk2 σ A B 1 lf.S (limOf A) && keeps σ [20, 21, 22, 23] && sv σ 30 == .lit 0 &&
    sv σ 44 == .bin .add .W64 (.var 20) (.lit (2 * s.sz)) &&
    sv σ 31 == .bin .add .W64 (sv σ 44) (.lit (2 ^ 64 - s.sz)) &&
    sv σ 32 == .bin .add .W64 (.var 20) s.nSz && sv σ 34 == .bin .add .W64 (.lit (2 ^ 64 - 3 * s.sz)) s.nSz &&
    sv σ 35 == .bin .add .W64 (.lit (2 ^ 64 - 2 * s.sz)) s.nSz && sv σ 33 == .load r (o.toNat + s.ko) 8 &&
    (List.range (s.sz / 8)).all (fun j => sv σ (45 + j) == .load 1 (cpo s o + 8 * j) 8) && pcW s r o lf.S.mem

/-! ## The pivot's swap back, the recursion and the loop's next turn -/

/-- The pivot's swap back's writes: the pivot (region 1) and the element at the count (region 2) exchanged, or the
pivot kept when the count is `0`. -/
def backW (s : Shape) (zero : Bool) (ws : List Write) : Bool :=
  (List.range s.sz).all fun t =>
    let lw := fun (r' : Nat) => some (Sym.load r' (8 * (t / 8)) 8, t % 8)
    if zero then findWrite 1 t ws == none || findWrite 1 t ws == lw 1
    else findWrite 1 t ws == lw 2 && findWrite 2 t ws == lw 1

/-- The right part's start, after the pivot, as the code computes it. -/
def nextV (s : Shape) : Sym := .bin .add .W64 (.lit s.sz) s.cntA

/-- The right part's length `n - k - 1`, as the code computes it. -/
def restN : Sym := .bin .add .W64 (.un .not .W64 (.var 30)) (.var 21)

/-- The ghosts into the loop's head: `v`, `n`, the limit, the ancestor pivot, the candidates. -/
def σLpOk (s : Shape) (σ : List (Nat × Sym)) (v n a : Sym) : Bool :=
  σHas σ v n (.var 22) a && sv σ 25 == s.vBOf v n && sv σ 26 == s.vCOf v n

/-- A leaf of the pivot's swap back `fs zero`: the call of `quicksort` (`lQ`) on the left part, back at `rq` with the
pivot, the right part and its length; a bounds check's failure, the count past `n`, ruled out. -/
def fsOk (lQ : Label) (zero : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .stuck _ => condB (.not (.cmp .ult .W64 (.var 30) (.var 21))) true lf
  | .call l i => l == lQ && i == s.iRq &&
      callOk2 (σOf (rq s) lf.S) [] [] (fs s zero) (rq s) 1 lf.S (limOf (fs s zero))
        (if zero then [] else [(1, 0, s.sz)]) [] &&
      sv (σOf (rq s) lf.S) 22 == .var 22 && sv (σOf (rq s) lf.S) 41 == s.cntA &&
      sv (σOf (rq s) lf.S) 42 == nextV s && sv (σOf (rq s) lf.S) 43 == restN &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var 20) && lf.S.reg .rsi == some (.var 30) &&
      lf.S.reg .rdx == some (.var 23) && lf.S.reg .rcx == some (.un .trunc .W32 (.var 22)) && backW s zero lf.S.mem
  | _ => false

/-- A leaf of the equal partition's swap back `fe zero`: fewer than `33` elements right of the pivot, the small sort's
tail call on them; else the loop's head, no ancestor pivot. -/
def feOk (lS : Label) (zero : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .out l => l == lS && condB (.cmp .ult .W64 restN (.lit 33)) true lf &&
      tailOk 96 (fe s zero).toCut lf.S (limOf (fe s zero)) && lf.S.reg .rdi == some (nextV s) &&
      lf.S.reg .rsi == some restN && backW s zero lf.S.mem
  | .at i => i == s.iLp && condB (.cmp .ult .W64 restN (.lit 33)) false lf &&
      edgeOk2 (σOf (lp s) lf.S) (fe s zero) (lp s) 1 lf.S (limOf (fe s zero)) &&
      σLpOk s (σOf (lp s) lf.S) (nextV s) restN (.lit 0) && backW s zero lf.S.mem
  | _ => false

/-- A leaf after the call on the left part: fewer than `33` elements right of the pivot, the small sort's tail call;
else the loop's head, the pivot the ancestor. -/
def rqOk (lS : Label) (lf : Leaf) : Bool :=
  match lf.stop with
  | .out l => l == lS && condB (.not (.cmp .ult .W64 (.var 43) (.lit 33))) false lf &&
      tailOk 96 (rq s).toCut lf.S limF && lf.S.reg .rdi == some (.var 42) && lf.S.reg .rsi == some (.var 43)
  | .at i => i == s.iLp && condB (.not (.cmp .ult .W64 (.var 43) (.lit 33))) true lf &&
      edgeOk2 (σOf (lp s) lf.S) (rq s) (lp s) 1 lf.S limF && σLpOk s (σOf (lp s) lf.S) (.var 42) (.var 43) (.var 41)
  | _ => false

/-- **A monomorph of the Lomuto `quicksort`** of shape `s`: its code, jump table, the labels of the small sort,
`heapsort` and `median3_rec`, and its walks with their checks. -/
structure Code (s : Shape) where
  code : List Directive
  jt : List (Nat × Nat)
  smallL : Label
  heapL : Label
  m3L : Label
  /-- Its own label, for the call on the left part. -/
  selfL : Label
  /-- The entry: the loop's head from `33` elements, else the small sort's tail call. -/
  wE : ∃ S0 S1, run code jt (cuts s) (entry s).i (entry s).S = some
      [⟨[(c33, true)], S0, .at s.iLp⟩, ⟨[(c33, false)], S1, .out smallL⟩] ∧
    edgeOk2 (σE s) (entry s) (lp s) 1 S0 limF = true ∧ tailOk 96 (entry s).toCut S1 limF = true ∧
    S1.reg .rdi = some (.var 5) ∧ S1.reg .rsi = some (.var 4)
  /-- The loop's head. -/
  wLp : ∃ lv, run code jt (cuts s) (lp s).i (lp s).S = some lv ∧ lv.all (lpOk s heapL m3L) = true
  /-- After `median3_rec`. -/
  wM3 : ∃ lv, run code jt (cuts s) (m3 s).i (m3 s).S = some lv ∧ lv.all (m3Ok s) = true
  /-- The ancestor test. -/
  wAn : ∀ b, ∃ lv, run code jt (cuts s) (anC s b).i (anC s b).S = some lv ∧ lv.all (anOk s (anC s b)) = true
  /-- The partitions' starts. -/
  wPc : ∀ eq r o, (r, o) ∈ [((1 : Nat), (0 : Int)), (1, (s.sz : Int)), (2, 0)] → ∃ lv,
    run code jt (cuts s) (part s (if eq then s.iPe else s.iPl) r o).i (part s (if eq then s.iPe else s.iPl) r o).S =
      some lv ∧ lv.all (pcOk s eq r o) = true
  /-- The partition's turns. -/
  wT : ∀ eq last same, ∃ lv, run code jt (cuts s) (tcut s eq last same).i (tcut s eq last same).S = some lv ∧
    lv.all (tOk s eq last same) = true
  /-- The pivots' swaps back. -/
  wFs : ∀ zero, ∃ lv, run code jt (cuts s) (fs s zero).i (fs s zero).S = some lv ∧ lv.all (fsOk s selfL zero) = true
  wFe : ∀ zero, ∃ lv, run code jt (cuts s) (fe s zero).i (fe s zero).S = some lv ∧ lv.all (feOk s smallL zero) = true
  /-- After the call on the left part. -/
  wRq : ∃ lv, run code jt (cuts s) (rq s).i (rq s).S = some lv ∧ lv.all (rqOk s smallL) = true

end

end ProverAsm.Bus.X64.Sort.QsL
