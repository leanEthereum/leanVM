module

public import ProverAsm.Bus.X64.Sort.HeapK.Cuts
public import ProverAsm.Bus.X64.Sort.Kit

/-!
# A `heapsort` monomorph's code, by its walks

`Code s At le`: a monomorph of shape `s` over elements `At` ordered by `le`: its own label, its compare of the node
with the child picked (`ltC`, over regions 1 and 2) and its pick of a child (`pickS`), with what they mean
(`hlt`, `hpick`, `helem`), and its walks from the shared cuts (`HeapK.Cuts`) with their checks, which each
monomorph's module decides on its walks. The leaves' conditions are the shape's (`zT`, `geT`, ...), the same in the
three monomorphs but for `ltC`.
-/

namespace ProverAsm.Bus.X64.Sort.HeapK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The leaves' conditions -/

/-- `x = 0`, as `test x, x` sets ZF. -/
def zeroC (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- `¬ x < y`. -/
def geC (x y : Sym) : SBool := .not (.cmp .ult .W64 x y)

/-- `min (len, x)`, as `cmovb` computes it. -/
def minS (x : Sym) : Sym := .ite (.cmp .ult .W64 (.var 4) x) (.var 4) x

/-- `2 x + 1`. -/
def kidS (x : Sym) : Sym := .bin .add .W64 (.bin .mul .W64 x (.lit 2)) (.lit 1)

/-- At `top`, the turn `i = c - 1`. -/
def iT : Sym := .bin .sub .W64 (.var 18) (.lit 1)

/-- At `top`, the node `i - len` of a turn that builds the heap. -/
def nodeT : Sym := .bin .sub .W64 iT (.var 4)

/-- At `c7`, the picked child's left child `2 p + 1` is in the heap. -/
def kidC : SBool := .cmp .ult .W64 (kidS (.var 26)) (.var 21)

/-! ## The edges' ghosts -/

/-- From the entry to `top`: `len + len / 2` turns. -/
def σE : List (Nat × Sym) := [(18, .bin .add .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1)))]

/-- From `top` to `top`: one turn fewer. -/
def σTT : List (Nat × Sym) := [(18, iT)]

/-- From `top` to `sf`: the turn that builds the heap at `i - len`. -/
def σTS : List (Nat × Sym) :=
  [(18, iT), (21, minS iT), (22, nodeT), (23, kidS nodeT), (24, .bin .add .W64 nodeT nodeT)]

/-- From `top` to `sw`: element `i`'s address. -/
def σTW (s : Shape) : List (Nat × Sym) := [(18, iT), (19, s.elemAt iT)]

/-- From the swap to `sf`: the sift of the first `i` elements at `0`. -/
def σWS : List (Nat × Sym) := [(21, minS (.var 18)), (22, .lit 0), (23, .lit 1), (24, .lit 0)]

/-- From `sf` to `sf2`: the right child and the two children's addresses. -/
def σF2 (s : Shape) : List (Nat × Sym) :=
  [(25, s.k2), (27, s.elemAt (.var 23)), (28, s.elemAt s.k2)]

/-- From `sf` or `sf2` to `c7`: the child picked `p` and the addresses of the node and of `p`. -/
def σ7 (s : Shape) (p : Sym) : List (Nat × Sym) := [(26, p), (27, s.elemAt (.var 22)), (28, s.elemAt p)]

/-- From `c7` to `sf`: the sift goes on at the child. -/
def σ7S : List (Nat × Sym) := [(22, .var 26), (23, kidS (.var 26)), (24, .bin .add .W64 (.var 26) (.var 26))]

/-! ## The writes -/

/-- A leaf's writes: the frame. -/
def frW (s : Shape) : List (Nat × Nat × Nat) := [(0, 0, s.F)]

/-- A swap's writes: the frame and the two elements. -/
def swW (s : Shape) : List (Nat × Nat × Nat) := [(0, 0, s.F), (1, 0, s.sz), (2, 0, s.sz)]

/-- A swap of one element with itself: the frame and the element. -/
def sw0W (s : Shape) : List (Nat × Nat × Nat) := [(0, 0, s.F), (1, 0, s.sz)]

/-- The swap's bytes: region 1's from region 2's and region 2's from region 1's. -/
def swapOk (sz : Nat) (S : SState) : Bool :=
  (List.range sz).all fun t => findWrite 1 t S.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
    findWrite 2 t S.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)

/-- A swap of region 1 with itself: its bytes its own. -/
def swap0Ok (sz : Nat) (S : SState) : Bool :=
  (List.range sz).all fun t => findWrite 1 t S.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)

/-! ## The code -/

/-- A return: to the return address, writing `lim`. -/
def retOk (s : Shape) (A : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  exitOk s.F A.toCut S (.var 16) lim

/-- **A monomorph of `heapsort`** of shape `s` over the elements `At` ordered by `le`: its code, jump table and label,
its compare and pick with what they mean, and its walks with their checks. -/
structure Code (s : Shape) {α : Type} (At : DataMem → BitVec 64 → α → Prop) (le : α → α → Prop) [DecidableRel le]
    where
  code : List Directive
  jt : List (Nat × Nat)
  l : Label
  /-- The node's element (region 1) is below the child's (region 2): `is_less(node, child)`. -/
  ltC : SBool
  /-- The child picked from the left (`R8`, ghost 23) and the right (regions 1 and 2). -/
  pickS : Sym
  sz_pos : 0 < s.sz
  /-- The frame ends 8 past a multiple of 16 below the return address: RSP at its offset `24` is 16-aligned. -/
  F_al : s.F % 16 = 8
  helem : ∀ [Kraken.Labels] (E : Env) (x : Sym),
    (s.elemAt x).eval E = E.vars 5 + BitVec.ofNat 64 (s.sz * (x.eval E).toNat)
  /-- At `sf`, the right child `2 node + 2` as the code forms it from `2 node` (ghost 24). -/
  hk2 : ∀ [Kraken.Labels] (E : Env), s.k2.eval E = BitVec.ofNat 64 2 + E.vars 24
  /-- At `sf2`, region 2's alias is the right child `2 node + 2` (ghost 25), `2 node` ghost 24. -/
  hal2 : ∀ [Kraken.Labels] (E : Env) (n : Nat), E.vars 24 = BitVec.ofNat 64 (2 * n) →
    E.vars 25 = BitVec.ofNat 64 (2 * n + 2) →
    s.al2.1.eval E = (s.elemAt (.var 25)).eval E + BitVec.ofInt 64 s.al2.2
  hlt : ∀ [Kraken.Labels] (E : Env) (x y : α) {b1 b2 : BitVec 64} {n1 n2 : Nat}, E.regions[1]? = some (b1, n1) →
    E.regions[2]? = some (b2, n2) → At E.mem0 b1 x → At E.mem0 b2 y → ltC.eval E = decide (¬le y x)
  hpick : ∀ [Kraken.Labels] (E : Env) (x y : α) {b1 b2 : BitVec 64} {n1 n2 : Nat}, E.regions[1]? = some (b1, n1) →
    E.regions[2]? = some (b2, n2) → At E.mem0 b1 x → At E.mem0 b2 y →
    pickS.eval E = E.vars 23 + BitVec.ofNat 64 (if le y x then 0 else 1)
  /-- The entry: on to `top`. -/
  wE : ∃ S0, run code jt (cuts s) 0 (entry s).S = some [⟨[], S0, .at s.iTop⟩] ∧
    edgeOk2 σE (entry s) (top s) 1 S0 (frW s) = true
  /-- `top`: the return, the next turn, the sift of a turn that builds the heap, the swap. -/
  wTop : ∃ S0 S1 S2 S3, run code jt (cuts s) s.iTop (top s).S = some
      [⟨[(zeroC iT, true), (geC (kidS nodeT) (minS iT), true), (geC iT (.var 4), true)], S0, .ret (.var 16)⟩,
        ⟨[(zeroC iT, false), (geC (kidS nodeT) (minS iT), true), (geC iT (.var 4), true)], S1, .at s.iTop⟩,
        ⟨[(geC (kidS nodeT) (minS iT), false), (geC iT (.var 4), true)], S2, .at s.iSf⟩,
        ⟨[(geC iT (.var 4), false)], S3, .at s.iSw⟩] ∧
    retOk s (top s) S0 (frW s) = true ∧ edgeOk2 σTT (top s) (top s) 1 S1 (frW s) = true ∧
    edgeOk2 σTS (top s) (sf s) 1 S2 (frW s) = true ∧ edgeOk2 (σTW s) (top s) (sw s) 1 S3 (frW s) = true ∧
    edgeOk2 σTT (top s) (sw0 s) 1 S3 (frW s) = true
  /-- `sw`: the swap, then the return, the next turn or the sift at `0`. -/
  wSw : ∃ S0 S1 S2, run code jt (cuts s) s.iSw (sw s).S = some
      [⟨[(zeroC (.var 18), true), (geC (.lit 1) (minS (.var 18)), true)], S0, .ret (.var 16)⟩,
        ⟨[(zeroC (.var 18), false), (geC (.lit 1) (minS (.var 18)), true)], S1, .at s.iTop⟩,
        ⟨[(geC (.lit 1) (minS (.var 18)), false)], S2, .at s.iSf⟩] ∧
    retOk s (sw s) S0 (swW s) = true ∧ edgeOk2 [] (sw s) (top s) 1 S1 (swW s) = true ∧
    edgeOk2 σWS (sw s) (sf s) 1 S2 (swW s) = true ∧ swapOk s.sz S0 = true ∧ swapOk s.sz S1 = true ∧
    swapOk s.sz S2 = true
  /-- `sw0`: as `sw`, one element. -/
  wSw0 : ∃ S0 S1 S2, run code jt (cuts s) s.iSw (sw0 s).S = some
      [⟨[(zeroC (.var 18), true), (geC (.lit 1) (minS (.var 18)), true)], S0, .ret (.var 16)⟩,
        ⟨[(zeroC (.var 18), false), (geC (.lit 1) (minS (.var 18)), true)], S1, .at s.iTop⟩,
        ⟨[(geC (.lit 1) (minS (.var 18)), false)], S2, .at s.iSf⟩] ∧
    retOk s (sw0 s) S0 (sw0W s) = true ∧ edgeOk2 [] (sw0 s) (top s) 1 S1 (sw0W s) = true ∧
    edgeOk2 σWS (sw0 s) (sf s) 1 S2 (sw0W s) = true ∧ swap0Ok s.sz S0 = true ∧ swap0Ok s.sz S1 = true ∧
    swap0Ok s.sz S2 = true
  /-- `sf`: the left child alone, or both. -/
  wSf : ∃ S0 S1, run code jt (cuts s) s.iSf (sf s).S = some
      [⟨[(geC s.k2 (.var 21), true)], S0, .at s.iC7⟩,
        ⟨[(geC s.k2 (.var 21), false)], S1, .at s.iSf2⟩] ∧
    edgeOk2 (σ7 s (.var 23)) (sf s) (c7 s) 1 S0 (frW s) = true ∧
    edgeOk2 (σF2 s) (sf s) (sf2 s) 1 S1 (frW s) = true
  /-- `sf2`: the child picked. -/
  wSf2 : ∃ S0, run code jt (cuts s) s.iSf2 (sf2 s).S = some [⟨[], S0, .at s.iC7⟩] ∧
    edgeOk2 (σ7 s pickS) (sf2 s) (c7 s) 1 S0 (frW s) = true
  /-- `c7`: no swap, then the return or the next turn; a swap, then the sift on or the return or the next turn. -/
  wC7 : ∃ S0 S1 S2 S3 S4, run code jt (cuts s) s.iC7 (c7 s).S = some
      [⟨[(zeroC (.var 18), true), (.not ltC, true)], S0, .ret (.var 16)⟩,
        ⟨[(zeroC (.var 18), false), (.not ltC, true)], S1, .at s.iTop⟩,
        ⟨[(kidC, true), (.not ltC, false)], S2, .at s.iSf⟩,
        ⟨[(zeroC (.var 18), true), (kidC, false), (.not ltC, false)], S3, .ret (.var 16)⟩,
        ⟨[(zeroC (.var 18), false), (kidC, false), (.not ltC, false)], S4, .at s.iTop⟩] ∧
    retOk s (c7 s) S0 (frW s) = true ∧ edgeOk2 [] (c7 s) (top s) 1 S1 (frW s) = true ∧
    edgeOk2 σ7S (c7 s) (sf s) 1 S2 (swW s) = true ∧ retOk s (c7 s) S3 (swW s) = true ∧
    edgeOk2 [] (c7 s) (top s) 1 S4 (swW s) = true ∧ swapOk s.sz S2 = true ∧ swapOk s.sz S3 = true ∧
    swapOk s.sz S4 = true

end

end ProverAsm.Bus.X64.Sort.HeapK
