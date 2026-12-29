module

public import Elf.X64.Sym.Cfg.Got

/-!
# The cuts of a `quicksort` with the cyclic Lomuto partition

`core::slice::sort::unstable::quicksort(v, len, ancestor_pivot, limit)` of elements of `sz` bytes, compiled with the
one-turn `partition_lomuto_branchless_cyclic` (`(usize, Placement)`, `(usize, F192)`, `usize`), its monomorphs one
shape
(`Shape`) but for the element's size, the directives, the registers and the words each cut knows, and how the code
indexes an element. Six pushes and 40 bytes: the frame (region 0) is the 96 bytes below the return address, a callee's
return slot at `0`, RSP at `8`; the copy a swap or the partition keeps at `8`.

The loop over the slice's suffix `v` (ghost 20) of `n` elements (ghost 21), the limit (ghost 22), the ancestor pivot
(ghost 23):

- `lp`: the limit spent: `heapsort` (tail call); from `64` elements `median3_rec`, returning to `m3`; below, the
  median of `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 1 to 3, ghosts 20, 25, 26);
- `m3`: after `median3_rec`, the pivot's address ghost 28;
- `an`: the pivot at the offset ghost 24 (its address ghost 29; region 1) against the ancestor pivot (region 2):
  outside the slice the function was called on (`an`), or a pivot it placed (`anB`);
- `pl`, `pe`: the pivot to `v[0]`, `v[1]` to the copy; the partition by `is_less(x, pivot)` or by
  `!is_less(pivot, x)`. `v[0..2)` is region 1; the pivot region 2 (`r = 2`) or at `o` in region 1;
- `ml`, `me`: a turn of the cyclic partition: the left count `k` (ghost 30), the gap and the next element (region 1,
  ghost 31; the next element's address ghost 44), the element at the count (region 2, ghost 36, or the gap: `same`),
  the end (ghost 32), the pivot's key (33), the turns' counters (34, 35);
- `tl`, `te`: the last turn, on the copy (ghost 37, at `8` in the frame); the counters (38, 39). From `ml` and `me` on
  the copy's words are ghosts `45` on (`copyW`);
- `fs`, `fe`: the pivot back to the count, `v[0]` region 1 and the element at the count region 2 (ghost 40) or region
  1
  (`zero`); `fs` calls `quicksort` on the left part, returning to `rq` with the pivot's address, the right part and
  its
  length (ghosts 41 to 43).

The slice's regions are born (`born`): the function's outer memory holds the slice, which its recursive call writes.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame. -/
def rs0 : List (Nat × Nat) := [(17, 104)]

/-- The frame's dirty bytes. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, 96)]

/-- The return address and the pushed callee-saved registers. -/
def pushW : List Write :=
  [⟨0, 96, 8, .var 16⟩, ⟨0, 88, 8, .var 7⟩, ⟨0, 80, 8, .var 15⟩, ⟨0, 72, 8, .var 14⟩, ⟨0, 64, 8, .var 13⟩,
    ⟨0, 56, 8, .var 12⟩, ⟨0, 48, 8, .var 1⟩]

/-- The partition's copy of `v[1]` at `8`, its `w` words (ghosts `45` on). -/
def copyW (w : Nat) : List Write := (List.range w).map fun j => ⟨0, 8 + 8 * j, 8, .var (45 + j)⟩

/-- The count (ghost 30) after a turn on the element of key `x`, as `adc` and `sbb` compute it from the compare with
the
pivot's key (ghost 33): one more when `x < p`, in the equal partition when `x ≤ p`. -/
def carryCnt : Bool → Sym → Sym
  | false, x => .bin .add .W64 (.var 30) (.ite (.cmp .ult .W64 x (.var 33)) (.lit 1) (.lit 0))
  | true, x => .bin .sub .W64 (.bin .sub .W64 (.var 30) (.lit (2 ^ 64 - 1)))
      (.ite (.cmp .ult .W64 (.var 33) x) (.lit 1) (.lit 0))

/-- `n / 8`, the median's runs' length. -/
def q8Of (n : Sym) : Sym := .bin .shr .W64 n (.lit 3)

/-- The pivot's address as `an` and `pl` index it. -/
def pvA : Sym := .bin .add .W64 (.var 20) (.var 24)

/-- A monomorph's shape: the element's size; the median's candidates of `v` and `n` (`vBOf`, `vCOf`), the element at
the left count (ghost 30) after `v + sz` (`leftA`) and at the count (`cntA`), as the code computes their addresses;
each
cut's directive, registers and known words; the frame's facts (`bounds`). -/
structure Shape where
  sz : Nat
  /-- The key's offset in an element. -/
  ko : Nat
  vBOf : Sym → Sym → Sym
  vCOf : Sym → Sym → Sym
  leftA : Sym
  cntA : Sym
  /-- The count after a turn on the element of key `x`: one more when `x` goes left of the pivot (ghost 33's key),
  in the equal partition (`eq`) `x ≤ p`, else `x < p`. -/
  cntOf : Bool → Sym → Sym
  /-- `sz n`, `n` ghost 21, as the partition's start computes it. -/
  nSz : Sym
  bounds : List (Sym × Nat)
  iLp : Nat
  iM3 : Nat
  iAn : Nat
  iPl : Nat
  iPe : Nat
  iMl : Nat
  iMe : Nat
  iTl : Nat
  iTe : Nat
  iFs : Nat
  iRq : Nat
  iFe : Nat
  lpR : List (Reg64 × Sym)
  m3R : List (Reg64 × Sym)
  anR : List (Reg64 × Sym)
  plR : List (Reg64 × Sym)
  mlR : List (Reg64 × Sym)
  meR : List (Reg64 × Sym)
  tlR : List (Reg64 × Sym)
  teR : List (Reg64 × Sym)
  fsR : List (Reg64 × Sym)
  rqR : List (Reg64 × Sym)
  feR : List (Reg64 × Sym)
  mlW : List Write
  meW : List Write
  fsW : List Write

variable (s : Shape)

/-- `v[4 (n / 8)]`'s address at `lp`. -/
def Shape.vB : Sym := s.vBOf (.var 20) (.var 21)

/-- `v[7 (n / 8)]`'s address at `lp`. -/
def Shape.vC : Sym := s.vCOf (.var 20) (.var 21)

/-- Into the loop's head: `v`, `n`, the limit, the ancestor pivot, the candidates. -/
def σLp (v n lim anc : Sym) : List (Nat × Sym) :=
  [(20, v), (21, n), (22, lim), (23, anc), (25, s.vBOf v n), (26, s.vCOf v n)]

/-- From the entry. -/
def σE : List (Nat × Sym) := σLp s (.var 5) (.var 4) (.un .trunc .W32 (.var 2)) (.var 3)

/-- A leaf's writes: the frame. -/
def limF : List (Nat × Nat × Nat) := frD

/-- The entry: the frame's 88 bytes below the return address. -/
def entry : Cut2 := Cut2.entry 96 [] [] [] 0 [] s.bounds

/-- The loop's head. -/
def lp : Cut2 where
  i := s.iLp
  rs := rs0 ++ [(20, s.sz), (25, s.sz), (26, s.sz)]
  regs := s.lpR
  words := pushW
  dirty := frD
  born := [1, 2, 3]
  bounds := s.bounds
  ro := [1, 2, 3]
  aliases := [(.var 20, 1, 0), (s.vB, 2, 0), (s.vC, 3, 0)]
  ret := s.iM3

/-- After `median3_rec`. -/
def m3 : Cut2 where
  i := s.iM3
  rs := rs0
  regs := s.m3R
  words := pushW
  dirty := frD
  bounds := s.bounds

/-- The ancestor pivot (region 2) against the pivot (region 1). -/
def anC (ancBorn : Bool) : Cut2 where
  i := s.iAn
  rs := rs0 ++ [(29, s.sz), (23, s.sz)]
  regs := s.anR
  words := pushW
  dirty := frD
  born := if ancBorn then [1, 2] else [1]
  bounds := s.bounds
  ro := [1, 2]
  aliases := [(pvA, 1, 0), (.var 23, 2, 0)]

/-- A partition's start at directive `i`: `v[0..2)` region 1; the pivot region 2, or at `o` in region 1. -/
def part (i r : Nat) (o : Int) : Cut2 where
  i := i
  rs := rs0 ++ [(20, 2 * s.sz)] ++ (if r = 2 then [(29, s.sz)] else [])
  regs := s.plR
  words := pushW
  dirty := frD
  born := if r = 2 then [1, 2] else [1]
  bounds := s.bounds
  aliases := [(.var 20, 1, 0), (pvA, r, o)]

/-- The partition's start. -/
def pl (r : Nat) (o : Int) : Cut2 := part s s.iPl r o

/-- The equal partition's start. -/
def pe (r : Nat) (o : Int) : Cut2 := part s s.iPe r o

/-- A turn's regions: the gap and the next element (region 1); the element at the count region 2, or the gap. -/
def turnRs (same : Bool) : List (Nat × Nat) := rs0 ++ [(31, 2 * s.sz)] ++ (if same then [] else [(36, s.sz)])

def turnAl (same : Bool) : List (Sym × Nat × Int) :=
  [(.var 44, 1, (s.sz : Int)), (s.leftA, if same then 1 else 2, 0)]

/-- A turn of a partition at directive `i`, its registers `R` and words `W`. -/
def turn (i : Nat) (R : List (Reg64 × Sym)) (W : List Write) (same : Bool) : Cut2 where
  i := i
  rs := turnRs s same
  regs := R
  words := W
  dirty := frD
  born := if same then [1] else [1, 2]
  bounds := s.bounds
  aliases := turnAl s same

def ml (same : Bool) : Cut2 := turn s s.iMl s.mlR s.mlW same

def me (same : Bool) : Cut2 := turn s s.iMe s.meR s.meW same

/-- The last turn's regions: the gap (region 1); the element at the count region 2, or the gap. -/
def lastRs (same : Bool) : List (Nat × Nat) := rs0 ++ [(31, s.sz)] ++ (if same then [] else [(36, s.sz)])

/-- The last turn at directive `i`, on the copy (ghost 37). -/
def last (i : Nat) (R : List (Reg64 × Sym)) (W : List Write) (same : Bool) : Cut2 where
  i := i
  rs := lastRs s same
  regs := R
  words := W
  dirty := frD
  born := if same then [1] else [1, 2]
  bounds := s.bounds
  aliases := turnAl s same ++ [(.var 37, 0, 8)]

def tl (same : Bool) : Cut2 := last s s.iTl s.tlR s.mlW same

def te (same : Bool) : Cut2 := last s s.iTe s.teR s.meW same

/-- The pivot back to the count at directive `i`. -/
def back (i : Nat) (R : List (Reg64 × Sym)) (W : List Write) (ret : Nat) (zero : Bool) : Cut2 where
  i := i
  rs := rs0 ++ [(20, s.sz)] ++ (if zero then [] else [(40, s.sz)])
  regs := R
  words := W
  dirty := frD
  born := if zero then [1] else [1, 2]
  bounds := s.bounds
  aliases := [(.var 20, 1, 0), (s.cntA, if zero then 1 else 2, 0)]
  ret := ret

/-- The pivot back to the count, then the call on the left part (returning to `rq`). -/
def fs (zero : Bool) : Cut2 := back s s.iFs s.fsR s.fsW s.iRq zero

/-- After the call on the left part. -/
def rq : Cut2 where
  i := s.iRq
  rs := rs0
  regs := s.rqR
  words := s.fsW
  dirty := frD
  bounds := s.bounds

/-- The equal partition's pivot back to the count. -/
def fe (zero : Bool) : Cut2 := back s s.iFe s.feR pushW 0 zero

/-- The pivot's offset as the loop's head computes it below `64` elements: `v[0]`, `v[7 (n / 8)]` or `v[4 (n / 8)]`
less `v`, by two `cmov`s. -/
def pick3 (s : Shape) (x : Sym) : Bool :=
  match x with
  | .bin .sub .W64 (.ite _ a (.ite _ b c)) d =>
    decide (a = .var 20) && decide (b = s.vC) && decide (c = s.vB) && decide (d = .var 20)
  | _ => false

theorem pick3_spec {s : Shape} {x : Sym} (h : pick3 s x = true) :
    ∃ c1 c2, x = .bin .sub .W64 (.ite c1 (.var 20) (.ite c2 s.vC s.vB)) (.var 20) := by
  unfold pick3 at h
  split at h
  next c1 a c2 b c d =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact ⟨_, _, rfl⟩
  · cases h

/-- The cuts' directives. -/
def cuts : List Nat := [s.iLp, s.iM3, s.iAn, s.iPl, s.iMl, s.iTl, s.iFs, s.iRq, s.iPe, s.iMe, s.iTe, s.iFe]

end

end ProverAsm.Bus.X64.Sort.QsL
