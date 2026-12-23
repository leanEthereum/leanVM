module

public import ProverAsm.Layout.X64.Build.D1InlineCuts
public import Elf.X64.Sym.Cfg.Call2

/-!
# `split_stack` (S2), its allocations: cuts

From `c339` (`Build.S2Cut`) `split_stack` clears `IN_TASK`, checks the `Layout`'s `log_n_rows` (`576(%rsp)`, above
`5`, else `panic_fmt`, 1307), allocates the stack `q` (`8 · 2^(log_n_rows - 6) · width`, `malloc` 533 or the
dangling `8`), the `36` output words' `Vec`s (`malloc` of 864 bytes at 577, then `36` blocks of `8 · 2^steps` in a
loop, 607 to 618) and the `27` input words' (`malloc` of 648 bytes at 621, then `27` blocks, unrolled, 639 to
823). A failed `malloc` ends at `handle_error`. The segment's second part, from `c829`, places the stacked
columns.

Every cut has the dispatch's regions (`rsD`, 0 to `rD - 1`); the output words' 864 bytes (region `rD`, ghost 98) from
`c578` on, the input words' 648 (region `rD + 1`, ghost 99) from `c622` on, both born. Ghosts from 93: `steps` (the
`Layout`'s word at `104(%rsp)`, masked by `63`, 93), `q`'s length and buffer (94, 95), `2^steps` (96), a block's
size `8 · 2^steps` (97), `log2` of the memory's length (100), the output blocks (101 to 136), the input blocks
(137 to 163). `σOf` reads an edge's ghosts off its leaf.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **An edge's ghosts from its leaf `S`**, but the call's results `ex`: each of `B`'s ghosts from 93 on that a
register or a vector register's lane holds, or a region's base a register points to, or that a word of a region
below `14` holds, is the leaf's value there. -/
def σOfX (ex : List Nat) (B : Cut2) (S : SState) : List (Nat × Sym) :=
  let fromReg := B.regs.filterMap fun q => match q.2 with
    | .var j => if 93 ≤ j ∧ j ∉ ex then (S.reg q.1).bind fun v => if v == .var j then none else some (j, v)
      else none
    | .ptr r 0 => match B.rs[r]? with
      | some (j, _) => if 93 ≤ j ∧ j ∉ ex then (S.reg q.1).bind fun v => if v == .ptr r 0 then none else some (j, v)
        else none
      | none => none
    | _ => none
  let fromV := B.vregs.flatMap fun q => match S.vreg q.1 with
    | some ls => (q.2.zip ls).filterMap fun p => match p.1 with
      | .var j => if 93 ≤ j ∧ j ∉ ex then some (j, p.2) else none
      | _ => none
    | none => []
  let fromW := B.words.filterMap fun w => match w.v with
    | .var j => if 93 ≤ j ∧ j ∉ ex ∧ w.r < rD ∧ w.n = 8 then
        match findWrite w.r w.off (S.mem ++ S.known) with
        | some (v, 0) => if v == .var j then none else some (j, v)
        | _ => none
      else none
    | _ => none
  let l := fromReg ++ fromV ++ fromW
  l.foldr (fun p acc => if acc.any (·.1 == p.1) then acc else p :: acc) []

/-- The regions an edge from `A` to `B` inherits: the fewer of theirs. -/
def pOf (A B : Cut2) : Nat := min A.rs.length B.rs.length

/-- **A walk's writes from `A` in `split_stack`**: its dirty ranges but the `Pool`'s, which `split_stack` never
writes, so that the runtime along the fragment keeps across the walk (`RunOk.walk`). -/
def limS2 (A : Cut2) : List (Nat × Nat × Nat) := A.dirty.filter fun q => q.1 != rPool

/-- **A leaf of a walk from `A` is an edge** to the cut `tgt` gives at its directive (ghosts `σOfX`, the regions
past `A`'s new), a call of `malloc` returning to `A.ret` (RAX the result ghost `res`, the cut there), or a call of a
stop entry, RSP 8 into the frame; `A`'s dirty ranges and the walk's writes `lim` in the target's. -/
def leafOkS (A : Cut2) (tgt : Nat → Option Cut2) (res : Nat) (lim : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    if stopSites.contains i then lf.S.reg .rsp == some (.ptr 0 8) else
    match tgt i with
    | some B => edgeOk2 (σOfX [] B lf.S) A B (pOf A B) lf.S lim &&
        (A.dirty ++ lim).all (covered (σOfX [] B lf.S) [] A B)
    | none => false
  | .call l r => l == "malloc" && r == A.ret && match tgt r with
    | some B => callOk2 (σOfX [res] B lf.S) [(.rax, res)] [] A B (pOf A B) lf.S lim [] [] &&
        (A.dirty ++ lim).all (covered (σOfX [res] B lf.S) [res] A B)
    | none => false
  | _ => false

/-! ## The words -/

/-- `split_stack`'s frame words from `c339` on: `c339`'s but `104(%rsp)` (`steps`, ghost 93, from `c578`) and
`IN_TASK` (clear); the chunk view of `g_powers`' buffer at `1264(%rsp)`; `q`'s length at `904` and buffer at `448`
(from `c574` and `c578`). -/
def wS2 (steps q : Bool) : List Write :=
  (wFr.filter fun w => !(w.r == 4 || (steps && w.r == 0 && w.off == 112))) ++ [⟨4, 0, 1, .lit 0⟩] ++
    [⟨0, 1272, 8, .var 26⟩, ⟨0, 1280, 8, .var 22⟩, ⟨0, 1288, 8, .var 26⟩] ++
    (if q then [⟨0, 912, 8, .var 94⟩, ⟨0, 456, 8, .var 95⟩] else []) ++
    (if steps then [⟨0, 112, 8, .var 93⟩, ⟨0, 472, 8, .ptr 1 56⟩] else []) ++ wStatics ++ wPool

/-- The output words' first `k` `Vec`s (`2^steps`, block `101 + j`, `2^steps`). -/
def wOut (k : Nat) : List Write :=
  (List.range k).flatMap fun j => [⟨rD, 24 * j, 8, .var 96⟩, ⟨rD, 24 * j + 8, 8, .var (101 + j)⟩,
    ⟨rD, 24 * j + 16, 8, .var 96⟩]

/-- The input words' first `k` `Vec`s. -/
def wIn (k : Nat) : List Write :=
  (List.range k).flatMap fun j => [⟨rD + 1, 24 * j, 8, .var 96⟩, ⟨rD + 1, 24 * j + 8, 8, .var (137 + j)⟩,
    ⟨rD + 1, 24 * j + 16, 8, .var 96⟩]

/-- The regions: the dispatch's, the output words' (14), the input words' (15). -/
def rsS2 (o i : Bool) : List (Nat × Nat) := rsD ++ (if o then [(98, 864)] else []) ++ (if i then [(99, 648)] else [])

/-- The dirty ranges: S1's, the `Pool`, `IN_TASK`, the new blocks whole. -/
def dirtyS2 (o i : Bool) : List (Nat × Nat × Nat) :=
  dirtyD ++ (if o then [(rD, 0, 864)] else []) ++ (if i then [(rD + 1, 0, 648)] else [])

/-- A cut of the allocations: its directive, registers, words, whether it has regions `rD` and `rD + 1`, its `ret`. -/
def cutS2 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (o j : Bool) (ret : Nat) : Cut2 where
  i := i
  rs := rsS2 o j
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyS2 o j
  born := [rPool] ++ (if o then [rD] else []) ++ (if j then [rD + 1] else [])
  labels := labs1
  ro := roD
  ret := ret

/-! ## The cuts -/

/-- **After `q`'s `malloc`** (534): RAX the block (ghost 95). -/
def c534 : Cut2 :=
  cutS2 534 [(.rax, .var 95), (.r14, .ptr 1 0)] (wS2 false false ++ [⟨0, 912, 8, .var 94⟩]) false false 0

/-- **`q` allocated** (`.LBB325_86`, 574): `malloc` of the output words' 864 bytes next. -/
def c574 : Cut2 := cutS2 574 [(.r14, .ptr 1 0)] (wS2 false true) false false 578

/-- **After the output words' `malloc`** (578): RAX the block (ghost 98), null on a failed `malloc`. -/
def c578 : Cut2 := cutS2 578 [(.rax, .var 98), (.r14, .ptr 1 0)] (wS2 false true) false false 0

/-- **The output words' block not null** (580): RAX region `rD`. -/
def c580 : Cut2 := cutS2 580 [(.rax, .ptr rD 0), (.r14, .ptr 1 0)] (wS2 false true) true false 0

/-- The allocation loops' registers: R12 the output words, R13 `2^steps`, R15 the blocks' size. -/
def regsL : List (Reg64 × Sym) := [(.r12, .ptr rD 0), (.r13, .var 96), (.r15, .var 97)]

/-- **The output loop's head** (`.LBB325_91`, 607) at block `k`: RBX `k`, R14 the `Vec`'s capacity word's next,
RBP `log2` of the memory's length. -/
def cL (k : Nat) : Cut2 :=
  cutS2 607 (regsL ++ [(.rbx, .lit k), (.r14, .ptr rD (24 * k + 16)), (.rbp, .var 100)]) (wS2 true true ++ wOut k)
    true false 610

/-- **After block `k`'s `malloc`** (610): RAX the block (ghost `101 + k`). -/
def cR (k : Nat) : Cut2 :=
  cutS2 610 (regsL ++ [(.rax, .var (101 + k)), (.rbx, .lit k), (.r14, .ptr rD (24 * k + 16)), (.rbp, .var 100)])
    (wS2 true true ++ wOut k) true false 622

/-- The allocations' words from the input words' `malloc` on: `log2` of the memory's length at `2144(%rsp)`, all
`36` output `Vec`s. -/
def wS2I : List Write := wS2 true true ++ [⟨0, 2152, 8, .var 100⟩] ++ wOut 36

/-- The words from the input blocks on: the output words at `72(%rsp)` and the input words at `896(%rsp)`. -/
def wS2U : List Write := wS2I ++ [⟨0, 80, 8, .ptr rD 0⟩, ⟨0, 904, 8, .ptr (rD + 1) 0⟩]

/-- **After the input words' `malloc`** (622): RAX the block (ghost 99), null on a failed `malloc`. -/
def c622 : Cut2 := cutS2 622 (regsL ++ [(.rax, .var 99)]) wS2I true false 0

/-- **The input words' block not null** (625): RAX region `rD + 1`, the output words at `72(%rsp)`. -/
def c625 : Cut2 :=
  cutS2 625 (regsL ++ [(.rax, .ptr (rD + 1) 0)]) (wS2I ++ [⟨0, 80, 8, .ptr rD 0⟩]) true true 640

/-- The unrolled input blocks' `malloc`s' return directives. -/
def retsU : List Nat :=
  [640, 648, 655, 662, 669, 676, 683, 690, 697, 705, 712, 719, 726, 733, 740, 747, 754, 761, 768, 775, 782, 789,
    796, 803, 810, 817, 824]

/-- **After input block `j`'s `malloc`**: RAX the block (ghost `137 + j`), RBX the input words. -/
def cU (j : Nat) : Cut2 :=
  cutS2 (retsU.getD j 0) (regsL ++ [(.rax, .var (137 + j)), (.rbx, .ptr (rD + 1) 0)])
    (wS2U ++ wIn j) true true (retsU.getD (j + 1) 0)

/-- **The allocations' end** (829): every `Vec` of the output and input words, RBX the input words, R13 `2^steps`. -/
def c829 : Cut2 := cutS2 829 [(.rbx, .ptr (rD + 1) 0), (.r13, .var 96)] (wS2U ++ wIn 27) true true 0

/-- The allocations' cuts' directives. -/
def cutsS2 : List Nat := [534, 574, 578, 580, 607, 610, 622, 625, 829] ++ retsU ++ stopSites

/-- The targets of the walks. -/
def tgt339 : Nat → Option Cut2
  | 534 => some c534
  | 574 => some c574
  | _ => none

def tgt534 : Nat → Option Cut2
  | 574 => some c574
  | _ => none

def tgt574 : Nat → Option Cut2
  | 578 => some c578
  | _ => none

def tgt578 : Nat → Option Cut2
  | 580 => some c580
  | _ => none

def tgt580 : Nat → Option Cut2
  | 607 => some (cL 0)
  | _ => none

def tgt622 : Nat → Option Cut2
  | 625 => some c625
  | _ => none

def tgt625 : Nat → Option Cut2
  | 640 => some (cU 0)
  | _ => none

def tgtL (k : Nat) : Nat → Option Cut2
  | 610 => some (cR k)
  | _ => none

def tgtR (k : Nat) : Nat → Option Cut2
  | 607 => some (cL (k + 1))
  | 622 => some c622
  | _ => none

def tgtU (j : Nat) : Nat → Option Cut2 := fun i =>
  if i = 829 then some c829 else if retsU.getD (j + 1) 0 = i then some (cU (j + 1)) else none

end

end ProverAsm.Layout.X64.Build
