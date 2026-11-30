module

public import X86.Auto.Cuts
public import X86.Code.F.Stable_parallel_fold_reduce_e8bfc546
public import X86.Code.Loc.Stable_parallel_fold_reduce_e8bfc546
public import X86.Code.F.Stable_parallel_map_collect_0e1715cd
public meta import X86.Code.F.Stable_parallel_fold_reduce_e8bfc546
public meta import X86.Code.Loc.Stable_parallel_fold_reduce_e8bfc546
public meta import X86.Code.F.Stable_parallel_map_collect_0e1715cd
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `fold_reduce` for `find_first` (`Stable_parallel_fold_reduce_e8bfc546`): the skeleton

Named values: the buffer `ptr` (19), its length (20) and capacity (21), the header's words `map_collect` wrote; the
slot `j` (22, born at the loop's head), the accumulated tag (23) and index (24), slot `j`'s address (25). Heap range:
the buffer, `16 len` bytes.
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

def mcL : Label := X86.Code.F.Stable_parallel_map_collect_0e1715cd.sym

/-- The buffer. -/
def buf : Sym × Sym := (.var 19, .bin .shl .W64 (.var 20) (.lit 4))

/-- The buffer's end. -/
def endX : Sym := .bin .add .W64 (.var 19) (.bin .shl .W64 (.var 20) (.lit 4))

auto_cut cE := entryCut code jumps 112 [] []

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 112
  entry := cE
  named := []
  cuts := [.callRet (callAt code locFiles locs mcL) [] none [] [(0, 48, 19), (0, 56, 20), (0, 40, 21)],
    .heapAdd 1 buf,
    .head 0 (some [buf]) [(22, .var 19), (23, .lit 0), (24, .var 14)] [] [endX, .var 19]]

auto_cuts [cC, cB, cH0] := sk

/-- The loop's head: the slot pointer (RDX) is `22`, not `ptr` (both `ptr` at the first edge, where `withForms` takes
the form `ptr` that RDI needs); the header's pointer word and the saved R14 are `ptr` and the entry's R14, not the
born `22` and `24` they equal at the first edge. -/
def fixW (w : Write) : Write :=
  if w.off == 48 then ⟨w.r, w.off, w.n, .var 19⟩ else if w.off == 104 then ⟨w.r, w.off, w.n, .var 14⟩ else w

def cH : Cut2H :=
  { cH0 with regs := cH0.regs.map (fun q => if q.1 == .rdx then (.rdx, .var 22) else q), words := cH0.words.map fixW }

/-- From the head: the slot carved, the join after the index's conditional move (`.L_5`), back from `free`. -/
def skL : Skel where
  code := code
  jumps := jumps
  fsz := 112
  entry := cH
  named := [(19, .var 19), (20, .var 20), (21, .var 21), (22, .var 22), (23, .var 23), (24, .var 24)]
  heap := [buf]
  cuts := [.carve 0 25 (.var 22) 16 0,
    .stop (labelAt code ".LStable_parallel_fold_reduce_e8bfc546_5") (some [buf]) [] [(25, 16, 0)] [endX, .var 19]]

auto_cuts [cS, cJ0] := skL

/-- The join: the index (R14) is `26`, the slot's or the accumulated one (its two edges differ there); RDX the
slot's base (`25`), read through it. -/
def cJ : Cut2H :=
  { cJ0 with regs := (cJ0.regs.filter (·.1 != .r14)).map (fun q => if q.1 == .rdx then (.rdx, .var 25) else q) ++
    [(.r14, .var 26)] }

/-- From the join: the loop's exit (`.L_6`, the tag 27 born there), back from `free`. -/
def skF : Skel where
  code := code
  jumps := jumps
  fsz := 112
  entry := cJ
  named := [(19, .var 19), (20, .var 20), (21, .var 21), (22, .var 22), (23, .var 23), (25, .var 25), (26, .var 26)]
  heap := [buf]
  cuts := [.stop (labelAt code ".LStable_parallel_fold_reduce_e8bfc546_6") (some [buf])
      [(27, .bin .or .W64 (.var 23) (.load 1 0 8))] [] [.var 19],
    .call 1 [] (some [])]

auto_cuts [cX, cF] := skF

end

end X86.Auto.FR
