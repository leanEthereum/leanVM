module

public import X86.Auto.Cuts
public import X86.Code.F.Stable_parallel_map_collect_b9b798d7
public import X86.Code.Loc.Stable_parallel_map_collect_b9b798d7
public meta import X86.Code.F.Stable_parallel_map_collect_b9b798d7
public meta import X86.Code.Loc.Stable_parallel_map_collect_b9b798d7
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `map_collect` for `g_powers` (`Stable_parallel_map_collect_b9b798d7`): the skeleton

`map_collect(n, f)`: `Vec::with_capacity(n)` (`malloc(8 n)`, the dangling `8` for `n = 0`), the task's data on the
stack (the buffer's pointer), `dispatch(n, task, data)`, the length set. Named values: `n` (18), the block (19).
Cuts: back from `malloc` (the block a heap range), the block given back to the outer bytes, back from `dispatch`,
the `n = 0` path (the dangling pointer).
-/

namespace X86.Auto.MCGPow

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_map_collect_b9b798d7

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 4)]

/-- The block, `8 n` bytes. -/
def blk : Sym × Sym := (.var 19, .bin .mul .W64 (.var 18) (.lit 8))

/-- The `n = 0` path's label: a cut there, so the entry's walk reaches one call (`malloc`). -/
def zL : Nat := labelAt code ".LStable_parallel_map_collect_b9b798d7_1"

auto_cut cE := entryCut code jumps 32 [(5, 24)] [zL]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 32
  entry := cE
  named := named
  regions := [(5, 24)]
  dirty := [(1, 0, 24)]
  cuts := [.callRet (callAt code locFiles locs "malloc") [(.rax, 19)] (some [blk]), .heapDrop 1,
    .call 2 [], .stop zL]

auto_cuts [cA, cB, cD, cZ] := sk

end

end X86.Auto.MCGPow
