module

public import X86.Auto.BornInfer
public import X86.Code.F.Keccak256_path_fold_ec9af614
public import X86.Code.F.Hash_th_f887c0e6
public import X86.Code.F.Push_e369d0fd
public import X86.Code.Loc.Keccak256_path_fold_ec9af614
public meta import X86.Code.F.Keccak256_path_fold_ec9af614
public meta import X86.Code.F.Hash_th_f887c0e6
public meta import X86.Code.F.Push_e369d0fd
public meta import X86.Code.Loc.Keccak256_path_fold_ec9af614
public meta import X86.Sym
public meta import X86.Auto.BornInfer

/-!
# `keccak256::path_fold` of `fors_recover` with the hint pusher (`Keccak256_path_fold_ec9af614`): the skeleton

`PfForsCuts`' skeleton with the leaf's block dirty (`th` writes it: `dirty := [(1, 0, 16)]`). One turn `z` (18, born
at the head): the path's element `z` (19, an element region of the head, `rcx`), `malloc(32)` (26; the block carved as
27), `Hints::push`, the words `c` and `idx` the node closure reads through the env's pointers (22, 23; each reloaded
from the frame after the call, so each a `.stop` after its reload and a carve), then `th`. The registers dead at the
head (the entry's coincidences) are `unlocs`. `Skel.autoBorn` names what the templates would drop: the counter `9 - z`
(`r14`, 32, a literal at the first edge), the path's pointer the frame keeps across `malloc` (19), `c << (9 - z)` in
RCX at the `.stop` (33). The frame is 232 bytes (aligned for the vector moves), the callees'
RSP 8 above its base: the calls go by `At2H.mallocHL`/`At2H.callOJL` (`PfFCalls`).
-/

namespace X86.Auto.PfFC

open X86 X86.Sym X86.Cfg X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

def pathX : Sym := .bin .add .W64 (.var 2) (.bin .mul .W64 (.var 18) (.lit 16))

/-- Bit `z` of `s` clear: the leaf's block is the left child. -/
def bitC : SBool :=
  (SBool.cmp .bit .W64 (.var 3) (.un (.zext .W8) .W32 (.un .trunc .W32 (.bin .add .W64 (.var 18) (.lit 0))))).not

/-- The children's words kept in callee-saved registers across `malloc` (R13, R12, RBP, R15). -/
def bornC : List (Nat × Sym) :=
  [(28, .ite bitC (.load 1 0 8) (.load 4 0 8)), (29, .ite bitC (.load 1 8 8) (.load 4 8 8)),
    (30, .ite bitC (.load 4 0 8) (.load 1 0 8)), (31, .ite bitC (.load 4 8 8) (.load 1 8 8))]

def named : List (Nat × Sym) := [(21, .load 3 0 8), (22, .load 3 8 8), (23, .load 3 16 8)]

def heapN : List (Sym × Sym) := [(.var 2, .lit 160), (.var 21, .lit 16), (.var 22, .lit 8), (.var 23, .lit 8)]

def cE : Cut2H :=
  { entryCut code jumps 232 [(4, 16), (5, 16), (9, 24)] (align := 4) with
    heap := heapN.map fun p => (Skel.substV named p.1, Skel.substV named p.2) }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 232
  entry := cE
  named := named
  heap := heapN
  regions := [(4, 16), (5, 16), (9, 24)]
  dirty := [(1, 0, 16)]
  align := 4
  locs := [(0, [(.rbx, .bin .add .W64 (.var 18) (.lit 1)), (.rcx, .var 19)], [])]
  unlocs := [(0, [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13])]
  cuts := [.head 0 none [(18, .lit 0)] [(19, 16, 0), (22, 8, 2), (23, 8, 3)] [pathX],
    .callRet (callAt code locFiles locs "malloc") [(.rax, 26)] (some (heapN ++ [(.var 26, .lit 32)])) bornC,
    .carve 2 27 (.var 26) 32 4,
    .callRet (callAt code locFiles locs X86.Code.F.Push_e369d0fd.sym) [], .heapDrop 4,
    .stop 64, .carve 6 24 (.var 23) 8 3,
    .stop 67, .carve 8 25 (.var 22) 8 2,
    .callRet (callAt code locFiles locs X86.Code.F.Hash_th_f887c0e6.sym) []]

auto_cuts [cH, cM, cB, cP, cD, cR, cC, cR2, cI, cT] := sk.autoBorn 32

end

end X86.Auto.PfFC
