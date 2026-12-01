module

public import X86.Auto.BornInfer
public import X86.Code.F.Fors_fors_recover_532f93ae
public import X86.Code.F.Hash_th_f887c0e6
public import X86.Code.F.Keccak256_path_fold_ec9af614
public import X86.Code.Loc.Fors_fors_recover_532f93ae
public meta import X86.Code.F.Fors_fors_recover_532f93ae
public meta import X86.Code.F.Hash_th_f887c0e6
public meta import X86.Code.F.Keccak256_path_fold_ec9af614
public meta import X86.Code.Loc.Fors_fors_recover_532f93ae
public meta import X86.Sym
public meta import X86.Auto.BornInfer

/-!
# `fors_recover` of `lean_sphincs_hints` (`Fors_fors_recover_532f93ae`): the skeleton

The 24 trees' loop: `th` of the leaf, `path_fold` of the leaf over the tree's path (the hints at R9 as the visitor),
the root stored in the roots array, then `th` over the roots. Regions: `rsi` the seed (1), `rdi` the output (2),
`rcx` the leaves (3), `r8` the opening (4), `r9` the hints' header (5). The counter `c` (18, born at the head)
bounds the indexed loads and stores.
-/

namespace X86.Auto.FRecC

open X86 X86.Sym X86.Cfg X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

/-- The output is the one entry region; the leaves, the opening and the seed are heap ranges, the hints' header and
cells outer bytes (erased at the entry). -/
def regs : List (Nat × Nat) := [(5, 16)]

def heapN : List (Sym × Sym) := [(.var 2, .lit 192), (.var 8, .lit 4224), (.var 4, .lit 16)]

/-- The opening's tree `c` (`r12`), the roots array's slot `c` (`r13`), the leaf `c`'s address. -/
def openX : Sym := .bin .add .W64 (.var 8) (.bin .mul .W64 (.var 18) (.lit 176))
def rootX : Sym := .bin .add .W64 (.ptr 0 128) (.bin .mul .W64 (.var 18) (.lit 16))
def leafX : Sym := .bin .add .W64 (.var 2) (.bin .mul .W64 (.var 18) (.lit 8))

def cE : Cut2H := { entryCut code jumps 560 regs with heap := heapN }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 560
  entry := cE
  named := []
  heap := heapN
  regions := regs
  dirty := [(1, 0, 16)]
  locs := [(0, [(.rbp, .var 18), (.r12, openX), (.r13, rootX)], [])]
  unlocs := [(0, [.r14, .rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15])]
  bounds := [19, 22, 41, 53].map fun i => (i, .var 18, 24)
  cuts := [.head 0 none [(18, .lit 0)] [] [openX, rootX],
    .stop 22, .carve 2 19 leafX 8 0,
    .callRet (callAt code locFiles locs X86.Code.F.Hash_th_f887c0e6.sym "" 0 0) [],
    .callRet (callAt code locFiles locs X86.Code.F.Keccak256_path_fold_ec9af614.sym) [] none []
      [(0, 96, 30), (0, 104, 31)],
    .callRet (callAt code locFiles locs X86.Code.F.Hash_th_f887c0e6.sym "" 0 1) []]

/- The cut after `path_fold` returns to the key's `th` (78): the unbounded walk `retOf` makes cannot place the roots'
indexed store, so its return directive is set by hand. -/
auto_cuts_from [cH, cS, cC, cL, cP, cK] :=
  (autoCuts (sk.autoBorn 20)).map fun c => if c.i == 53 then { c with ret := 78 } else c

end

end X86.Auto.FRecC
