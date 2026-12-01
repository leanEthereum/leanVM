module

public import X86.Auto.Cuts
public import X86.Code.F.Keccak256_path_fold_f50d39a1
public import X86.Code.F.Hash_th_f3ef5305
public import X86.Code.Loc.Keccak256_path_fold_f50d39a1
public meta import X86.Code.F.Keccak256_path_fold_f50d39a1
public meta import X86.Code.F.Hash_th_f3ef5305
public meta import X86.Code.Loc.Keccak256_path_fold_f50d39a1
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `keccak256::path_fold` (leanXMSS's `layer_root`): the skeleton

The loop over the 16 path entries `z`, `th` called on the two children. Named values: the turn `z` (18, born at the
head), the path's element `z` (19, carved from the path's range, read before the call).
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Code.F.Keccak256_path_fold_f50d39a1

@[expose] public section

/-- The path's element `z`, `path + 16 z`. -/
def pathX : Sym := .bin .add .W64 (.var 2) (.bin .mul .W64 (.var 18) (.lit 16))

/-- The entry: the frame (168 bytes: its base 16-byte aligned for the vector moves), the leaf's block, the output. -/
def cE : Cut2H := entryCut code jumps 168 [(4, 16), (5, 16)] (align := 4)

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 168
  entry := cE
  named := []
  heap := [(.var 2, .lit 256)]
  regions := [(4, 16), (5, 16)]
  dirty := [(1, 0, 16)]
  align := 4
  locs := [(0, [(.rbp, .bin .add .W64 (.var 18) (.lit 1))], [])]
  cuts := [.head 0 none [(18, .lit 0)] [] [pathX], .carve 1 19 pathX 16 0,
    .callRet (callAt code locFiles locs X86.Code.F.Hash_th_f3ef5305.sym) []]

auto_cuts [cH, cS, cC] := sk

end

end X86.Auto.Pfx
