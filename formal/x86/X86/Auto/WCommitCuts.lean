module

public import X86.Auto.Cuts
public import X86.Code.F.Whir_commit_5f76cc46
public import X86.Code.Loc.Whir_commit_5f76cc46
public import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Code.F.Whir_commit_5f76cc46
public meta import X86.Code.Loc.Whir_commit_5f76cc46
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `stable_pcs::whir::commit` (`Whir_commit_5f76cc46`): the skeleton

No loop, no named value. The frame: three pushes (the pad, `lane_major`, `log_inv_rate`) and `commit_words`' return
address, 32 bytes. The caller's `ProverData` (RDI, 64 bytes) stays a region (1). One cut: back from `commit_words`.
-/

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Code.F.Whir_commit_5f76cc46

@[expose] public section

auto_cut cE := entryCut code jumps 32 [(5, 64)] []

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 32
  entry := cE
  named := []
  regions := [(5, 64)]
  dirty := [(0, 0, 32), (1, 0, 64)]
  cuts := [.callRet (callAt code locFiles locs X86.Code.F.Whir_commit_words_41efdcb8.sym) []]

auto_cuts [cA] := sk

end

end X86.Auto.WCommit
