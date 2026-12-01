module

public import X86.Pilot.WhirCommitPDTJAt
public import X86.Pilot.WhirCommitPDMTA
public import X86.Spec.Kit
public import X86.Pilot.WhirCommitWalks
public import X86.Pilot.WhirCommitPDMFam
public import X86.Pilot.WhirCommitPDMHash
public import X86.Pilot.WhirCommitPBKit
public import X86.Pilot.AllocZeroed
public import X86.Pilot.WhirCommitPBFam
public import X86.Pilot.FromElemUsize
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym

/-!
# `top_layers`' dispatch entry: `TJF.At`

`at392`: at the dispatch of `New_call_26`, with `TB`, the runs (`RunsAt`), `butterfly`'s table and the closure's words
at `G + 336` (`self = G + 112`, `&layer = G + 312`, `&n_runs = G + 320`, the runs `q`, `2^g`, their count), the
family's entry facts `TJF.At` with the codeword's `8 len` bytes at `p` as the block.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.NC26Fam

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The family's accessors at the dispatch. -/
structure Ac (m d : MachineData) (p q : BitVec 64) : Prop where
  self : selfA d = G m + BitVec.ofNat 64 112
  lay : NC26Fam.layN d = (argsOf m).lir
  nr : nrN d = (argsOf m).nr
  cs : csA d = 2 ^ (argsOf m).tg
  gA : gA d = (argsOf m).tg
  n : nOf d = 2 ^ (argsOf m).lir * (argsOf m).nr
  rp : ∀ k < (argsOf m).rc, rpA d k = p + BitVec.ofNat 64 (8 * (argsOf m).rOff k)
  rl : ∀ k < (argsOf m).rc, rlA d k = (argsOf m).rLen k
  la : layA d = G m + BitVec.ofNat 64 312
  na : nrA d = G m + BitVec.ofNat 64 320
  rs : rsA d = q
  tot : totA d = (argsOf m).rc

end

end

end X86.Pilot.WhirCommit
