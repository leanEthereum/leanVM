module

public import X86.Auto.FindFirst
public import X86.Pilot.Program

/-!
# `Sequential::find_first` for `grind_from` in the program (X86/Auto)

`Find_first_c2cd4347` (`(0..n).find(|&i| batch(w + i).is_some())`), its contract as views (`Auto.FindFirst.PreV`/
`PostV`): `Enc (firstIn pred 0 n)`, `pred` `FoldReduce.predV` over `first_nonce`'s `good`; `lanes::first_nonce` by its
program theorem (`X86.Pilot.firstNonce`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`Sequential::find_first`** in `grind_from`, its contract as views. -/
theorem findFirstV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Find_first_c2cd4347.offset) Auto.FindFirst.PreV Auto.FindFirst.PostV :=
  Auto.FindFirst.spec (X86.Code.F.Find_first_c2cd4347.placed h)
    (Spec.at_entry (X86.Code.F.Lanes_first_nonce_b25aaf49.placed h) X86.Code.F.Lanes_first_nonce_b25aaf49.entry_at
      (X86.Pilot.firstNonce h))

end

end X86.Pilot
