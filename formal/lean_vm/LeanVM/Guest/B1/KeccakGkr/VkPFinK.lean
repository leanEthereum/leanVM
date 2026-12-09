/-
  LeanVM.Guest.B1.KeccakGkr.VkPFinK

  The kernel-checked facts about `verify_keccak`'s final check that its completeness reads.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkChecks
public import LeanVM.Guest.B1.KeccakGkr.VkVal
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.Exact.VkExact

/-!
# The final check's statements, checked

`vkFinPre`'s loads read through ten pointers at bounded offsets (`finLdB`) and none is a store;
`vkFinT` has no pins; `vkFinA` is atoms whose residual atoms are loads.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- A load of the final check: its pointer and its offset. -/
def finLdB : Atom → Bool
  | .load _ p off =>
    (p.idx == 683 && decide (off < 6)) || (p.idx == 1063 && off == 0) ||
      (p.idx == 69 && (off == 267 || off == 268 || (decide (270 ≤ off) && decide (off < 286)))) ||
      (p.idx == 8 && decide (off < 64)) || (p.idx == 1168 && decide (off < 6)) ||
      (p.idx == 7 && decide (off < 4)) || (p.idx == 682 && (off == 3 || off == 4)) ||
      (p.idx == 2421 && decide (off < 25)) || (p.idx == 59 && off == 0) ||
      (p.idx == 4 && decide (off < keccakOutputWords + keccakInputWords))
  | _ => true

/-- A load. -/
def isLoadB : Atom → Bool
  | .load .. => true
  | _ => false

theorem vkFinPre_lds : (atomsL vkFinPre).all finLdB = true := by decide +kernel

theorem vkFinPre_noSt : (atomsL vkFinPre).all (fun a ↦ !(isLoadB a && vkSt.contains a)) = true := by
  decide +kernel

theorem vkFinT_noPin : vkFinT.all (fun s ↦ !pinB s) = true := by decide +kernel

theorem vkFinA_atoms : vkFinA.all isAtom = true := by decide +kernel

theorem vkFinA_resid : (resid (atomsL vkFinA)).all isLoadB = true := by decide +kernel

end
end LeanVM.Guest.B1.VerifySub
