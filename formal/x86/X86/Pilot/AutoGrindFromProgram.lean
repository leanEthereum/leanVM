module

public import X86.Auto.GrindFrom
public import X86.Pilot.AutoFindFirstProgram

/-!
# `grind_from::<Sequential>` in the program (X86/Auto)

`Grind_from_9406dc17` (`FiatShamirState::grind_from(bits, 0)` as `grind` calls it), its contract as views
(`Auto.GrindFrom.PreV`/`PostV`): `Some(n)` for the least passing nonce and the state `Ground` describes. Its callees
by their program theorems: `memcpy`, `absorb` (`fsAbsorb`), `first_nonce`, `find_first` (`findFirstV`) and
`keccak_f` (`keccak256KeccakF`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`grind_from::<Sequential>`**, its contract as views. -/
theorem grindFromV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_from_9406dc17.offset) Auto.GrindFrom.PreV Auto.GrindFrom.PostV :=
  Auto.GrindFrom.spec (X86.Code.F.Grind_from_9406dc17.placed h) (memcpy h)
    (Spec.at_entry (X86.Code.F.Absorb_b294ecf2.placed h) X86.Code.F.Absorb_b294ecf2.entry_at (fsAbsorb h))
    (Spec.at_entry (X86.Code.F.Lanes_first_nonce_b25aaf49.placed h) X86.Code.F.Lanes_first_nonce_b25aaf49.entry_at
      (firstNonce h))
    (Spec.at_entry (X86.Code.F.Find_first_c2cd4347.placed h) X86.Code.F.Find_first_c2cd4347.entry_at (findFirstV h))
    (Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
      (keccak256KeccakF h))

end

end X86.Pilot
