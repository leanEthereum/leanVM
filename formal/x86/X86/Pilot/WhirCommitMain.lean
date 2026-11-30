module

public import X86.Pilot.WhirCommitA2
public import X86.Pilot.WhirCommitRest

/-!
# `stable_pcs::whir::commit_words`: the contract

`spec`: placed anywhere, `commit_words` meets `Pre`/`Post`, given the contracts of `memcpy` and `keccak_f` and the
three steps past the hasher still stated as hypotheses (`PBOk`, `PCOk`, `PDOk`, `WhirCommitRest`). The entry and the
keccak loop are proved (`entry`, `kTurn`, `kBack`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Code.F.Whir_commit_words

@[expose] public section

variable [XHost] [AllocModel]

/-- **The contract**, the steps past the hasher as hypotheses. -/
theorem spec {SX k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post) (hSX : 296 ≤ SX) (hb : PBOk SX k) (hc : PCOk SX k)
    (hd : PDOk SX k) : Spec (Host.addrOf k) (Pre SX) (Post SX) :=
  spec_of (entry hp hmc hSX) (kTurn hp hkf hSX) (kBack hp hmc hSX) (rest_of hb hc hd)

end

end X86.Pilot.WhirCommit
