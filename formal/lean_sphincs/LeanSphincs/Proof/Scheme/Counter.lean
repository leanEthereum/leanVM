module

public import LeanSphincs.Proof.Scheme.Search

@[expose] public section

/-! The inputs of the counter search (`otsSign`): distinct for counters below `2^32`. -/

open OracleComp OracleSpec ENNReal

set_option maxRecDepth 10000

namespace leanSphincs.Completeness

variable [Params]

open Concrete Seeded

/-- The input the counter search hashes at counter `c`. -/
def encodeInput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (c : Nat) : HashInput :=
  tweakableHashInput parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 (BitVec.ofNat counterBits c))

theorem encodeInput_inj (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) {c c' : Nat}
    (hc : c < 2 ^ 32) (hc' : c' < 2 ^ 32)
    (h : encodeInput parameter lay tree leaf message c
      = encodeInput parameter lay tree leaf message c') : c = c' := by
  simp only [encodeInput, tweakableHashInput, List.append_assoc] at h
  have hpayload := List.append_cancel_left h
  have hpayload' := List.append_cancel_left hpayload
  exact counter_bytes_inj hc hc' (List.append_cancel_left hpayload')

end leanSphincs.Completeness
