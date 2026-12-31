/-
  LeanVM.Guest.B1.Sig.SphincsHonestKey

  The FORS key's rows hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestFors

/-!
# The FORS key's rows, honestly

The FORS key hashes `P ‖ ADRS ‖ roots` (`shKeyInput`) in three blocks (`spForsKey`), over the stream
that the trees' top nodes write (`roots_cells`). At the honest words the stream is
`Prover.keyStream`'s, the states are those of the input's blocks and the output is the FORS key, which
the bottom layer signs.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value.Keccak

@[expose] public section

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-- **The FORS key's rows hold.** -/
theorem forsKey_sat : Cmd.SatList rd (sphHonest pk m σ rd bb p) spForsKey := by
  refine streamHash_hinted (values := shRoots pk m σ) streamOk_17 (by simp [shRoots, Sphincs.forsTreeCount]) ?_
    (thPre_adr length_shP (type := Sphincs.OverPermutation.AddressType.forsRoots) (by norm_num) shTree_lt
      (by decide) (by norm_num) rho_c0 rho_tr wordN_zero)
    (fun _ => rfl) (fun _ => rfl) rfl
  intro v hv
  obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hv
  exact length_forsAt 10

end
end LeanVM.Guest.B1.Sig
