/-
  LeanVM.Guest.B1.Sig.SpLayerChain

  `sp_layer`'s chains: a chain's end is its steps' hashes of its start.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.ChainRows

/-!
# `sp_layer`'s chains

Chain `i` from its digit `d < 15` (`slChain`) takes the steps `d` to `14` over the prefixes
`P ‖ ADRS(chain i, step j)`, the last writing the chain's end into the key's stream (`slEnd`). So the end
is `kWalk` of the start (`wotsChain_iff`), and leanSPHINCS's `chain` from the digit reaches it
(`sl_chain_end`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest
open LeanVM.Guest.Ref LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : LName → E} {i : ℕ}

/-- **A chain reaches its end**: from the value the signature carries at its digit, leanSPHINCS's
`chain` reaches the end the key reads. -/
theorem sl_chain_end {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpCells (ρ .c0) (ρ .t) P l tree leaf)
    (hi : i < 256) (hk : spDigit ρ i < 16) (hs : Cmd.SatList rd ρ (slChain i (spDigit ρ i))) :
    Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 P l tree leaf i (spChainValue ρ i) (spDigit ρ i) 15) =
      slEnd ρ i := by
  unfold spChainValue
  by_cases h15 : spDigit ρ i = 15
  · rw [ite_eq_left h15, h15]
    exact sp_chain_kWalk hc.len l tree leaf i 0 15 _ (length_streamValue _ _)
  · rw [ite_eq_right h15]
    have hd : spDigit ρ i < spSteps := by simp only [spSteps]; omega
    have h := ((wotsChain_iff (rd := rd) (ρ := ρ) (c0 := lv .c0) (tc := lv .t) (val := slVal i (spDigit ρ i))
      (st := fun k => lv (.st k)) (pre := fun j => P ++ HashSig.address l tree
        Sphincs.OverPermutation.AddressType.chain leaf i j) hd (fun j _ => (hc.row_chain hi j).1)
      (fun j _ => (hc.row_chain hi j).2)).mp hs).2.2
    have e := sp_chain_kWalk hc.len l tree leaf i (15 - spDigit ρ i) (spDigit ρ i) (wordValue (ρ (.start i)))
      (length_wordValue _)
    rw [show spDigit ρ i + (15 - spDigit ρ i) = 15 by omega] at e
    rw [streamCells_map] at h
    rw [e, slEnd, streamValue, show streamCells (fun k => ρ (.st k)) i = _ from h,
      cutValue_cutWords (streamCut_le i) (length_kWalk (length_wordValue _) _ _)]
    rfl

end
end LeanVM.Guest.B1.Sig
