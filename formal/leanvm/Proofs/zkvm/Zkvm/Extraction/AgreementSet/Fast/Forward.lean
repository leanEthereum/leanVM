module

public import Zkvm.Extraction.AgreementSet.Fast.Keys
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The permutation's answers, in the dictionary

The dictionary's table `tagFwd`: a forward query's input, packed, holds its answer's number plus
one. Read back by `fwdD`; a write answers at its input (`fwdD_set`). The replay books
`RpmVcv.fwdF0` into it (`ExtractL.lean`).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Semantics LeanVM.Protocol LeanVM.Ram Snark Cost.Ram Common

@[expose] public section

/-- The permutation table `tagFwd` answers. -/
def fwdD (d : Dict) (x : KeccakState) : Option KeccakState :=
  let v := d.get (tagKey tagFwd (packState x))
  if v = 0 then none else some (unpackState (v - 1))

theorem fwdD_set (d : Dict) (x x' y : KeccakState) :
    fwdD (d.set (tagKey tagFwd (packState x)) (packState y + 1)) x' =
      if x = x' then some y else fwdD d x' := by
  unfold fwdD
  rw [get_set_tagKey d (by decide) (by decide)]
  by_cases h : x = x'
  · subst h
    simp [unpackState_packState]
  · simp [packState_inj, Ne.symm h, h]

end

end LeanVM.Extraction.AgreementSet.Direct
