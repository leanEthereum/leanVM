/-
  LeanVM.Guest.B1.Main.MainGoals

  `main`'s honest oracle and words on an honest run, which its callees' placed completeness reads
  (`hLmain`).
-/

module

public import LeanVM.Guest.B1.Main.MainHonest
public import LeanVM.Guest.Data.NameStrings

open EthLib.Cryptography.Hash.Keccak (Lanes4)

/-!
# `main`'s callees on an honest run

`hm`, `hLmain`: `main`'s honest oracle and words at `fp` (its buffers `hOwn`, then
`exponent_tables`' table).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (CompleteAtD Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (seed : Lanes4) (s : NodeStatement)
  (w : NodeWitness)

/-- `main`'s honest oracle at `fp`. -/
abbrev hm : MainIn := (hData seed s w).toIn fs fp

/-- **`main`'s honest words at `fp`**: its buffers, then `exponent_tables`' table. -/
abbrev hLmain : B1.Main.Layout :=
  bufL (fp + fs fn_idx% «main») (mSizes (hData seed s w)) (hOwn seed s w) ++ etL (hData seed s w) fs fp

end
end LeanVM.Guest.B1.Main
