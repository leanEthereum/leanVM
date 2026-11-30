/-
  Guest.Functions.Main.MainGoalsClT

  The honest shape of `claim_list_digest`'s trees (`Budget.NodeHonest`).
-/

module

public import Guest.Functions.Main.MainGoalsF
public import Guest.Functions.Digest.ClaimListAt
public import Guest.AcceptableChild
public import Guest.Data.NameStrings

/-!
# `claim_list_digest`'s trees of honest shape

`clHonest n`: the honest shape of `claim_list_digest` on a list of `n` claims
(`Digest256/ClaimListAt.lean`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (CompleteAtDT Returns)
open LeanVM.Guest.Hints (claimCells)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-- **`claim_list_digest`'s honest shape** on `n` claims. -/
def clHonest (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n)

end
end LeanVM.Guest.Functions.Main
