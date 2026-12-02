module

public import LeanCircuitFormal.Xmss.Inventory
public import LeanCircuitFormal.Xmss.Lookups.Calls

/-!
# The bus's links: lookups, wires and Keccak calls
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

/-- The bus facts of a satisfying witness. -/
theorem Ctx.busFacts {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness} (h : Ctx c pi w) :
    BusFacts c pi w where
  sat := h.sat
  keccakChannels := h.keccakChannels
  publicChannel := h.publicChannel
  mem_pushes := h.mem_pushes
  pull_chains := h.pull_chains
  pull_leaf := h.pull_leaf
  pull_sig := h.pull_sig
  pull_path := h.pull_path
  pull_claims := h.pull_claims
  pull_stmt := h.pull_stmt
  chainsRow := h.chainsRow
  leafRow := h.leafRow
  pathRow := h.pathRow
  claimsRow := h.claimsRow
  discipline := h.discipline

/-- **A satisfying witness's cells are linked.** -/
theorem Ctx.links {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness} (h : Ctx c pi w) :
    Links w.cell pi :=
  h.busFacts.links

end LeanCircuitFormal.Xmss

end
