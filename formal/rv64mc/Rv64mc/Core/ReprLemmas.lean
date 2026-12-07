/-
  Rv64mc.Core.ReprLemmas

  Reading values through what a proof knows of memory, in the forms `rv_sym` computes addresses in:

  * an `E` slice in the heap through a frame without `out` (`EListAt.load`): element `j`'s limbs at `p + 16 j` and
    `p + 16 j + 8`;
  * a constant table of the static data (`DataRef.Words`): the words at a template's data reference, in every memory
    where `env.Static` holds, so a proof that reads a table takes its content as a hypothesis, as it takes a callee's
    contract, and depends on the content alone. The link step proves it from `env.data` (`DataRef.Words.of_data`).
-/

import Rv64mc.Core.Repr
import Rv64mc.Link.Basic
import Rv64mc.Tactic.Frame

namespace Rv64mc

open RiscvZkvm.Rv64

/-- **The data reference `d` holds the words `ws`** wherever the static data hold: word `k` at `d.hi + d.lo + 8 k`,
    the address the template's code computes. -/
def DataRef.Words (env : Env) (d : DataRef) (ws : List Word) : Prop :=
  ∀ m, env.Static m → ∀ k (h : k < ws.length), m.getMem (d.hi + d.lo + BitVec.ofNat 64 (8 * k)) = ws[k]

/-- Word `k` of a table, at the address `rv_sym` computes. -/
theorem DataRef.Words.get {env : Env} {d : DataRef} {ws : List Word} {m : MachineState} (hw : DataRef.Words env d ws)
    (hs : env.Static m) (k : Nat) (hk : k < ws.length) :
    m.getMem (d.hi + d.lo + BitVec.ofNat 64 (8 * k)) = ws[k] := hw m hs k hk

/-- Word `0` of a table, at the address `rv_sym` computes. -/
theorem DataRef.Words.get0 {env : Env} {d : DataRef} {ws : List Word} {m : MachineState} (hw : DataRef.Words env d ws)
    (hs : env.Static m) (hk : 0 < ws.length) : m.getMem (d.hi + d.lo) = ws[0] := by
  simpa using hw m hs 0 hk

/-- **Every table of `ts` is in `env.data`**, word `k` at its reference's address plus `8 k`: what the link step
    proves of a template's `tables` (written by `scripts/gen.py` for a template whose tables hold addresses, each
    address the term `L.<p>.hi + L.<p>.lo` of its target's field). -/
def DataRef.InData (env : Env) (ts : List (DataRef × List Word)) : Prop :=
  ∀ t ∈ ts, ∀ k (hk : k < t.2.length), (t.1.hi + t.1.lo + BitVec.ofNat 64 (8 * k), t.2[k]) ∈ env.data

section Saved3

variable {env : Env} {m : MachineState} {top ra s0 s1 : Word} (hlim : env.stackLimit.toNat + 24 ≤ top.toNat)
include hlim

end Saved3

end Rv64mc
