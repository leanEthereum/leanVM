/-
  LeanVM.Guest.B1.Fs.PlainRoundC

  `plain_round` complete, placed, within its frame: from a run of the sponge's state and the
  round's two stream words, it returns a pointer to the run of the state after its squeeze.
-/

module

public import LeanVM.Guest.B1.Fs.PlainRound
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Core.Memory.Atoms

/-!
# `plain_round`, placed

Its body is straight, without a `HeapBuf`, its one frame run the permutation's thirteen outputs
from `.n 31`, its pointer `.n 47` returned first through `.n 48`. Its relation is its meaning
(`plain_round_holds`), which a memory holding the input state's run, the two words and the output
run satisfies, so `LeanPcs.completeAtFBT_of_runLeaf` places it.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- `plain_round`'s atoms. -/
noncomputable def prAtoms : List Atom := ((straightBody (fn% «plain_round»).body).getD ([], [])).1

theorem pr_straight : straightBody (fn% «plain_round»).body =
    some (prAtoms, [.n 48, .n 51, .n 57, .n 58]) := rfl

theorem pr_params : (fn% «plain_round»).params = [.n 0, .n 1, .n 2] := rfl

theorem pr_runs : runs (prAtoms.map Ev.atom) = [(.n 31, 13)] := rfl

theorem pr_addrs : addrs (prAtoms.map Ev.atom) = [(.n 47, .n 31)] := rfl

theorem pr_copy : prAtoms[35]? = some (.copy (.n 48) (.n 47)) := rfl

theorem pr_frame : Atom.frameAddr (.n 47) [.n 31, .n 32, .n 33, .n 34, .n 35, .n 36, .n 37, .n 38, .n 39,
    .n 40, .n 41, .n 42, .n 43] ∈ blockAtoms (fn% «plain_round»).body :=
  List.mem_of_getElem? (i := 34) (by rfl)

theorem pr_loads (σ : Val) : loadAddrs σ (prAtoms.map Ev.atom) =
    [(σ (.n 1)).limb 0 * addressOfIndex 0, (σ (.n 1)).limb 0 * addressOfIndex 1,
      (σ (.n 0)).limb 0 * addressOfIndex 8, (σ (.n 0)).limb 0 * addressOfIndex 9,
      (σ (.n 0)).limb 0 * addressOfIndex 10, (σ (.n 0)).limb 0 * addressOfIndex 11,
      (σ (.n 0)).limb 0 * addressOfIndex 12] := rfl

end
end LeanVM.Guest.B1
