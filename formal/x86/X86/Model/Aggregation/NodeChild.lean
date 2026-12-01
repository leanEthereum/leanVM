module

public import X86.Pilot.NodeAggCallees
public import X86.Pilot.NewCall0CModel

/-!
# `__aggregate_with`'s child task: the model

The pool's arm for child `i` (`crates/aggregation/src/node.rs`, the closure `P::map_collect` runs):
```
let summary = verifier::replay_unchecked(guest.stacked_bytecode().len(), guest.fiat_shamir_iv(), &pi, proof)
    .map_err(|_| AggregateError::InvalidChild)?;
let fresh: Vec<F128> = summary.bytecode_point.iter().copied().map(from_scalar).collect();
Ok((fresh, gen_verify(kbc, proof, &summary)?))
```
over the values `Fns.witC` takes: the stacked bytecode's length, the IV's 32 bytes, `kbc`, `public_inputs[i]`'s two
elements, the child's proof (`ProofV`).

The binary's arm is proved over `NewCall0CModel.chRes m i`, which reads its inputs in memory (the stream, the proof's
openings, the guest's words, the statement) and the image's tables (`derive_config`'s, `layout_of`'s, `g_pow`'s).
`childTask` is `chRes` on a machine that holds the values (`Holds`: the image loaded, the slot's ranges mapped, the
values read there), chosen, `none` where none holds them (as `NewCall0AdWit.witXc`). Two obligations follow:
- x86 (`ChCongr`): `chRes` agrees on two machines holding the same values; then `childTask` of a machine's values is
  its `chRes` (`childTask_eq`), and `NodeChildCongr` gives the node's task contract `TaskH` for the child slots.
- pin: on every machine that holds a child's values, `chRes` is `formal/`'s `childOf` (no congruence needed: the
  choice is such a machine), and some machine holds an accepted child's values (`X86Bridge.Pin` `PinChild`).
-/

namespace X86.Model.Aggregation.Node

open X86 X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.ADCallees
open X86.Pilot.NewCall0Model (cw)
open X86.Pilot.NewCall0CModel (chRes)

@[expose] public section

section
variable [XHost]

/-- The ranges child slot `i` reads: the guest's words, `kbc`, the statements' header, the statement, the child's
entry, its proof (`TaskH.rdI` at a child slot). -/
def chRd (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) :=
  (TaskH.gA m, 160) :: (cw m 40, 8) :: (cw m 8, 24) :: (TaskH.piA m i, 32) :: (TaskH.chA m i, 160) ::
    proofFoot m.dmem (TaskH.prA m i)

/-- **A machine holding child slot `i`'s inputs**: the image loaded, the slot's ranges mapped, and in them the
bytecode length `nT`, the IV `iv`, `kbc`, the statement `pi` and the proof `pv` (the reads of `TaskH.resW`). -/
structure Holds (m : MachineData) (i nT : Nat) (iv : List UInt8) (kb : Nat) (pi : List V) (pv : ProofV) :
    Prop where
  img : X86.Code.ImageLoaded m
  rd : ∀ r ∈ chRd m i, Mapped m.dmem r.1 r.2
  nT : TaskH.nT m = nT
  iv : TaskH.ivT m = iv
  kb : TaskH.kbcT m = kb
  pi : elV m.dmem (TaskH.piA m i) 2 = pi
  pv : proofOf m.dmem (TaskH.prA m i) = pv

/-- The fresh point's elements: `c1 ++ c0` (`from_scalar`). -/
def fresh (r : List X86.Pilot.NewCall0CModel.E × List Strm) : List V × List Strm := (r.1.map fun e => e.2 ++ e.1, r.2)

open Classical in
/-- **The child task's model** (`Fns.witC`): `chRes` on a machine holding the values, `none` where none does. -/
noncomputable def childTask (nT : Nat) (iv : List UInt8) (kb : Nat) (pi : List V) (pv : ProofV) :
    Option (List V × List Strm) :=
  if h : ∃ p : MachineData × Nat, Holds p.1 p.2 nT iv kb pi pv then (chRes h.choose.1 h.choose.2).map fresh
  else none

/-- **The x86 side's obligation**: `chRes` reads only the values `Holds` names and the image, so two machines
holding the same values agree (the binary's labels as the program places them). -/
def ChCongr : Prop :=
  X86.Code.image.AtBinary → LabelsLow →
    ∀ (m m' : MachineData) (i i' nT : Nat) (iv : List UInt8) (kb : Nat) (pi : List V) (pv : ProofV),
      Holds m i nT iv kb pi pv → Holds m' i' nT iv kb pi pv → chRes m i = chRes m' i'

/-- **`childTask` of a machine's values is its `chRes`**, given the congruence. -/
theorem childTask_eq (hc : ChCongr) (hb : X86.Code.image.AtBinary) (hl : LabelsLow) {m : MachineData}
    {i nT : Nat} {iv : List UInt8} {kb : Nat} {pi : List V} {pv : ProofV} (h : Holds m i nT iv kb pi pv) :
    childTask nT iv kb pi pv = (chRes m i).map fresh := by
  have he : ∃ p : MachineData × Nat, Holds p.1 p.2 nT iv kb pi pv := ⟨(m, i), h⟩
  unfold childTask
  rw [dite_eq_left_of_eq_true (eq_true he), hc hb hl _ _ _ _ _ _ _ _ _ he.choose_spec h]

/-- **Where some machine holds the values**, `childTask` is `chRes` on one that does. -/
theorem childTask_of {nT : Nat} {iv : List UInt8} {kb : Nat} {pi : List V} {pv : ProofV}
    (he : ∃ p : MachineData × Nat, Holds p.1 p.2 nT iv kb pi pv) :
    ∃ p : MachineData × Nat, Holds p.1 p.2 nT iv kb pi pv ∧ childTask nT iv kb pi pv = (chRes p.1 p.2).map fresh :=
  ⟨he.choose, he.choose_spec, by unfold childTask; rw [dite_eq_left_of_eq_true (eq_true he)]⟩

/-- **A value of `childTask` comes from a machine holding the values.** -/
theorem childTask_isSome {nT : Nat} {iv : List UInt8} {kb : Nat} {pi : List V} {pv : ProofV}
    (h : (childTask nT iv kb pi pv).isSome) :
    ∃ p : MachineData × Nat, Holds p.1 p.2 nT iv kb pi pv ∧ (chRes p.1 p.2).isSome := by
  unfold childTask at h
  split at h
  · rename_i he
    refine ⟨he.choose, he.choose_spec, ?_⟩
    rwa [Option.isSome_map] at h
  · exact absurd h (by simp)

end

end

end X86.Model.Aggregation.Node
