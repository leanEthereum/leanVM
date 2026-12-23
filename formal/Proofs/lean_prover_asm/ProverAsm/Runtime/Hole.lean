module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The hole stays unmapped

A claim's run leaves the hole alone (`HoleKept`, which the trampoline's post `ClaimPost` states)
when each of its steps does: a walk, or a contract writing its pre's regions and the stack, writes
only bytes that are data memory (`HoleKept.of_sameOutside`, in `Runtime/Basic.lean` with
`HoleKept.refl` and `HoleKept.trans`), and each trusted runtime call's post states `HoleKept`.
`JobSpec.holeKept_of_steps` chains such steps (`HoleSteps`). Across the same
steps a hole with no byte of data memory stays so (`HoleUnmapped.of_kept`,
`HoleUnmapped.of_sameOutside`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- One step of a claim's run from `m` to `m'` that leaves the hole alone: a trusted call whose
post states `HoleKept`, or a walk or contract that changes only bytes that are data memory at `m`. -/
def HoleStep (m m' : MachineData) : Prop :=
  HoleKept m m' ∨ ∃ R : BitVec 64 → Prop, SameOutside m.dmem m'.dmem R ∧ ∀ p, R p → (m.dmem.get? p).isSome

/-- A run from `m` through the states `ms` to `m'`, each step a `HoleStep`. -/
def HoleSteps : MachineData → List MachineData → MachineData → Prop
  | m, [], m' => HoleStep m m'
  | m, x :: xs, m' => HoleStep m x ∧ HoleSteps x xs m'

theorem HoleStep.holeKept {m m' : MachineData} : HoleStep m m' → HoleKept m m'
  | .inl h => h
  | .inr ⟨_, hs, hR⟩ => HoleKept.of_sameOutside hs hR

/-- **A claim's run leaves the hole alone** (`ClaimPost`'s `HoleKept`) when each step does
(`HoleSteps`): its walks change only data memory, and each runtime call it makes is a trusted
contract whose post states `HoleKept`. -/
theorem JobSpec.holeKept_of_steps : ∀ {m : MachineData} {ms : List MachineData} {m' : MachineData},
    HoleSteps m ms m' → HoleKept m m'
  | _, [], _, h => HoleStep.holeKept h
  | _, _ :: _, _, ⟨h, hs⟩ => (HoleStep.holeKept h).trans (JobSpec.holeKept_of_steps hs)

/-- A byte of `n` mapped bytes from `a` is data memory. -/
theorem _root_.NativeRustcX64.Mapped.isSome_of_inRange {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) {p : BitVec 64} (hp : InRange a n p) : (d.get? p).isSome := by
  have := h _ hp
  rwa [show a + BitVec.ofNat 64 (p - a).toNat = p by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega]
    at this

/-- A byte of the `S'` bytes of stack below RSP, inside the `S` that `StackOk` maps, is data memory. -/
theorem _root_.NativeRustcX64.StackOk.isSome_of_scratch {m : MachineData} {S S' : Nat}
    (h : StackOk m S) (hle : S' ≤ S) {p : BitVec 64} (hp : scratch m S' p) : (m.dmem.get? p).isSome := by
  obtain ⟨h1, -, h3⟩ := h
  refine h3.isSome_of_inRange ?_
  unfold scratch InRange at hp ⊢
  have e : p - (rspOf m - BitVec.ofNat 64 S) =
      (p - (rspOf m - BitVec.ofNat 64 S')) + BitVec.ofNat 64 (S - S') := by
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (rspOf m).isLt; omega),
    Nat.mod_eq_of_lt (by have := (rspOf m).isLt; omega)]
  omega

/-- **The hole stays unmapped across a runtime call** that leaves it alone (`HoleKept`). -/
theorem HoleUnmapped.of_kept {m m' : MachineData}
    (h : HoleUnmapped m.dmem) (hk : HoleKept m m') : HoleUnmapped m'.dmem :=
  fun p hp => hk p hp (h p hp)

/-- **The hole stays unmapped across a change of data memory only**: a walk, whose writes are to
its regions, data memory (`Match.outside`, `Env.WFRo.mapped`), or a contract writing its pre's
regions and the stack. -/
theorem HoleUnmapped.of_sameOutside {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : HoleUnmapped d) (hs : SameOutside d d' R) (hR : ∀ p, R p → (d.get? p).isSome) :
    HoleUnmapped d' := fun p hp => by
  have h0 := h p hp
  rw [hs p fun hr => by have := hR p hr; rw [Option.isNone_iff_eq_none.mp h0] at this; cases this]
  exact h0

end

end ProverAsm.Runtime
