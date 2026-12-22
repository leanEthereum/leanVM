module

public import ProverAsm.Witness.X64.Tramp.Run.Facts

/-!
# A trampoline's runtime, tracked through its run

A trampoline that allocates (`calloc`) and frees its own blocks keeps the runtime in a state its
contract can state at the return (`RtStep`): `RtNow` is that state at a point of the run, from the
runtime `σ0` with the workers' scratches holding `lines` at the entry `m0`, with the trampoline's
live blocks `bs` on top of the entry's.

- `RtNow.frame`: a write off the runtime keeps it.
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime now**: at some `σ` in memory, the workers' scratches in place, the live blocks the
entry's and `bs` (the trampoline's allocations), and the runtime owning only what it owned at the
entry or what was not data memory then. -/
def RtNow (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (σ0 : RtState) (m0 : MachineData)
    (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ σ : RtState, RtAt rt σ d ∧ TlsScratch σ T tbs off lines d ∧ σ.live = bs ++ σ0.live ∧
    ∀ p, σ.own p → σ0.own p ∨ Unm m0 p

variable {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {lines : Nat → BitVec 64 × Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The runtime survives a write off it**: a change of memory, keeping mapped memory mapped, in
bytes that are not the runtime's at the entry, were data memory then, are no GOT slot's and in no
worker's scratch. -/
theorem RtNow.frame {bs : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : RtNow rt T tbs off lines σ0 m0 bs d) (hk : Kept d d') {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ σ0.own p ∧ ¬ Unm m0 p ∧ OffRt σ0 T tbs off lines p) :
    RtNow rt T tbs off lines σ0 m0 bs d' := by
  obtain ⟨σ, hrt, htls, hlive, hown⟩ := h
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp ho ↦ by
    rcases hown p ho with h | h
    · exact (hW p hp).1 h
    · exact (hW p hp).2.1 h
  refine ⟨σ, ⟨rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun h ↦ notOwn p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi h ↦ (hW _ h).2.2.2.1 l hl i hi (Run.inRange_one.mpr rfl)⟩,
    fun i hi ↦ ⟨(htls i hi).1.of_sameOutside hk hs fun j hj _ h ↦ (hW _ h).2.2.2.2 i hi
      (Or.inl (by
        rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        simp only [scratchCellBytes] at hj ⊢
        omega)), (htls i hi).2.1, (htls i hi).2.2.1, (htls i hi).2.2.2⟩, hlive, hown⟩

end

end

end ProverAsm.Witness.X64.Tramp
