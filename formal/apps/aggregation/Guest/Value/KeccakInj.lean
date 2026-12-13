/-
  Guest.Value.KeccakInj

  Two `KECCAK`s that write the same thirteen output cells read the same input.
-/

module

public import Guest.Core
import Guest.Value.KeccakLayout
import Zkvm.Piop.Keccak.Inj

/-!
# Equal outputs, equal inputs

* `cellsOfState_injective`: the thirteen cells of a state, in either layout, hold all its `25`
  lanes (`limb_cellsOfState`), so they determine it.
* `keccakHolds_outAll_input_eq`: two `KECCAK`s writing all thirteen cells (`outAll`, no placed
  write) in the same layout, to the same words, read the same input, since Keccak-f[1600] is
  injective (`keccakF1600_injective`).
-/

open LeanVM.Parameters LeanVM.Semantics
open Common Common.Parameters

public section

namespace LeanVM.Guest.Value.Keccak

/-- **The thirteen cells of a state determine it**, in either layout. -/
theorem cellsOfState_injective {s s' : KeccakState} {odd : Bool}
    (h : ∀ c : Fin 13, cellsOfState s odd c = cellsOfState s' odd c) : s = s' := by
  have hl : ∀ l : Fin 25, Keccak.lane s l = Keccak.lane s' l := fun l ↦ by
    rw [← lane_ofLane (Keccak.lane s l), ← limb_cellsOfState s odd l, h,
      limb_cellsOfState s' odd l, lane_ofLane]
  apply Vector.ext
  intro i hi
  rw [← Protocol.KeccakGkr.lane_eq s hi, ← Protocol.KeccakGkr.lane_eq s' hi]
  exact hl ⟨i, hi⟩

end LeanVM.Guest.Value.Keccak

namespace LeanVM.Guest.Core

/-- The thirteen cells a `KECCAK` without a placed write writes under `outAll`. -/
theorem KeccakWrites.outAll {f : KeccakFlags} {output : KeccakState} {outs : List E}
    (hp : f.place = none) (ha : f.outAll = true) (h : KeccakWrites f output outs) :
    ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState output f.outOdd c := by
  simp only [KeccakWrites, hp] at h
  intro c
  exact h c (by simp [KeccakFlagBits.written, ha])

/-- **Two `KECCAK`s writing the same thirteen cells read the same input**: both write all thirteen
(`outAll`, no placed write), in the same layout. -/
theorem keccakHolds_outAll_input_eq {f f' : KeccakFlags} {ins ins' outs : List E}
    (hp : f.place = none) (hp' : f'.place = none) (ha : f.outAll = true) (ha' : f'.outAll = true)
    (ho : f'.outOdd = f.outOdd) (h : KeccakHolds f ins outs) (h' : KeccakHolds f' ins' outs) :
    ∃ s, keccakInput f (cellsOf ins) = some s ∧ keccakInput f' (cellsOf ins') = some s := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨s', hs', hw'⟩ := h'
  have hw := KeccakWrites.outAll hp ha hw
  have hw' := KeccakWrites.outAll hp' ha' hw'
  rw [ho] at hw'
  have e : s' = s := Protocol.KeccakGkr.keccakF1600_injective
    (Value.Keccak.cellsOfState_injective fun c ↦ by rw [← hw' c, hw c])
  exact ⟨s, hs, e ▸ hs'⟩

end LeanVM.Guest.Core

end
