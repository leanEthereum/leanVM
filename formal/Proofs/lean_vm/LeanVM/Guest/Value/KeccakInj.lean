/-
  LeanVM.Guest.Value.KeccakInj

  Two `KECCAK`s that write the same thirteen output cells read the same input.
-/

module

public import LeanVM.Core
import LeanVM.Core.Value.KeccakLayout
import LeanVM.Protocol.Keccak.Inj

/-!
# Equal outputs, equal inputs

* `cellsOfState_injective`: the thirteen cells of a state, in either layout, hold all its `25`
  lanes (`limb_cellsOfState`), so they determine it.
* `keccakHolds_state_input_eq`: two `KECCAK`s writing all thirteen cells (`state`, no placed
  write) in the same layout, to the same words, read the same input, since Keccak-f[1600] is
  injective (`keccakF1600_injective`).
-/

open LeanVM.Parameters LeanVM.Semantics

public section

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak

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

namespace LeanVM.Core

open LeanVM.Guest

/-- The thirteen cells a `KECCAK` without a placed write writes under `state`. -/
theorem KeccakWrites.state {f : KeccakFlags} {output : KeccakState} {outs : List E}
    (hp : f.place = none) (ha : f.state = true) (h : KeccakWrites f output outs) :
    ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState output f.outOdd c := by
  simp only [KeccakWrites, hp] at h
  intro c
  exact h c (by rw [written_of_state hp ha]; exact c.isLt)

/-- **Two `KECCAK`s writing the same thirteen cells read the same input**: both write all thirteen
(`state`, no placed write), in the same layout. -/
theorem keccakHolds_state_input_eq {f f' : KeccakFlags} {ins ins' outs : List E}
    (hp : f.place = none) (hp' : f'.place = none) (ha : f.state = true) (ha' : f'.state = true)
    (ho : f'.outOdd = f.outOdd) (h : KeccakHolds f ins outs) (h' : KeccakHolds f' ins' outs) :
    ∃ s, keccakInput f (cellsOf ins) = some s ∧ keccakInput f' (cellsOf ins') = some s := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨s', hs', hw'⟩ := h'
  have hw := KeccakWrites.state hp ha hw
  have hw' := KeccakWrites.state hp' ha' hw'
  rw [ho] at hw'
  have e : s' = s := Protocol.KeccakGkr.keccakF1600_injective
    (Value.Keccak.cellsOfState_injective fun c ↦ by rw [← hw' c, hw c])
  exact ⟨s, hs, e ▸ hs'⟩

end LeanVM.Core

end
