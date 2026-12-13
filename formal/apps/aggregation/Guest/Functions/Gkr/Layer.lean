/-
  Guest.Functions.Gkr.Layer

  A layer of `verify_bus_gkr`'s walk past the root-most: the layer slot and one step of two levels
  of the specification's GKR walk between two slots.
-/

module

public import Guest.Functions.Common.Sponge
public import Guest.Functions.Common.Run

/-!
# A layer of two levels

A layer slot (`GkSlot`, `LAYER_SLOTS = 6` words a slot, in `layers`) holds a pointer to the
sponge's state (nothing waiting), the cursor, the three trees' values and the round position; the
slot of point length `L` is at `layers·g^(6 L)`. `LyB`: at the depth's parity `sh`, the radix-four layer `j` runs `gkrStep 2` from the slot of `L = 2j + 2 - sh`, its point in
row `j + 1` of the point triangle (`gkr_pts·g^(40(j + 1))`), to the slot of `L + 2`, its point in
row `j + 2`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common

@[expose] public section

/-- **The slot of point length `L`** in `layers` (`LAYER_SLOTS = 6`): a pointer naming the state
`S`, the cursor, the three trees' values and the round position; the point (of length `L`) is at
`row`. -/
def GkSlot (rd : Reader) (layers : E) (L : ℕ) (S : KeccakState) (cur : E) (st : GkrState)
    (row pos : E) : Prop :=
  (∃ t, LoadHolds rd layers (6 * L) t ∧ PtrOf rd t S) ∧ LoadHolds rd layers (6 * L + 1) cur ∧
    st.values.length = 3 ∧ (∀ i < 3, LoadHolds rd layers (6 * L + 2 + i) (st.values.getD i 0)) ∧
    st.point.length = L ∧ ReadsAt rd row st.point ∧ LoadHolds rd layers (6 * L + 5) pos

/-- **A layer of two levels**: the radix-four layer `j` at the depth's parity `sh`, from the slot of
`L = 2j + 2 - sh`, its point in row `j + 1` at `pts`, runs `gkrStep 2` to the slot of `L + 2`, its
point in row `j + 2`. -/
def LyB (rd : Reader) (sh : ℕ) (layers pts : E) (j : ℕ) : Prop :=
  ∀ (S : KeccakState) (cur : E) (st : GkrState) (pos : E),
    GkSlot rd layers (2 * j + 2 - sh) S cur st (pts * gen ^ (40 * (j + 1))) pos →
    ∃ (xs : List E) (st' : GkrState) (S' : KeccakState) (pos' : E),
      RunsTo (gkrStep 2 false st) ⟨S, []⟩ xs st' ⟨S', []⟩ ∧ ReadsAt rd cur xs ∧
      GkSlot rd layers (2 * j + 2 - sh + 2) S' (cur * gen ^ xs.length) st'
        (pts * gen ^ (40 * (j + 2))) pos'

end
end LeanVM.Guest.Functions.Tables
