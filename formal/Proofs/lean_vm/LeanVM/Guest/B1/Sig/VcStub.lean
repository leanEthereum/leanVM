module
public import LeanVM.Core
public import LeanVM.Core.Word
public import LeanVM.Core.Value.KeccakWords

set_option warn.sorry false
namespace LeanVM.Core
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Core.Value.Keccak
@[expose] public section

theorem keccakHolds_block {f : KeccakFlags} {S : KeccakState} {blk : Fin 9 → E} {ins outs : List E}
    (hI : ∀ c : Fin 13, cellsOf ins c = stateWord f.read S c + if h : c.val < 9 then blk ⟨c.val, h⟩ else 0) :
    KeccakHolds f ins outs ↔ f.read.holds blk = true ∧ KeccakWrites f (absorbBlock S (f.read.rate blk)) outs := by
  unfold KeccakHolds
  simp only [keccakInput_block hI]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, hw⟩; exact ⟨h, hw⟩
  · rintro ⟨h, hw⟩; exact ⟨_, ⟨h, rfl⟩, hw⟩

theorem keccakWrites_value {l : KeccakLayout} {O : KeccakState} {y : E} :
    KeccakWrites ⟨l, .value⟩ O [y] ↔ y = valueWord (outputValue O) := by
  sorry
theorem keccakWrites_cut {l : KeccakLayout} {p : Fin 5} {O : KeccakState} {y0 y1 : E} :
    KeccakWrites ⟨l, .cut p⟩ O [y0, y1] ↔ y0 = wordOfBytes (outputValue O) 0 (packOffset p) ∧
      y1 = wordOfBytes (outputValue O) (packOffset p) 20 := by
  sorry
theorem keccakWrites_state {l : KeccakLayout} {o : KeccakOutLayout} {O : KeccakState} {outs : List E} :
    KeccakWrites ⟨l, .state o⟩ O outs ↔ ∀ c < 13, outs.getD c 0 = stateWord o.layout O c := by
  sorry
theorem keccakHolds_head {w : KeccakWrite} {m0 m1 m2 m3 m4 m5 m6 m7 m8 : E} {outs : List E} :
    KeccakHolds ⟨.head, w⟩ [m0, m1, m2, m3, m4, m5, m6, m7, m8, 0, 0, 0, 0] outs ↔
      (WordHolds 16 m0 ∧ WordHolds 18 m1 ∧ WordHolds 8 m2 ∧ WordHolds 20 m3 ∧ WordHolds 20 m4 ∧ WordHolds 20 m5 ∧
        WordHolds 20 m6 ∧ WordHolds 14 m7 ∧ m8 = 0) ∧
      KeccakWrites ⟨.head, w⟩ (keccakF1600 (xorRate zeroState (firstBytes 16 m0 ++ firstBytes 18 m1 ++ firstBytes 8 m2 ++
        firstBytes 20 m3 ++ firstBytes 20 m4 ++ firstBytes 20 m5 ++ firstBytes 20 m6 ++ firstBytes 14 m7))) outs := by
  sorry
end
end LeanVM.Core
