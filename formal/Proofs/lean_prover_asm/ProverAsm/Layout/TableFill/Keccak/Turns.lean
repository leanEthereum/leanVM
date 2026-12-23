module

public import ProverAsm.Layout.TableFill.Keccak.TurnsK0
public import ProverAsm.Layout.TableFill.Keccak.TurnsK1
public import ProverAsm.Layout.TableFill.Keccak.TurnsK2
public import ProverAsm.Layout.TableFill.Keccak.TurnsK3
public import ProverAsm.Layout.TableFill.Keccak.TurnsP0
public import ProverAsm.Layout.TableFill.Keccak.TurnsP1
public import ProverAsm.Layout.TableFill.Keccak.TurnsP2
public import ProverAsm.Layout.TableFill.Keccak.TurnsP3
public import ProverAsm.Layout.TableFill.Keccak.TurnsP4
public import ProverAsm.Layout.TableFill.Keccak.TurnsP5
public import ProverAsm.Layout.TableFill.Keccak.TurnsP6
public import ProverAsm.Layout.TableFill.Keccak.TurnsP7

/-!
# `KeccakTable::fill`: every turn of the loops

`kOk_all`, `pOk_all`: the turns' checks of `Keccak.TurnsK*` and `Keccak.TurnsP*`, every turn but the last.
-/

namespace ProverAsm.Layout.TableFill.Keccak

@[expose] public section

/-- Every turn of the windows' checks but the last. -/
theorem kOk_all : ∀ i < 136, kOk i = true := fun i hi => by
  rcases (show i < 34 ∨ (34 ≤ i ∧ i < 68) ∨ (68 ≤ i ∧ i < 102) ∨ 102 ≤ i by omega) with h | h | h | h
  · rw [show i = 0 + (i - 0) by omega]; exact kOk_0 _ (by omega)
  · rw [show i = 34 + (i - 34) by omega]; exact kOk_1 _ (by omega)
  · rw [show i = 68 + (i - 68) by omega]; exact kOk_2 _ (by omega)
  · rw [show i = 102 + (i - 102) by omega]; exact kOk_3 _ (by omega)

/-- Every turn of the padding block but the last. -/
theorem pOk_all : ∀ i < 136, pOk i = true := fun i hi => by
  rcases (show i < 17 ∨ (17 ≤ i ∧ i < 34) ∨ (34 ≤ i ∧ i < 51) ∨ (51 ≤ i ∧ i < 68) ∨ (68 ≤ i ∧ i < 85) ∨
    (85 ≤ i ∧ i < 102) ∨ (102 ≤ i ∧ i < 119) ∨ 119 ≤ i by omega) with h | h | h | h | h | h | h | h
  · rw [show i = 0 + (i - 0) by omega]; exact pOk_0 _ (by omega)
  · rw [show i = 17 + (i - 17) by omega]; exact pOk_1 _ (by omega)
  · rw [show i = 34 + (i - 34) by omega]; exact pOk_2 _ (by omega)
  · rw [show i = 51 + (i - 51) by omega]; exact pOk_3 _ (by omega)
  · rw [show i = 68 + (i - 68) by omega]; exact pOk_4 _ (by omega)
  · rw [show i = 85 + (i - 85) by omega]; exact pOk_5 _ (by omega)
  · rw [show i = 102 + (i - 102) by omega]; exact pOk_6 _ (by omega)
  · rw [show i = 119 + (i - 119) by omega]; exact pOk_7 _ (by omega)

end

end ProverAsm.Layout.TableFill.Keccak
