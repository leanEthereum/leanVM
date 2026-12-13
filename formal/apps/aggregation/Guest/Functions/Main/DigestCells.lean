/-
  Guest.Functions.Main.DigestCells

  A digest held in two cells.
-/

module

public import Guest.Functions.Main.Interface
public import Guest.Value.KeccakLayout
import Mathlib.Tactic.IntervalCases

/-!
# Digests in cells

* `digestBytes_ofCells`, `digestOfCells_scalars`: a digest held in two canonical cells;
* `digestBytes_eq_cells`: a digest's bytes are its two cells';
* `digestScalars_inj`, `digestCells_inj`: a digest is determined by its cells.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.Verifier
open Common.KeccakHash
open Common Common.Parameters

@[expose] public section

theorem digestBytes_ofCells (a b : E) : digestBytes (digestOfCells a b) = cellsBytes [a, b] := by
  simp [digestBytes, digestOfCells, cellsBytes, cellBytes, K.toBytes, List.append_assoc]

theorem digestOfCells_scalars (d : Digest256) :
    digestOfCells (digestHalves d).1 (digestHalves d).2 = d := by
  apply Vector.ext
  intro i hi
  simp only [digestOfCells, digestHalves]
  interval_cases i <;> simp

theorem digestBytes_eq_cells (d : Digest256) :
    digestBytes d = cellsBytes [(digestHalves d).1, (digestHalves d).2] := by
  conv_lhs => rw [← digestOfCells_scalars d]
  exact digestBytes_ofCells _ _

theorem digestScalars_inj {d d' : Digest256} (h : digestHalves d = digestHalves d') : d = d' := by
  rw [← digestOfCells_scalars d, ← digestOfCells_scalars d', h]

theorem digestCells_inj {d d' : Digest256} (h : digestCells d = digestCells d') : d = d' := by
  simp only [digestCells, List.cons.injEq, and_true] at h
  exact digestScalars_inj (Prod.ext h.1 h.2)

end
end LeanVM.Guest.Functions.Main
