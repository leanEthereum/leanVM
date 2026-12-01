module

public import X86.Pilot.NC10RowKit
public import X86.Pilot.NC10RowPre
public import X86.Pilot.NC10RowLoopWalks
public import X86.Pilot.NC10StageCols

/-!
# `New_call_10`'s row: one count (`w208`)

`v[cs + q] = g(r[2 + q])`, past the check of `r[2 + q]` against `gpow`'s length; to the next count or the dispatch.
-/

namespace X86.Pilot.NC10RowCnt

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowLoopWalks

@[expose] public section

/-- A pointer plus a product of numbers. -/
theorem addM (p : BitVec 64) (b s : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 s)) =
      p + BitVec.ofNat 64 (b * s) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul]

theorem addPM (p : BitVec 64) (a b s : Nat) :
    BinOp.apply .add .W64 (p + BitVec.ofNat 64 a) (BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 s)) =
      p + BitVec.ofNat 64 (a + b * s) := by
  rw [addM, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A narrow word as the number it holds. -/
theorem wN (d : DataMem) (a : BitVec 64) (n : Nat) : wordN d a n = BitVec.ofNat 64 (wordN d a n).toNat :=
  ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm

variable [AllocModel] [XHostV]

/-- The count's environment: the frame, `r[2 + q]`, its `g`, the slot. -/
abbrev E208 (d m : MachineData) (p : BitVec 64) (t j i q : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + (2 + q))), 4),
    (gpowP m + BitVec.ofNat 64 (8 * rw m (rowOf t j i) (2 + q)), 8),
    (vP m p i + BitVec.ofNat 64 (8 * (csOf (tabOf m) + q)), 8)] (fun _ => 0) 0

end

end X86.Pilot.NC10RowCnt
