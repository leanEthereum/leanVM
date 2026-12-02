/-
  Rv64mcFaithful.ProofF.Keccak.Segments

  **`KeccakShape::segments` of the faithful image** (`Rv64mc.GenF.Verifier.Keccak.KeccakShape.Segments`, 32
  instructions, no call, no stack): `&self` in `a0`, it reads `depth` (`GenF.Layouts.KeccakShape.depth`) and returns
  `Model.KeccakShape.segments` in `a0`. rustc folded `(1..=ROUNDS).take_while(|s| s * depth <= ROUNDS).count()`
  into comparisons of `depth` with `24`, `12`, `8`, `6`, `4`, `3`, `2`; `segments_cases` is the Model's value by
  those comparisons.

  ## Main definitions

  * `SegmentsPre`, `SegmentsPost`, `SegmentsC`

  ## Main results

  * `segments_cases`, `total`, `total_image`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.TacticH.SymTH
import Rv64mc.Model.KeccakGkr
import Rv64mc.GenF.Layouts
import Rv64mc.GenF.Link.Verifier.Keccak

namespace Rv64mc.ProofF.Keccak.Segments

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift LeanVM.Parameters
open Rv64mc.GenF.Verifier.Keccak.KeccakShape.Segments (Link tmpl)

/-- The `KeccakShape` at `a`: its two `usize` fields. -/
def shapeAt (m : MachineState) (a : Word) : Model.KeccakShape :=
  ⟨(m.getMem (a + BitVec.ofNat 64 GenF.Layouts.KeccakShape.log_steps)).toNat,
    (m.getMem (a + BitVec.ofNat 64 GenF.Layouts.KeccakShape.depth)).toNat⟩

/-- `&self` in `a0`: 8-aligned, its 16 bytes in a window. -/
def SegmentsPre (regs : Reg → Word) (_m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ inWindow (regs .x10) GenF.Layouts.KeccakShape.byteSize = true

/-- `a0` is `Model.KeccakShape.segments` of the shape at the entry's `a0`. -/
def SegmentsPost (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = BitVec.ofNat 64 (shapeAt m (regs .x10)).segments

/-- **`KeccakShape::segments(&self)`**: `Model.KeccakShape.segments` of the shape at `a0`; it writes only its stack
and never stops. -/
def SegmentsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need SegmentsPre SegmentsPost (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **The Model's segments by the comparisons the image makes** on `depth`. -/
theorem segments_cases (l d : Nat) (hd : d < 2 ^ 64) : (⟨l, d⟩ : Model.KeccakShape).segments =
    if 24 < d then 0 else if 12 < d then 1 else if 8 < d then 2 else if 6 < d then 3 else if 4 < d then 4
    else if d = 4 then 6 else if 2 < d then 8 else if d = 2 then 12 else 24 := by
  show ((List.range' 1 24).takeWhile fun n ↦ Model.usizeMul n d ≤ 24).length = _
  by_cases h : 24 < d
  · simp only [h, ↓reduceIte]
    have : ¬ Model.usizeMul 1 d ≤ 24 := by unfold Model.usizeMul; simp; omega
    simp [List.range'_succ, this]
  · simp only [h, ↓reduceIte]
    interval_cases d <;> decide

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- **The value the image returns is the Model's**, from the comparisons' value `k` on the shape's `depth`. -/
theorem post_val {d : Word} {k : Nat} (s : Model.KeccakShape) (hs : s.depth = d.toNat)
    (h : (if 24 < d.toNat then 0 else if 12 < d.toNat then 1 else if 8 < d.toNat then 2 else if 6 < d.toNat then 3
      else if 4 < d.toNat then 4 else if d.toNat = 4 then 6 else if 2 < d.toNat then 8 else if d.toNat = 2 then 12
      else 24) = k) :
    BitVec.ofNat 64 k = BitVec.ofNat 64 s.segments := by
  obtain ⟨l, d'⟩ := s
  dsimp only at hs
  subst hs
  rw [segments_cases _ _ (BitVec.isLt _), h]

/-- **`segments` meets `SegmentsC`**, with no stack. -/
theorem total (hp : p[i]? = some (tmpl L)) (need : Nat) : SegmentsC env p i need := by
  rv_autoTH hp
  · rw [inWindow_iff] at hpre_6 ⊢
    simp only [GenF.Layouts.KeccakShape.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat] at hpre_6 ⊢
    omega
  all_goals first
    | exact fun _ _ => rfl
    | (refine post_val (d := m.getMem (regs .x10 + 8#64)) _ rfl ?_
       clear hk hstop hp hpre_4 hpre_8
       simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ofNat] at *
       split_ifs <;> omega)

/-- **`KeccakShape::segments` of the faithful image meets `SegmentsC`**, at every stack. -/
theorem total_image (env : EnvH) (need : Nat) :
    SegmentsC env (liftProg GenF.fns) GenF.Idx.Verifier.Keccak.KeccakShape.Segments need :=
  total GenF.Verifier.Keccak.KeccakShape.Segments.tmpl_eq need

end Rv64mc.ProofF.Keccak.Segments

/-- info: 'Rv64mc.ProofF.Keccak.Segments.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Segments.total_image
