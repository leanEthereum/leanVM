/-
  Rv64mcFaithful.ProofF.Walk.P10Common

  **What part P10 shares between its segments** (labels 908 to 997, 1033 to 1052, 1292 to 1295): `E1053`'s buffers
  and registers from the cut's (`e1053_of10`), and the state at label 1033 (`S1033`: `committed(QKECCAK)` is `None`,
  the ring weight copied to `sp + 0x3c0`).

  ## Main definitions

  * `S1033`

  ## Main results

  * `e1053_of10`
-/

import Rv64mcFaithful.ProofF.Walk.P10Model
import Rv64mcFaithful.ProofF.Walk.P9E
import Rv64mcFaithful.ProofF.Walk.PLCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`E1053`'s buffers and registers** from the OOD sample, the public point, the slices' buffer and the
registers `s3`, `s6`, `s9` to `s11` at `M`, at a memory `M'` agreeing with `M` on the frame. -/
theorem e1053_of10 {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    (hood : Cut.OodAt V.R0 M v.ood k.bO) (hpt : Cut.PubPt V.R0 M v k.bP)
    (hsl : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK)
    (g25 : r .x25 = Cut.allocW V.env) (g26 : r .x26 = M.getMem (Cut.sl V.R0 0x50))
    (g27 : r .x27 = M.getMem (Cut.sl V.R0 0x48))
    (ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o))
    (h19 : r' .x19 = r .x19) (h22 : r' .x22 = r .x22) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26)
    (h27 : r' .x27 = r .x27) :
    (∃ c, M'.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
      BufH (M'.getMem (Cut.sl V.R0 0x98)) (16 * c) k.bO) ∧
    (∃ c, M'.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
      BufH (M'.getMem (Cut.sl V.R0 0xc0)) (16 * c) k.bP) ∧
    (∃ c, r' .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (r' .x22) (16 * c) k.bK) ∧
    r' .x25 = Cut.allocW V.env ∧
    r' .x26 = M'.getMem (Cut.sl V.R0 0x50) ∧ r' .x27 = M'.getMem (Cut.sl V.R0 0x48) := by
  obtain ⟨o1, -, o3, -, o5, -, -⟩ := hood
  obtain ⟨hpe, hp340, hpc0⟩ := hpt
  unfold EVecAtH at hpe
  obtain ⟨cap, ptr, hc0, hc8, -, hpw, hbuf⟩ := pvec_buf hpe
  have e340 : M.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 cap := by
    rw [← hc0]; simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
  have e348 : M.getMem (Cut.sl V.R0 0x348) = ptr := by
    rw [← hc8, Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have hc60 : cap < 2 ^ 60 := by simp only [GenF.Layouts.E.byteSize] at hpw; omega
  obtain ⟨c, e19, hc, hK⟩ := hsl
  refine ⟨⟨v.ood.1.length, by rw [ks 0xa0 (by decide)]; exact o1, by omega, by rw [ks 0x98 (by decide)]; exact o5⟩,
    ⟨cap, by rw [ks 0x340 (by decide)]; exact e340, hc60, by rw [ks 0xc0 (by decide), hpc0, e348]; exact hbuf⟩,
    ⟨c, h19.trans e19, hc, by rw [h22]; exact hK⟩, h25.trans g25, ?_, ?_⟩
  · rw [h26, g26, ks 0x50 (by decide)]
  · rw [h27, g27, ks 0x48 (by decide)]

/-- **Label 1033**: `ring_switch` returned and `committed(QKECCAK)` is `None` (no placement `4`, or its tag clear);
`C9`'s frame, claims, point and slices, the ring weight copied to `sp + 0x3c0` owning `bW`, the heap holding it. -/
structure S1033 (V : Ent) (v : Cut.V) (k : Cut.Bk) (bW lv : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop where
  fix : Fix8 V v k r M
  model : Cut.RunK V.bc V.pi V.pf v
  ringF : ¬ grindFail 13 v.t7
  q : v.l.committed 4 = none
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  rg : r .x2 = V.sp ∧ r .x25 = Cut.allocW V.env ∧ r .x26 = M.getMem (Cut.sl V.R0 0x50) ∧
    r .x27 = M.getMem (Cut.sl V.R0 0x48)
  rw : ∃ w, RingWeightOwnsH M (Cut.sl V.R0 0x3c0) w bW
  heap : ∃ oc, Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) 10 oc

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.e1053_of10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1053_of10

end Rv64mc.ProofF.Walk
