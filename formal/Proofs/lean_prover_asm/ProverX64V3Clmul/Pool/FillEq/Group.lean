module

public import ProverX64V3Clmul.Pool.FillEq.GroupExec
public import ProverX64V3Clmul.Pool.FillEq.Vec

/-!
# A block's four products (x86-64)

`group_spec`: `b21` meets `GroupSpec`, on the trampoline placed in a host whose every step keeps
the direction flag (`DfKept`).

The run: the executor's slices `ga` to `ge` (`GroupExec.lean`), each lookup's lanes then taken as
environment variables (`Match.lookupVars`): `G_SPILL_256`'s byte at the top nibble of a high word
of an unreduced coefficient (`spillVar`, `shuffle_lane`, the executor's `vecOk_shuffleBytesSym`). Each
lookup's mask and each stored qword is the model's (`dOf`, `limb_mul`) by `group_alg`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02

public section

/-- Lane `j` of a YMM value written to a ZMM register: its lane below `4`, else `0`. -/
theorem lane64_setWidth_512 (v : BitVec 256) (j : Nat) :
    lane64 (v.setWidth 512) j = if j < 4 then lane64 v j else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  · simp [lane64, hi, show 64 * j + i < 512 by omega]
  · simp only [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge v (64 * j + i) (by omega), Bool.and_false]

/-- **The lookup's lane**: on a mask whose lanes are top nibbles `s j >>> 60`, `G_SPILL_256`'s
byte at the nibble. -/
theorem shuffle_lane {M : BitVec 256} {s : Nat → BitVec 64}
    (hM : ∀ j < 4, lane64 M j = s j >>> 60) {j : Nat} (hj : j < 4) :
    lane64 (BitVec.shuffleBytes (w := .W256) (ProverAsm.FieldLanes64.gSpillTable .W256) M) j =
      ProverAsm.FieldLanes64.gSpill (s j >>> 60) := by
  let H : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun q ↦ s q.val) (by decide)
  have hH : ∀ q < 4, H.lane 64 q = s q := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ q (by show q < 4; exact hq)
  have hM' : M = H.mapLanes .W64 (· >>> 60) (by decide) :=
    ProverAsm.Lanes.eq_of_lane_eq 64 4 fun q hq ↦ by
      rw [ProverAsm.Lanes.lane_mapLanes .W64 _ _ _ q (by show q < 4; exact hq)]
      show lane64 M q = H.lane 64 q >>> 60
      rw [hM q hq, hH q hq]
  rw [hM', lane64_eq_lane, ProverAsm.FieldLanes64.lane_gSpill H j (by show j < 4; exact hj),
    hH j hj]

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- `G_SPILL_256`'s lanes are `spillL`'s. -/
theorem vecOk_spillL : VecOk env spillL (ProverAsm.FieldLanes64.gSpillTable .W256) := by
  intro j hj
  have : j < 4 := by simp only [AvxWidth.bits] at hj; omega
  interval_cases j <;> rfl

/-- **A lookup's lanes as variables**: after a `vpshufb` of the table by a mask whose lanes are
the top nibbles `s j >>> 60`, the destination's lanes may be the variables from `i`, each
`G_SPILL_256`'s byte at its nibble. -/
theorem Match.lookupVars {r : RegMm} {M : List Sym} {s : Nat → BitVec 64} {i : Nat}
    (hm : Match env S m) (hr : S.vreg r = some (mkLanes 4 (shufLaneSym spillL M)))
    (hM : ∀ j < 4, (vlaneAt M j).eval env = s j >>> 60)
    (hv : ∀ j < 4, env.vars (i + j) = ProverAsm.FieldLanes64.gSpill (s j >>> 60)) :
    Match env (S.setVReg r (vars4 i)) m := by
  let Mv : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun q ↦ s q.val >>> 60) (by decide)
  have hlane : ∀ q < 4, lane64 Mv q = s q >>> 60 := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ q (by show q < 4; exact hq)
  have hMv : VecOk env M Mv := fun j hj ↦ by
    have : j < 4 := by omega
    rw [hlane j this, hM j this]
  have hsh := vecOk_shuffleBytesSym (w := .W256) vecOk_spillL hMv
  refine hm.withVReg r fun j hj ↦ ?_
  have hz := hm.vregs r _ hr j hj
  rw [hz]
  by_cases h4 : j < 4
  · have hl : (vlaneAt (vars4 i) j).eval env = env.vars (i + j) := by interval_cases j <;> rfl
    have hs := hsh j (by show 64 * j < 256; omega)
    rw [vlaneAt_mkLanes, ite_pos (show j < vlanes .W256 from h4)] at hs
    rw [hl, hv j h4, vlaneAt_mkLanes, ite_pos h4, ← hs, shuffle_lane hlane h4]
  · have h0 : vlaneAt (vars4 i) j = .lit 0 := by
      unfold vlaneAt vars4
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
      rfl
    rw [h0, vlaneAt_mkLanes, ite_neg h4]

end

end ProverX64V3Clmul.Pool.FillEq
