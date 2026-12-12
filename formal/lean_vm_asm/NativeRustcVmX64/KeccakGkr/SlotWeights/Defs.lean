module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Pre
public import NativeRustcVm.KeccakGkr.Open

/-! The fixed scratch words and the row's lane and slice prefixes. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (slotLaneFactor slotRowPrefix slotRowPrefix_succ slotRowPrefix_zero)
open NativeRustcVm.Transcript (off off_off)

@[expose] public section

abbrev segK (segment : Array EW) := eqKernel segment
abbrev ew0 (segment : Array EW) := (segK segment).getD 0 0
abbrev ew1 (segment : Array EW) := (segK segment).getD 1 0

/-- The fixed locals, reloaded but unchanged throughout the two loops. -/
inductive Local (m0 : MachineData) (segment slots : Array EW) : Nat → BitVec 64 → Prop where
  | slots0 : Local m0 segment slots 16 (slA m0)
  | status : Local m0 segment slots 56 1#64
  | seg1hi : Local m0 segment slots 64 (ew1 segment).c1.toBitVec
  | seg1lo : Local m0 segment slots 72 (ew1 segment).c0.toBitVec
  | slots1 : Local m0 segment slots 80 (off (slA m0) 400)
  | seg0hi : Local m0 segment slots 88 (ew0 segment).c1.toBitVec
  | seg0lo : Local m0 segment slots 96 (ew0 segment).c0.toBitVec
  | tail : Local m0 segment slots 104 (BitVec.ofNat 64 (slots.size - 25))
  | count : Local m0 segment slots 112 (BitVec.ofNat 64 slots.size)

abbrev Loc (m0 d : MachineData) (segment slots : Array EW) : Prop :=
  ∀ {o v}, Local m0 segment slots o v → FWord m0 d o v

abbrev rowPrefix (segment weights slots : Array EW) (lane z : Nat) : EW :=
  (slotRowPrefix (segK segment) weights slots lane).getD z 0

abbrev factor (segment slots : Array EW) (lane : Nat) : EW :=
  slotLaneFactor (segK segment) slots lane

/-- The row partway through one lane, with `z` slices already updated. -/
def partialRow (segment weights slots : Array EW) (lane z i : Nat) : EW :=
  rowPrefix segment weights slots (if i < z then lane + 1 else lane) i

structure LaneHead (m0 : MachineData) (segment weights slots : Array EW) (lane : Nat)
    (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  loc : Loc m0 d segment slots
  lane_lt : lane < 25
  rowReg : reg d .rbx = rowA m0
  weightReg : reg d .r15 = off (wA m0) (1024 * lane)
  laneReg : reg d .rbp = BitVec.ofNat 64 lane
  leftReg : reg d .r12 = BitVec.ofNat 64 (64 * (25 - lane))
  row : ElemsAt d.dmem (rowA m0) (rowPrefix segment weights slots lane) 64

structure LaneFactor (m0 : MachineData) (segment weights slots : Array EW) (lane : Nat)
    (d : MachineData) : Prop extends LaneHead m0 segment weights slots lane d where
  lo : reg d .r14 = (factor segment slots lane).c0.toBitVec
  hi : reg d .rsi = (factor segment slots lane).c1.toBitVec

structure SliceHead (m0 : MachineData) (segment weights slots : Array EW) (lane z : Nat)
    (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  loc : Loc m0 d segment slots
  lane_lt : lane < 25
  rowReg : reg d .rbx = rowA m0
  weightReg : reg d .r15 = off (wA m0) (1024 * lane)
  zReg : reg d .rbp = BitVec.ofNat 64 (16 * z + 8)
  lo : reg d .r14 = (factor segment slots lane).c0.toBitVec
  hi : reg d .rsi = (factor segment slots lane).c1.toBitVec
  left : FWord m0 d 8 (BitVec.ofNat 64 (64 * (25 - (lane + 1))))
  next : FWord m0 d 120 (off (wA m0) (1024 * (lane + 1)))
  laneNext : FWord m0 d 128 (BitVec.ofNat 64 (lane + 1))
  laneBase : FWord m0 d 136 (off (wA m0) (1024 * lane))
  row : ElemsAt d.dmem (rowA m0) (partialRow segment weights slots lane z) 64

end

public section

variable {m0 d d' : MachineData} {segment weights slots : Array EW}

theorem Local.bounds {o v} (h : Local m0 segment slots o v) : 16 ≤ o ∧ o + 8 ≤ 120 := by
  cases h <;> decide

theorem Loc.keep [Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState}
    (h : Loc m0 d segment slots)
    (hwf : (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret) s d')
    (hin : writesIn s = true)
    (hmiss : ∀ w ∈ s.mem, w.r = 0 → w.off + w.n ≤ 16 ∨ 120 ≤ w.off) :
    Loc m0 d' segment slots := by
  intro o v ho
  have hb := ho.bounds
  exact fw_keep hwf hm hin (by have : frameBytes + 8 = 200 := rfl; omega) (h ho) fun w hw hr ↦ by
    rcases hmiss w hw hr with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem Loc.of_dmem_eq (loc : Loc m0 d segment slots) (he : d'.dmem = d.dmem) :
    Loc m0 d' segment slots := by
  intro o v ho
  unfold FWord
  rw [he]
  exact loc ho

theorem partialRow_zero (segment weights slots : Array EW) (lane : Nat) :
    partialRow segment weights slots lane 0 = rowPrefix segment weights slots lane := by
  funext i
  simp [partialRow]

theorem partialRow_full (segment weights slots : Array EW) (lane : Nat) {i : Nat} (hi : i < 64) :
    partialRow segment weights slots lane 64 i = rowPrefix segment weights slots (lane + 1) i := by
  simp [partialRow, hi]

theorem partialRow_succ (segment weights slots : Array EW) (lane z i : Nat) (hz : z < 64) :
    partialRow segment weights slots lane (z + 1) i =
      if i = z then partialRow segment weights slots lane z z +
        factor segment slots lane * weights.getD (64 * lane + z) 0
      else partialRow segment weights slots lane z i := by
  by_cases h : i = z
  · subst i
    simp only [partialRow, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte]
    exact slotRowPrefix_succ _ _ _ _ hz
  · by_cases hi : i < z
    · simp only [partialRow, hi, h, show i < z + 1 by omega, ↓reduceIte]
    · simp only [partialRow, hi, h, show ¬ i < z + 1 by omega, ↓reduceIte]

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
