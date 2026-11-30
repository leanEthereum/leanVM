module

public import X86.Pilot.NewCall0XCuts

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' batched loop, the model

`chain_ends` (`crates/lean_xmss/src/wots.rs`, `std`) runs three rounds `from = 0, 1, 2`; round `f` hashes, in one
batch (`th_digests_many`), the step leaving position `f` of every chain still running (`x[c] ≤ f`), in chain order.
`chAt m i c f` is chain `c`'s value after rounds `0 .. f`: the steps leaving `x[c] .. f - 1` (`chain`'s fold over
that range). After the three rounds it is `chEnd`, `chain(.., x[c], 3 - x[c], value)` (`chAt_three`); a round
advances exactly the running chains (`chAt_succ`), each by `thB` of its hash input `inpB` (`chAt_step`).
`run m i f` is round `f`'s running chains, `datB` the batch's first `k` inputs (`th_many`'s `data`), `endsK` the ends
once the first `k` digests are scattered back.
-/

namespace X86.Pilot.NewCall0XChModel

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts

@[expose] public section

/-- The tuple, the leaf index. -/
abbrev tT (m : MachineData) (i : Nat) : BitVec 64 := xT m i
abbrev eN (m : MachineData) (i : Nat) : Nat := idxN m.dmem (xT m i)

/-- Chain `c`'s digit. -/
def dg (m : MachineData) (i c : Nat) : Nat := WotsCodeword.digit (dgB m.dmem (xT m i)) c

/-- **Chain `c`'s value after rounds `0 .. f`**: the steps leaving positions `dg c .. f - 1`. -/
def chAt (m : MachineData) (i c f : Nat) : List UInt8 :=
  (List.range' (dg m i c) (f - dg m i c)).foldl (fun v g => chStep m.dmem (xT m i) 0 (eN m i) c g v)
    (bytesOf m.dmem (cvA (xT m i) 0 c) 16)

/-- Before the rounds: the signature's chain value. -/
theorem chAt_zero (m : MachineData) (i c : Nat) : chAt m i c 0 = bytesOf m.dmem (cvA (xT m i) 0 c) 16 := by
  unfold chAt
  rw [Nat.zero_sub]
  rfl

/-- **After the three rounds**: `chEnd`. -/
theorem chAt_three (m : MachineData) (i c : Nat) :
    chAt m i c 3 = chEnd m.dmem (xT m i) 0 (eN m i) c (dg m i c) := rfl

/-- **A round advances exactly the running chains.** -/
theorem chAt_succ (m : MachineData) (i c f : Nat) :
    chAt m i c (f + 1) =
      if dg m i c ≤ f then chStep m.dmem (xT m i) 0 (eN m i) c f (chAt m i c f) else chAt m i c f := by
  by_cases h : dg m i c ≤ f
  · simp only [h, ite_true]
    unfold chAt
    rw [show f + 1 - dg m i c = (f - dg m i c) + 1 by omega, List.range'_concat, List.foldl_append,
      show dg m i c + 1 * (f - dg m i c) = f by omega]
    rfl
  · simp only [h, ite_false]
    unfold chAt
    rw [show f + 1 - dg m i c = 0 by omega, show f - dg m i c = 0 by omega]

/-- Round `f`'s running chains among the first `j`. -/
def runJ (m : MachineData) (i f j : Nat) : List Nat := (List.range j).filter fun c => dg m i c ≤ f

/-- **Round `f`'s running chains**, in order. -/
def run (m : MachineData) (i f : Nat) : List Nat := runJ m i f 58

theorem runJ_succ (m : MachineData) (i f j : Nat) :
    runJ m i f (j + 1) = if dg m i j ≤ f then runJ m i f j ++ [j] else runJ m i f j := by
  unfold runJ
  rw [List.range_succ, List.filter_append]
  by_cases h : dg m i j ≤ f
  · simp [h]
  · simp [h]

theorem runJ_zero (m : MachineData) (i f : Nat) : runJ m i f 0 = [] := rfl

theorem mem_runJ {m : MachineData} {i f j c : Nat} : c ∈ runJ m i f j ↔ c < j ∧ dg m i c ≤ f := by
  unfold runJ
  simp

theorem runJ_length_le (m : MachineData) (i f j : Nat) : (runJ m i f j).length ≤ j := by
  unfold runJ
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Running chain `c`'s hash input at round `f` (`chain_input`, `th_many`'s 64 bytes). -/
def inpB (m : MachineData) (i f c : Nat) : List UInt8 :=
  ppB m.dmem (xT m i) ++ addrT (UInt8.ofNat (1 + 32 * f)) (WotsMessageDigest.layerHi (BitVec.ofNat 64 0))
    (BitVec.ofNat 64 (eN m i)) ++ chAt m i c f ++ u128B c

/-- **A running chain's step**: `thB` of its hash input. -/
theorem chAt_step {m : MachineData} {i c f : Nat} (h : dg m i c ≤ f) : chAt m i c (f + 1) = thB (inpB m i f c) := by
  rw [chAt_succ]
  simp only [h, ite_true]
  rfl

/-- The batch's first `k` inputs. -/
def datB (m : MachineData) (i f k : Nat) : List UInt8 := ((run m i f).take k).flatMap (inpB m i f)

/-- Chain `c`'s end once the batch's first `k` digests are scattered back. -/
def endsK (m : MachineData) (i f k c : Nat) : List UInt8 :=
  if c ∈ (run m i f).take k then chAt m i c (f + 1) else chAt m i c f

theorem endsK_zero (m : MachineData) (i f c : Nat) : endsK m i f 0 c = chAt m i c f := by
  simp [endsK]

/-- **The whole batch scattered**: round `f + 1`'s values, for every chain below 58. -/
theorem endsK_full {m : MachineData} {i f c : Nat} (hc : c < 58) :
    endsK m i f (run m i f).length c = chAt m i c (f + 1) := by
  unfold endsK
  rw [List.take_length]
  by_cases h : dg m i c ≤ f
  · have hm : c ∈ runJ m i f 58 := mem_runJ.mpr ⟨hc, h⟩
    simp only [run, hm, ite_true]
  · have hm : c ∉ runJ m i f 58 := fun hm => h (mem_runJ.mp hm).2
    simp only [run, hm, ite_false]
    rw [chAt_succ]
    simp only [h, ite_false]

/-- No chain running: round `f + 1`'s values are round `f`'s. -/
theorem chAt_none {m : MachineData} {i f c : Nat} (h : f < dg m i c) : chAt m i c (f + 1) = chAt m i c f := by
  rw [chAt_succ]
  have h' : ¬dg m i c ≤ f := by omega
  simp only [h', ite_false]

end

end X86.Pilot.NewCall0XChModel
