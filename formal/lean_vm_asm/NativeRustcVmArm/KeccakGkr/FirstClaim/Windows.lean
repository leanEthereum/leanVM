module

public import NativeRustcVmArm.KeccakGkr.FirstClaim.Pro

/-! The two window records per output word and the corresponding updates to the bit weights. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordsAt addr_add_add addr_add_zero)

@[expose] public section

abbrev win0 (w : Nat) : Window := (outputWordWindows w).getD 0 default
abbrev win1 (w : Nat) : Window := (outputWordWindows w).getD 1 default
abbrev firstBit (win : Window) : Nat := 64 * win.slot + win.fromBit

abbrev addPrefix (row : Array EW) (win : Window) (j : Nat) (scale : EW) : Array EW :=
  windowPrefix row (firstBit win) win.toBit j scale

abbrev afterWin0 (output : Array EW) (w : Nat) : Array EW :=
  addPrefix (weightsPrefix output w) (win0 w) (win0 w).len (output.getD w 0)

/-- The compiler omits the second window loop until word 29, and its source starts on a lane boundary. -/
theorem window_fit : ∀ w < 35,
    0 < (win0 w).len ∧ firstBit (win0 w) + (win0 w).len ≤ 1600 ∧
    (win0 w).toBit + (win0 w).len ≤ 64 ∧
    (win1 w).fromBit = 0 ∧ (0 < (win1 w).len ↔ 29 ≤ w) ∧
    firstBit (win1 w) + (win1 w).len ≤ 1600 ∧ (win1 w).toBit + (win1 w).len ≤ 64 := by
  decide +kernel

private theorem win_pad : ∀ w < 35,
    outputWordWindows w = if w < 29 then [win0 w] else [win0 w, win1 w] := by
  decide +kernel

theorem weightsPrefix_next (output : Array EW) {w : Nat} (hw : w < 35) :
    weightsPrefix output (w + 1) =
      addPrefix (afterWin0 output w) (win1 w) (win1 w).len (output.getD w 0) := by
  unfold weightsPrefix
  rw [wordsPrefix_succ, win_pad w hw]
  by_cases h : w < 29
  · have hlen : (win1 w).len = 0 := by
      have := (window_fit w hw).2.2.2.2.1; omega
    simp only [h, ↓reduceIte, addWindows, List.foldl_cons, List.foldl_nil, hlen]
    rfl
  · simp only [h, ↓reduceIte, addWindows, List.foldl_cons, List.foldl_nil]

theorem weightsPrefix_size (output : Array EW) (w : Nat) : (weightsPrefix output w).size = 1600 := by
  rw [wordsPrefix_size, Array.size_replicate]
  rfl

abbrev winWords (w : Nat) : List UInt64 :=
  NativeRustcVm.Data.windowWords (win0 w) ++ NativeRustcVm.Data.windowWords (win1 w)

private theorem packed_word : ∀ w < 35,
    (NativeRustcVm.Data.keccakOutputWindows.drop (8 * w)).take 8 = winWords w := by
  decide +kernel

theorem output_region_size [Labels] : outputWindowsRegion.size = 2240 := by
  change (NativeRustcVm.Data.Item.bytes .keccakOutputWindows).length = 2240
  decide +kernel

variable [Labels] {m0 st : MachineData} {inst segment output : Array EW}

abbrev recordAddr (w : Nat) : BitVec 64 := outputWindowsAddr + BitVec.ofNat 64 (64 * w)

/-- The two records at word `w`, unchanged from the rodata at the entry. -/
theorem record_read (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st) {w : Nat}
    (hw : w < 35) : Readable st (recordAddr w) 64 ∧ WordsAt st.dmem (recordAddr w) (winWords w) := by
  have hr : outputWindowsRegion ∈ rsOf m0 inst.size := by simp
  have hok := Areas.ok (pre_areas hpre) (Or.inr hr)
  have hroom : 64 * w + 64 ≤ outputWindowsRegion.size := by rw [output_region_size]; omega
  obtain ⟨hm, hn⟩ := sub_ok hok hroom
  have hinit : WordsAt m0.dmem outputWindowsAddr NativeRustcVm.Data.keccakOutputWindows := hpre.2.1
  have hslice := (hinit.drop (8 * w)).take 8
  rw [packed_word w hw, show 8 * (8 * w) = 64 * w by omega] at hslice
  refine ⟨⟨Mapped.kept' hm hb.kept, hn⟩, hb.bytesAt (pre_areas hpre) hpre.1 hr ?_ hslice⟩
  exact hroom

/-- The fields read by the output-window loop. -/
theorem record_loads {env : Env} {r : Nat} {w : Nat} (hbase : env.base r = recordAddr w)
    (h : WordsAt env.mem0 (recordAddr w) (winWords w)) :
    env.load r 0 8 = BitVec.ofNat 64 (win0 w).slot ∧
    env.load r 8 8 = BitVec.ofNat 64 (win0 w).fromBit ∧
    env.load r 16 8 = BitVec.ofNat 64 (win0 w).len ∧
    env.load r 24 8 = BitVec.ofNat 64 (win0 w).toBit ∧
    env.load r 32 8 = BitVec.ofNat 64 (win1 w).slot ∧
    env.load r 48 8 = BitVec.ofNat 64 (win1 w).len ∧
    env.load r 56 8 = BitVec.ofNat 64 (win1 w).toBit := by
  have loadAt (i : Nat) (hi : i < (winWords w).length) :
      env.load r (8 * i) 8 = (winWords w)[i].toBitVec := by
    apply load_word
    rw [hbase]
    exact h.getElem hi
  have hl : (winWords w).length = 8 := rfl
  exact ⟨loadAt 0 (by rw [hl]; decide), loadAt 1 (by rw [hl]; decide), loadAt 2 (by rw [hl]; decide),
    loadAt 3 (by rw [hl]; decide), loadAt 4 (by rw [hl]; decide), loadAt 6 (by rw [hl]; decide),
    loadAt 7 (by rw [hl]; decide)⟩
end

end NativeRustcVmArm.KeccakGkr.FirstClaim
