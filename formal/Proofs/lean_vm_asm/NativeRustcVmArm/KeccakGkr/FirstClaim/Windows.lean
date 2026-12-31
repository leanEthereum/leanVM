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

/-- An output word with a second window, for a run of bytes that meets two lanes. -/
abbrev twoWins (w : Nat) : Prop := (win1 w).len ≠ 0

/-- Every window fits, the first's run starts at the word's bit `0`, the second's source on a lane
boundary. -/
theorem window_fit : ∀ w < 64,
    0 < (win0 w).len ∧ firstBit (win0 w) + (win0 w).len ≤ 1600 ∧
    (win0 w).toBit = 0 ∧ (win0 w).len ≤ 64 ∧ (win1 w).fromBit = 0 ∧
    firstBit (win1 w) + (win1 w).len ≤ 1600 ∧ (win1 w).toBit + (win1 w).len ≤ 64 := by
  decide +kernel

private theorem win_pad : ∀ w < 64,
    outputWordWindows w = if twoWins w then [win0 w, win1 w] else [win0 w] := by
  decide +kernel

theorem weightsPrefix_next (output : Array EW) {w : Nat} (hw : w < 64) :
    weightsPrefix output (w + 1) =
      addPrefix (afterWin0 output w) (win1 w) (win1 w).len (output.getD w 0) := by
  unfold weightsPrefix
  rw [wordsPrefix_succ, win_pad w hw]
  by_cases h : twoWins w
  · rw [ite_eq_left h]
    simp only [addWindows, List.foldl_cons, List.foldl_nil]
  · have hlen : (win1 w).len = 0 := not_not.mp h
    rw [ite_eq_right h]
    simp only [addWindows, List.foldl_cons, List.foldl_nil, hlen]
    rfl

theorem weightsPrefix_size (output : Array EW) (w : Nat) : (weightsPrefix output w).size = 1600 := by
  rw [wordsPrefix_size, Array.size_replicate]
  rfl

abbrev winWords (w : Nat) : List UInt64 :=
  NativeRustcVm.Data.windowWords (win0 w) ++ NativeRustcVm.Data.windowWords (win1 w)

private theorem packed_word : ∀ w < 64,
    (NativeRustcVm.Data.keccakOutputWindows.drop (8 * w)).take 8 = winWords w := by
  decide +kernel

theorem output_region_size [Labels] : outputWindowsRegion.size = 4096 := by
  change (NativeRustcVm.Data.Item.bytes .keccakOutputWindows).length = 4096
  decide +kernel

variable [Labels] {m0 st : MachineData} {inst segment output : Array EW}

abbrev recordAddr (w : Nat) : BitVec 64 := outputWindowsAddr + BitVec.ofNat 64 (64 * w)

/-- The two records at word `w`, unchanged from the rodata at the entry. -/
theorem record_read (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st) {w : Nat}
    (hw : w < 64) : Readable st (recordAddr w) 64 ∧ WordsAt st.dmem (recordAddr w) (winWords w) := by
  have hr : outputWindowsRegion ∈ rsOf m0 inst.size := by simp
  have hok := Areas.ok (pre_areas hpre) (Or.inr hr)
  have hroom : 64 * w + 64 ≤ outputWindowsRegion.size := by rw [output_region_size]; omega
  obtain ⟨hm, hn⟩ := sub_ok hok hroom
  have hinit : WordsAt m0.dmem outputWindowsAddr NativeRustcVm.Data.keccakOutputWindows := hpre.2.1
  have hslice := (hinit.drop (8 * w)).take 8
  rw [packed_word w hw, show 8 * (8 * w) = 64 * w by omega] at hslice
  refine ⟨⟨Mapped.kept' hm hb.kept, hn⟩, hb.bytesAt (pre_areas hpre) hpre.1 hr ?_ hslice⟩
  exact hroom

/-- The code's constant, whose bit `w` is set for the words with one window. -/
abbrev oneWindow : Nat := 18350667281681350655

omit [Labels] in
/-- The test of bit `w` of `oneWindow`: whether word `w` has no second window. -/
theorem second_test {w : Nat} (hw : w < 64) :
    (BinOp.apply .lsrv .W64 (BitVec.ofNat 64 oneWindow) (BitVec.ofNat 64 w)).getLsbD 0 =
      !decide (twoWins w) := by
  have h : ∀ w : Fin 64, (BinOp.apply .lsrv .W64 (BitVec.ofNat 64 oneWindow)
      (BitVec.ofNat 64 w.val)).getLsbD 0 = !decide (twoWins w) := by
    decide +kernel
  exact h ⟨w, hw⟩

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
