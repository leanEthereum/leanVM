module

public import NativeRustcArm.XmssVerify.Codeword.Loop
public import NativeRustcArm.XmssVerify.Epilogue

/-!
# The codeword's blocks around the loop

`b5` zeroes X8 and starts the loop's turn 0 (`b5_step`). After the loop, `b7` sums the 80 digits and
branches to `b73`, which returns 0, unless the sum is 160 (`digitSum`); else `b8` copies the digits
to `2776`, sets the chains' registers and jumps to `b10` (`b78_step`, `AtChainsRegs`): the digits at
`2776`, the registers the chains read, and every other byte of the frame as it was at `b5` outside
the `WriteArea`.
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- **The sum of the digest's 80 digits.** -/
def digitSum (d : List UInt8) : Nat := ((digitsPre d 80).map UInt8.toNat).sum

/-- **After the codeword**, from the machine `m₀` at `b5`: the frame; the bytes outside the
`WriteArea` those of `m₀`; the 80 digits at `2776`; X10 the digits `2776`, X12 `20`, X20 `3056`,
X21 `472`, X25 `136`, X27 `2856`, X28 `0`, X24 `6144`. -/
def AfterCodeword (r : Run) (m₀ m : MachineData) : Prop :=
  r.Frame m ∧ SameOutside m₀.dmem m.dmem (WriteArea r) ∧
    BytesAt m.dmem (r.off copyAt) (digitsPre r.digest 80) ∧
    Run.RegIs m .X10 (r.off copyAt) ∧ Run.RegIs m .X12 20 ∧ Run.RegIs m .X20 (r.off 3056) ∧
    Run.RegIs m .X21 (r.off 472) ∧ Run.RegIs m .X25 136 ∧ Run.RegIs m .X27 (r.off 2856) ∧
    Run.RegIs m .X28 0 ∧ Run.RegIs m .X24 (r.off 6144)

end

public section

variable [NativeRustcArm.Host]

/-- **`b5`**: the loop's turn 0. -/
theorem b5_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) (m : MachineData)
    (h : AtSum r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b6Offset ∧ AtDigits r m 0 st.data) ⟨m, r.pc b5Offset⟩ := by
  obtain ⟨hF, hD, h19, h23, h27, h24⟩ := h
  have hok := ok5_true
  rw [ok5] at hok
  rcases hx : exec b5 (frameS [(.X19, .ptr 0 digestAt)]) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    List.isEmpty_iff, keptRegs, and_assoc] at hok
  obtain ⟨rfl, hmem, hsp, hs8, hs19, hs29, hs23, hs27, hs24⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0)
    (known := [(.X29, .ptr 0 6512), (.X19, .ptr 0 digestAt), (.X23, .ptr 0 digitsAt),
      (.X27, .ptr 0 2856), (.X24, .ptr 0 6144)]) (labels := []) (bounds := []) (aliases := [])
    ⟨hF.2.1, known_ptr h19, known_ptr h23, known_ptr h27, known_ptr h24, trivial⟩ trivial trivial
    trivial
  refine blk r hp b5_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [← b5_next]
    exact hpc
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf hsp hs29 (by simp [Run.frameWrites, hmem]),
    fun _ _ ↦ by rw [hd], by rw [hd]; exact hD, fun i hi ↦ absurd hi (by simp [digitsPre]), ?_,
    regIs_ptr hm' hs19, regIs_ptr hm' hs23, regIs_ptr hm' hs27, regIs_ptr hm' hs24⟩
  exact regIs_lit hm' hs8

omit [NativeRustcArm.Host] in
/-- A byte's number as a loaded word is the byte. -/
theorem byteOf_ofNat_toNat (b : UInt8) : byteOf (BitVec.ofNat 64 b.toNat) 0 = b := by
  unfold byteOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)]
  simp [UInt8.ofNat_toNat]

/-- **The sum and the copy**: from the loop's end, `b7` returns 0 if the digits' sum is not 160,
else `b8` reaches `b10`. -/
theorem b78_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (m₀ m : MachineData) (h : AtDigits r m₀ 20 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (digitSum r.digest ≠ 160 ∧ r.Done false st) ∨ (digitSum r.digest = 160 ∧
        st.pc = r.pc b10Offset ∧ AfterCodeword r m₀ st.data)) ⟨m, r.pc b7Offset⟩ := by
  obtain ⟨hF, hso, hD, hX, h8, h19, h23, h27, h24⟩ := h
  obtain ⟨S, t, hx, hperm, hsp, hs29, harea, hfw⟩ := ok7_spec
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (known := keptRegs) (labels := [])
    (bounds := []) (aliases := [])
    ⟨hF.2.1, known_ptr h23, known_ptr h27, known_ptr h24, trivial⟩ trivial trivial trivial
  have hX80 : BytesAt (r.env m).mem0 ((r.env m).base 0 + BitVec.ofNat 64 digitsAt)
      (digitsPre r.digest 80) := hX
  have hsum : (t.eval (r.env m)).toNat = digitSum r.digest :=
    eval_sum (r.env m) hperm hX80 (length_digitsPre _ _)
  have hcond : (SBool.not (.cmp .eq .W64 t (.lit 160))).eval (r.env m) =
      decide (digitSum r.digest ≠ 160) := by
    have : (t.eval (r.env m) == BitVec.ofNat 64 160) = decide (digitSum r.digest = 160) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro e
        rw [← hsum, e]
        simp
      · intro e
        apply BitVec.eq_of_toNat_eq
        rw [hsum, e]
        simp
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, this, decide_not]
  refine blk r hp b7_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ ?_
  have hF' : r.Frame st.data := Run.Frame.of_match r hpre hF hm' hwf hsp hs29 hfw
  have hso' : SameOutside m.dmem st.data.dmem (WriteArea r) := sameOutside_area hpre hm' hwf harea
  have hpc' := pc_cond hpc
  rw [hcond, b7_next] at hpc'
  by_cases hs : digitSum r.digest = 160
  · have hdec : decide (digitSum r.digest ≠ 160) = false := by simp [hs]
    rw [hdec] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    refine pc_at hpc' ?_
    have hs7 : s7 = S := by simp only [s7, hx]
    have hok := ok8_true
    rw [ok8, hs7] at hok
    rcases hx8 : exec b8 S with _ | ⟨S8, x8⟩
    · rw [hx8] at hok
      exact absurd hok Bool.false_ne_true
    rw [hx8] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, and_assoc] at hok
    obtain ⟨rfl, hsp8, hs29', hs10, hs12, hs20, hs21, hs25, hs27', hs28, hs24', harea8, hcopy,
      hfw8⟩ := hok
    refine blk r hp b8_in_code (List.cons_ne_nil _ _) hx8 hwf hm' fun st2 hm2 hpc2 ↦
      .done _ (.inr ⟨hs, ?_, ?_⟩)
    · have hpc2' : st2.pc = Labels.label label_7 := hpc2
      rw [hpc2']
      exact labelAt r hp b10_in_code rfl
    refine ⟨Run.Frame.of_match r hpre hF hm2 hwf hsp8 hs29' hfw8,
      fun p hp' ↦ (sameOutside_area hpre hm2 hwf harea8 p hp').trans (hso p hp'), ?_,
      regIs_ptr hm2 hs10, regIs_lit hm2 hs12, regIs_ptr hm2 hs20, regIs_ptr hm2 hs21,
      regIs_lit hm2 hs25, regIs_ptr hm2 hs27', regIs_lit hm2 hs28, regIs_ptr hm2 hs24'⟩
    intro i hi
    rw [length_digitsPre] at hi
    rw [r.off_add, show r.off (copyAt + i) = r.base + BitVec.ofNat 64 (copyAt + i) from rfl,
      hm2.mem 0 r.base 6608 rfl _ (by simp only [copyAt]; omega)]
    simp only [memByte, hcopy i hi]
    apply congrArg some
    rw [load_byte (r.env m) hX80 (by rw [length_digitsPre]; exact hi), byteOf_ofNat_toNat,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_digitsPre]; exact hi),
      Option.getD_some]
  · have hdec : decide (digitSum r.digest ≠ 160) = true := by simp [hs]
    rw [hdec] at hpc'
    simp only [↓reduceIte] at hpc'
    rw [labelAt r hp b73_in_code rfl] at hpc'
    exact pc_at hpc' (Eventually.mono (fail_return r hp hpre st.data hF') fun _ hd ↦
      .inl ⟨hs, hd⟩)

end

end NativeRustcArm.XmssVerifyProof.Codeword
