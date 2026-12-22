module

public import NativeRustcVmX64.Program.Evaluate.Mem

/-!
# `evaluate`: from the entry to the blocks' loop (x86-64)

`b0` checks the point's length (`< 64`), `b1` the words' count (word `4`) against `2^|point|`,
either going to `fail12`; `b2` calls `eq_kernel_scaled` on the low coordinates into `low`, `b3`
checks its success, `b4` starts the loop: at `b5` (`I5` with block `0`, the total `0`, the cursor
`HEADER`).
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVmX64.Transcript (after)
open NativeRustcVm (wordOf wordsOf ewOf ewsOf WordAt EWAt EWsAt)

@[expose] public section

/-- The low coordinates' count. -/
abbrev lowN (m0 : MachineData) : Nat := min (pN m0) blockLog
/-- The low coordinates. -/
abbrev lpt (m0 : MachineData) : Array EW := (ewsOf m0.dmem (pA m0) (lowN m0)).toArray
/-- The high coordinates' address and count. -/
abbrev hA (m0 : MachineData) : BitVec 64 := pA m0 + BitVec.ofNat 64 (24 * lowN m0)
abbrev hN (m0 : MachineData) : Nat := pN m0 - lowN m0
/-- The high coordinates. -/
abbrev hpt (m0 : MachineData) : Array EW := (ewsOf m0.dmem (hA m0) (hN m0)).toArray
/-- The low weights. -/
abbrev lowW (m0 : MachineData) : Array EW := eqKernelScaled (lpt m0)
/-- The program. -/
abbrev prg (m0 : MachineData) : NativeVm.Model.Program := progOf m0 (reg m0 .rsi) (reg m0 .rdx)

/-- The loop's variables before block `b` with the total and the cursor `acc`. -/
def s5 (m0 : MachineData) (b : Nat) (acc : EW × Nat) : Ev :=
  { lowN := BitVec.ofNat 64 (lowN m0), size := BitVec.ofNat 64 (2 ^ lowN m0), hp := hA m0,
    hn := BitVec.ofNat 64 (hN m0), blk := BitVec.ofNat 64 b, t0 := acc.1.c0.toBitVec,
    t1 := acc.1.c1.toBitVec, t2 := acc.1.c2.toBitVec }

/-- **The loop's invariant** before block `b`: `low` the weights, the cursor `acc.2` in the frame,
the rest of `evaluate` from block `b`. -/
def I5 (m0 : MachineData) (b : Nat) (acc : EW × Nat) (m : MachineData) : Prop :=
  LowAt m0 m (lowW m0).toList ∧ WordAt m.dmem (fC m0) acc.2.toUInt64 ∧ acc.2 ≤ wN m0 ∧
    b < 2 ^ hN m0 ∧ resE m0 = rest (prg m0) (lowW m0) (hpt m0) b acc

end

public section

variable {m0 : MachineData}

theorem lowN_le : lowN m0 ≤ 13 := Nat.min_le_right _ _

theorem slice_pt : slice m0 (reg m0 .rcx) (reg m0 .r8) = (ewsOf m0.dmem (pA m0) (pN m0)).toArray :=
  rfl

/-- **`evaluate` after its checks**, on the entry's reads. -/
theorem resE_eq (h64 : pN m0 < 64) (hlen : (prg m0).len.toNat = 2 ^ pN m0) :
    resE m0 = rest (prg m0) (lowW m0) (hpt m0) 0 (0, programHeader) := by
  have hs : (slice m0 (reg m0 .rcx) (reg m0 .r8)).size = pN m0 := by simp [slice]
  unfold resE
  rw [evaluate_eq _ _ (by rw [hs]; exact h64) (by rw [hs]; exact hlen), slice_pt,
    List.size_toArray, extract_high, extract_low _ _ (by simp [ewsOf])]
  have hl : (ewsOf m0.dmem (pA m0) (pN m0)).length = pN m0 := by simp [ewsOf]
  rw [hl]

/-- `evaluate` where a check fails. -/
theorem resE_none (h : ¬(pN m0 < 64 ∧ (prg m0).len.toNat = 2 ^ pN m0)) : resE m0 = none := by
  have hs : (slice m0 (reg m0 .rcx) (reg m0 .r8)).size = pN m0 := by simp [slice]
  exact evaluate_none _ _ (by rw [hs]; exact h)

/-- The program's count word (word `4`). -/
theorem len_eq (h : P m0) : (prg m0).len = wordOf m0.dmem (wA m0 + BitVec.ofNat 64 32) := by
  have h5 : 5 ≤ (reg m0 .rdx).toNat := h.hdr
  simp only [prg, progOf, Program.len, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    wordsOf, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

theorem shiftCount_of_lt (y : BitVec 64) (h : y.toNat < 64) : shiftCount .W64 y = y.toNat := by
  unfold shiftCount shiftMask
  rw [toNat_low, show Width.W8.bits = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

theorem trunc_lt (y : BitVec 64) (hy : y.toNat < 2 ^ 32) : (UnOp.apply .trunc .W32 y) = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- `1 << n`. -/
theorem one_shl (n : Nat) (hn : n < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) =
      BitVec.ofNat 64 (2 ^ n) := by
  have hl : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [trunc_lt _ (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [shiftCount_of_lt _ (by omega), hl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by native_decide) hn
  rw [Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by native_decide), Nat.one_mul, Nat.mod_eq_of_lt this]

/-- `x >> n`. -/
theorem shr_n (x : BitVec 64) (n : Nat) (hn : n < 64) :
    BinOp.apply .shr .W64 x (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) = x >>> n := by
  have hl : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [trunc_lt _ (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [shiftCount_of_lt _ (by omega), hl]
  rfl

theorem apart_shrink {a b : BitVec 64} {n n' l : Nat} (h : Apart a n b l) (hn : n' ≤ n) :
    Apart a n' b l := by
  unfold Apart at *; omega

theorem apart_shrink' {a b : BitVec 64} {n l l' : Nat} (h : Apart a n b l) (hl : l' ≤ l) :
    Apart a n b l' := by
  unfold Apart at *; omega

theorem offStack_shrink {m : MachineData} {a : BitVec 64} {n n' s : Nat} (h : OffStack m a n s)
    (hn : n' ≤ n) : OffStack m a n' s := apart_shrink h hn

/-- An input of the entry for a callee below the frame. -/
theorem slice_callee (h : P m0) {mc : MachineData} (hk : Kept m0.dmem mc.dmem)
    (hsp : rspOf mc = stackBelow m0 224) {a : BitVec 64} {n S : Nat} (hS : 224 + S ≤ NE)
    (hr : Readable m0 a n) (ho : OffStack m0 a n NE) : Readable mc a n ∧ OffStack mc a n S :=
  ⟨⟨fun j hj ↦ hk _ (hr.1 j hj), hr.2⟩,
    NativeRustcVmX64.Transcript.apart_callee ho hsp h.st.1 hS⟩

/-- The writable windows are apart from the frame. -/
theorem frame_not_out (h : P m0) {j : Nat} (hj : j < 232) {e : BitVec 64 × Nat} (he : e ∈ rsE m0) :
    ¬InRange e.1 e.2 (stackBelow m0 224 + BitVec.ofNat 64 j) := by
  have ha := (lay h).frame_apart he
  have hnw := (mem_of_allOf (lay h).arr he).2.1
  have g := (lay h).geo
  have hfw : NoWrap (stackBelow m0 224) (224 + 8) := by
    unfold NoWrap; rw [g.base]; have := g.top; have := g.sp; omega
  exact NativeRustcVm.Apart.not_inRange_add ha hfw hnw hj

end

end NativeRustcVmX64.Program.Evaluate
