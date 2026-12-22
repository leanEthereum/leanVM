module

public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVmArm.Arrays.EqKernel.Exec
public import NativeRustcVmArm.Arrays.BufEW
public import NativeRustcVm.Arrays.EqKernel
public meta import NativeRustcVmArm.Arrays.EqKernel.Exec

/-!
# `eq_kernel` on AArch64: the state

`out`'s kernel `K i` of the first `i` coordinates, the size and `point`'s end in the frame
(`Frame`), the body kept by stores into `out` and by `EW::mul`, the loops' invariants (`OInv` at a
round's head, `IInv` at a pair's, `RInv` at a round's end), the blocks' places.
-/

namespace NativeRustcVmArm.Arrays.EqKernel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqKernel NativeVm.Model
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt half1)

public section

/-- `point`. -/
abbrev pt (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- `|point|`. -/
abbrev np (m : MachineData) : Nat := m.regs.X1.toNat
/-- `out`. -/
abbrev out (m : MachineData) : BitVec 64 := m.regs.X2.toBitVec
/-- `|out|`. -/
abbrev len (m : MachineData) : Nat := m.regs.X3.toNat
/-- `point`'s coordinates. -/
abbrev pts (m : MachineData) : List EW := ewsOf m.dmem (pt m) (np m)
/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec - BitVec.ofNat 64 128
/-- The kernel of the first `i` coordinates. -/
abbrev K (m : MachineData) (i : Nat) : List EW := (eqKernel ((pts m).take i).toArray).toList
/-- The body's state. -/
abbrev B (m0 : MachineData) : MachineData → Prop :=
  Body m0 128 eqKernelStack slots (out m0) (24 * len m0)

theorem length_K (m : MachineData) {i : Nat} (h : i ≤ np m) : (K m i).length = 2 ^ i := by
  simp only [K, Array.length_toList, NativeRustcVm.size_eqKernel, List.size_toArray,
    List.length_take, NativeRustcVm.length_ewsOf, Nat.min_eq_left h]

theorem K_zero (m : MachineData) : K m 0 = [1] := rfl

/-- Coordinate `i`. -/
abbrev rr (m : MachineData) (i : Nat) : EW := (pts m).getD i 0

theorem rr_eq (m : MachineData) {i : Nat} (h : i < np m) :
    rr m i = (pts m)[i]'(by simp; exact h) := by
  simp only [rr, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < (pts m).length by simp; exact h), Option.getD_some]

theorem K_succ (m : MachineData) {i : Nat} (h : i < np m) :
    K m (i + 1) = (K m i).map (· * (1 + rr m i)) ++ (K m i).map (· * rr m i) := by
  rw [rr_eq m h]
  exact NativeRustcVm.eqKernel_take_succ _ _

theorem K_np (m : MachineData) : K m (np m) = (eqKernel (slice m m.regs.X0 m.regs.X1)).toList := by
  simp only [K, slice]
  rw [List.take_of_length_le (by simp)]

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 128 := by native_decide

theorem all_slotted (r : XReg) (h : calleeSaved r = true) : r ∈ slots.map (·.2) := by
  cases r <;> simp_all [calleeSaved, slots]

theorem eqKernelStack_eq : eqKernelStack = 720 := rfl

/-- A byte of the frame is not one of `out`'s. -/
theorem frame_not_out {m0 : MachineData} (hpre : EqKernelPre m0) {j : Nat} (hj : j < 128) :
    ¬InRange (out m0) (24 * len m0) (fb m0 + BitVec.ofNat 64 j) := by
  obtain ⟨hS, -, -, ⟨⟨-, hnO⟩, hoO⟩, -⟩ := hpre
  have hSle : eqKernelStack ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
  rw [eqKernelStack_eq] at hSle
  have e : fb m0 + BitVec.ofNat 64 j = stackBelow m0 eqKernelStack + BitVec.ofNat 64 (592 + j) := by
    unfold stackBelow fb
    rw [eqKernelStack_eq]
    bv_omega
  rw [e]
  exact not_inRange_of_apart (Or.symm hoO) (stack_noWrap hS) hnO
    (by rw [eqKernelStack_eq]; omega)

/-- **Memory changed in `out` only** keeps the body. -/
theorem B.of_out {m0 st st' : MachineData} (hpre : EqKernelPre m0) (hb : B m0 st)
    (hsp : st'.regs.SP = st.regs.SP)
    (hsame : ∀ p, ¬InRange (out m0) (24 * len m0) p → st'.dmem.get? p = st.dmem.get? p)
    (hk : Kept st.dmem st'.dmem) : B m0 st' :=
  ⟨by rw [hsp]; exact hb.sp, fun p hp i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [NativeRustcVm.addr_add, hsame _ (frame_not_out hpre (by have := slots_le p hp; omega)),
        ← NativeRustcVm.addr_add]
      exact hb.frame p hp i (by simpa using hi),
    fun r hr hn ↦ absurd (all_slotted r hr) hn,
    fun p hp ↦ by rw [hsame p fun h ↦ hp (Or.inl h)]; exact hb.same p hp,
    fun p h ↦ hk p (hb.kept p h)⟩

abbrev tmp (m : MachineData) : BitVec 64 := fb m + 8#64

/-- The frame sits at the top of the function's stack region. -/
theorem frame_to_stack {m0 : MachineData} (hS : StackOk m0 eqKernelStack) {p : BitVec 64}
    (h : InRange (fb m0) 128 p) : InRange (stackBelow m0 eqKernelStack) eqKernelStack p :=
  inRange_stack (F := 0) (n := 128) (by native_decide) hS.2.1 (by simpa using h)

theorem tmp_to_frame {m0 : MachineData} {p : BitVec 64} (h : InRange (tmp m0) 24 p) :
    InRange (fb m0) 128 p := inRange_mono (c := 8) h (by native_decide)

/-- A word from a specified region. -/
theorem load_word [Labels] {st : MachineData} {rs : List (BitVec 64 × Nat)} {r o n : Nat}
    {a : BitVec 64} {w : UInt64} (hr : rs[r]? = some (a, n))
    (h : WordAt st.dmem (a + BitVec.ofNat 64 o) w) :
    (Env.ofMachine st rs).load r o 8 = w.toBitVec := by
  rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf w.toBitVec)) (by simp)
    (by rw [Env.base_ofMachine_eq, hr, byteOf_wordBytes]; exact h), ofInt_ofBytes_byteOf]

/-- `lsl #1` as rustc writes it (`ubfm #63, #62`): the double. -/
theorem lsl1 (x : BitVec 64) : UnOp.apply (.ubfm 63 62) .W64 x = BitVec.ofNat 64 (2 * x.toNat) := by
  simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64]
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, toNat_take', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- **The entry block**, writing into the frame (region 0) and `out[0]` (region 1). -/
theorem Body.of_entry2 [Labels] {m0 st : MachineData} {F S : Nat} {slots : List (Nat × XReg)}
    {oa : BitVec 64} {on : Nat} {o : BitVec 64} {n : Nat} {S' : SState} (hS : StackOk m0 S)
    (hF : F ≤ S)
    (hwf : (Env.ofMachine m0 [(m0.regs.SP.toBitVec - BitVec.ofNat 64 F, F), (o, n)]).WF)
    (hm : Match (Env.ofMachine m0 [(m0.regs.SP.toBitVec - BitVec.ofNat 64 F, F), (o, n)]) S' st)
    (hsp : S'.sp = .ptr 0 0)
    (hw : ∀ p ∈ slots, p.1 + 8 ≤ F ∧ ∀ i < 8, findWrite 0 (p.1 + i) S'.mem = some (.reg p.2, i))
    (hregs : ∀ r ∈ calleeRegs, inSlots slots r = false → S'.reg r = some (.reg r))
    (hmem : ∀ w ∈ S'.mem, (w.r = 0 ∧ w.off + w.n ≤ F) ∨ (w.r = 1 ∧ w.off + w.n ≤ n))
    (hin : ∀ p, InRange o n p → InRange oa on p) : Body m0 F S slots oa on st := by
  have hSle : S ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
  refine ⟨?_, slotsAt_of_writes hm hw, fun r hr hn ↦ ?_, fun p hp ↦ ?_, hm.kept hwf⟩
  · rw [hm.sp, hsp]; simp [Sym.eval]
  · apply UInt64.toBitVec_inj.mp
    rw [hm.regs r _ (hregs r (mem_calleeRegs hr) (inSlots_false hn))]
    rfl
  · refine BufEW.same_of_regions01 hm hwf hmem p (fun h ↦ hp (Or.inr ?_)) (fun h ↦ hp (Or.inl (hin p h)))
    exact inRange_stack (F := 0) (n := F) (by omega) hSle (by simpa using h)

/-- `EWsAt` kept where memory is unchanged. -/
theorem ewsAt_keep {d d' : DataMem} {O : BitVec 64} {c : Nat} {xs : List EW}
    (h : EWsAt d (O + BitVec.ofNat 64 c) xs)
    (he : ∀ t, c ≤ t → t < c + 24 * xs.length →
      d'.get? (O + BitVec.ofNat 64 t) = d.get? (O + BitVec.ofNat 64 t)) :
    EWsAt d' (O + BitVec.ofNat 64 c) xs :=
  bytesAt_congr h fun t ht ↦ by
    rw [length_flatMap_ewBytes] at ht
    rw [NativeRustcVm.addr_add]
    exact he _ (by omega) (by omega)

/-- A byte of `out` outside element `y`. -/
theorem not_in_elem {O : BitVec 64} {L x y : Nat} (hO : O.toNat + 24 * L ≤ 2 ^ 64)
    (hx : x < 24 * L) (hy : y < L) (h : x < 24 * y ∨ 24 * y + 24 ≤ x) :
    ¬InRange (O + BitVec.ofNat 64 (24 * y)) 24 (O + BitVec.ofNat 64 x) := by
  rw [inRange_iff (show (O + BitVec.ofNat 64 (24 * y)).toNat + 24 ≤ 2 ^ 64 by
    rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
  omega

/-- `1 << y` as the executor evaluates `lsl`, for `y < 64`. -/
theorem one_shl_toNat (y : BitVec 64) (hy : y.toNat < 64) :
    (1#64 <<< (y.toNat % RegWidth.W64.bits)).toNat = 2 ^ y.toNat := by
  rw [show y.toNat % RegWidth.W64.bits = y.toNat from Nat.mod_eq_of_lt hy]
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hy)]

/-- The size stored at `[sp]`. -/
theorem size_eval [Labels] {m0 : MachineData} (h64 : np m0 < 64) (rs : List (BitVec 64 × Nat)) :
    sizeSym.eval (Env.ofMachine m0 rs) = BitVec.ofNat 64 (2 ^ np m0) := by
  apply BitVec.eq_of_toNat_eq
  simp only [sizeSym]
  sym_simp
  simp only [Env.ofMachine_regs]
  rw [one_shl_toNat (m0.regs.getXReg .X1).toBitVec h64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by native_decide) h64)]
  rfl

/-- `out[0] = 1`, stored by the prologue in region 1. -/
theorem out0_of [Labels] {m0 st : MachineData} {S : SState} {a : BitVec 64} {n : Nat}
    (hm : Match (Env.ofMachine m0 [(a, n), (out m0, 24)]) S st)
    (h0 : ∀ i < 8, findWrite 1 (0 + i) S.mem = some (.lit 1, i))
    (h8 : ∀ i < 8, findWrite 1 (8 + i) S.mem = some (.lit 0, i))
    (h16 : ∀ i < 8, findWrite 1 (16 + i) S.mem = some (.lit 0, i)) :
    EWsAt st.dmem (out m0) (K m0 0) := by
  rw [K_zero, NativeRustcVm.ewsAt_singleton, NativeRustcVm.ewAt_iff]
  have a0 := BufEW.wordAt_of_writeSym hm (r := 1) (o := 0) rfl (by native_decide) h0
  have a1 := BufEW.wordAt_of_writeSym hm (r := 1) (o := 8) rfl (by native_decide) h8
  have a2 := BufEW.wordAt_of_writeSym hm (r := 1) (o := 16) rfl (by native_decide) h16
  rw [add_ofNat_zero] at a0
  exact ⟨a0, a1, a2⟩

theorem pow_facts {m0 : MachineData} (hle : 2 ^ np m0 ≤ len m0) {i : Nat} (h : i < np m0) :
    0 < 2 ^ i ∧ 2 * 2 ^ i ≤ len m0 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ np m0 from h)
  rw [Nat.pow_succ] at this
  exact ⟨Nat.two_pow_pos i, by omega⟩

/-! ## The invariants -/

/-- Registers shared by the entry to a round, each pair, and the end of the round. -/
structure RoundRegs (m0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  size : s.regs.X19.toNat = 2 ^ np m0
  capacity : s.regs.X20 = m0.regs.X3
  output : s.regs.X21.toBitVec = out m0
  coord : s.regs.X22.toBitVec = pt m0 + BitVec.ofNat 64 (24 * i)
  success : s.regs.X23 = 1
  stop : s.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 (24 * np m0)
  stride : s.regs.X26 = 24
  width : s.regs.X27.toNat = 2 ^ i

theorem RoundRegs.keep {m0 s s' : MachineData} {i : Nat} (h : RoundRegs m0 i s)
    (he : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X25, .X26, .X27],
      s'.regs.getXReg r = s.regs.getXReg r) : RoundRegs m0 i s' := by
  obtain ⟨h19, h20, h21, h22, h23, h25, h26, h27⟩ := h
  exact ⟨(congrArg UInt64.toNat (he .X19 (by simp))).trans h19, (he .X20 (by simp)).trans h20,
    (congrArg UInt64.toBitVec (he .X21 (by simp))).trans h21,
    (congrArg UInt64.toBitVec (he .X22 (by simp))).trans h22, (he .X23 (by simp)).trans h23,
    (congrArg UInt64.toBitVec (he .X25 (by simp))).trans h25, (he .X26 (by simp)).trans h26,
    (congrArg UInt64.toNat (he .X27 (by simp))).trans h27⟩

structure OInv (m0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : B m0 s
  lt : i < np m0
  regs : RoundRegs m0 i s
  ker : EWsAt s.dmem (out m0) (K m0 i)

structure IInv (m0 : MachineData) (i j : Nat) (s : MachineData) : Prop where
  body : B m0 s
  lt : i < np m0
  jlt : j < 2 ^ i
  regs : RoundRegs m0 i s
  count : s.regs.X28.toNat = 2 ^ i - j
  low : s.regs.X24.toBitVec = out m0 + BitVec.ofNat 64 (24 * j)
  high : s.regs.X29.toBitVec = out m0 + BitVec.ofNat 64 (24 * (2 ^ i + j))
  lo : EWsAt s.dmem (out m0) (half1 (K m0 i) (rr m0 i) j)
  hi : EWsAt s.dmem (out m0 + BitVec.ofNat 64 (24 * 2 ^ i)) (((K m0 i).take j).map (· * rr m0 i))

structure RInv (m0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : B m0 s
  lt : i < np m0
  regs : RoundRegs m0 i s
  ker : EWsAt s.dmem (out m0) (K m0 (i + 1))

/-- The postcondition, reached. -/
abbrev Post (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ EqKernelPost m0 s.data

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b5Offset) :=
  b5_in_code.trans hp.1 (by simp [b5])
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b6Offset) :=
  b6_in_code.trans hp.1 (by simp [b6])
theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b7Offset) :=
  b7_in_code.trans hp.1 (by simp [b7])
theorem hb8 (hp : Placed code k) : b8.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b8Offset) :=
  b8_in_code.trans hp.1 (by simp [b8])
theorem hb9 (hp : Placed code k) : b9.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b9Offset) :=
  b9_in_code.trans hp.1 (by simp [b9])
theorem hb10 (hp : Placed code k) : b10.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b10Offset) :=
  b10_in_code.trans hp.1 (by simp [b10])
theorem hb11 (hp : Placed code k) : b11.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EqKernel.b11Offset) :=
  b11_in_code.trans hp.1 (by simp [b11])

theorem lbl_entry (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b0Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.EqKernel.entryOffset) NativeRustcVmArm.Vm.EqKernel.entry_at
theorem lbl_2 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.EqKernel.label_2 = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b2Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.EqKernel.b2Offset) NativeRustcVmArm.Vm.EqKernel.label_2_at
theorem lbl_4 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.EqKernel.label_4 = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b4Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.EqKernel.b4Offset) NativeRustcVmArm.Vm.EqKernel.label_4_at
theorem lbl_5 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.EqKernel.label_5 = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b5Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.EqKernel.b5Offset) NativeRustcVmArm.Vm.EqKernel.label_5_at
theorem lbl_8 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.EqKernel.label_8 = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b8Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.EqKernel.b8Offset) NativeRustcVmArm.Vm.EqKernel.label_8_at

theorem lbl_9 (hp : Placed code k) : Labels.label label_9 = Host.addrOf (k + b11Offset) :=
  hp.label (j := b11Offset) label_9_at

end

end NativeRustcVmArm.Arrays.EqKernel
