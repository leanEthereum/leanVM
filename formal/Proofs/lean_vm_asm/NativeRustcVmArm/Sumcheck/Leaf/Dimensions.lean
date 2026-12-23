module

public import NativeRustcVmArm.Sumcheck.Leaf.DimensionsExec
public import NativeRustcVmArm.Sumcheck.Leaf.Input
public import NativeRustcVmArm.Sumcheck.Leaf.Entry
public import NativeRustcVmArm.Sumcheck.RowsLeaf
public meta import NativeRustcVmArm.Sumcheck.Leaf.DimensionsExec

/-! Read the selected row's shape; the checks for a missing row do not fire on `RowsAt`. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model
open NativeRustcVmArm.Sumcheck.RowsLeaf (lsl3 add64 sub64 mul64 ofNat_sub ofNat_mul ofNat_ult ofNat_beq)

@[expose] public section

abbrev k (m : MachineData) := m.regs.X4.toNat
abbrev nBlocks (r : RowsW) := width r / 17

/-- The dimensions established by `b1`, shared by its two successors. -/
structure Shape (m : MachineData) (r : RowsW) (d : MachineData) : Prop where
  args : Args m d
  x8 : d.regs.X8.toBitVec = BitVec.ofNat 64 r.row
  x24 : d.regs.X24.toBitVec = BitVec.ofNat 64 r.zeros
  x25 : d.regs.X25.toBitVec = BitVec.ofNat 64 (17 * nBlocks r)
  x27 : d.regs.X27.toBitVec = BitVec.ofNat 64 r.bytes.length

/-- Registers shared by the first execution of the tail and by the path from the whole loop. -/
structure Last (m : MachineData) (r : RowsW) (P : BitVec 64) (d : MachineData) : Prop where
  x9 : d.regs.X9.toBitVec = BitVec.ofNat 64 (rowStart r (k m))
  x10 : d.regs.X10.toBitVec = BitVec.ofNat 64 (rowEnd r (k m))
  x20 : d.regs.X20 = m.regs.X0
  x21 : d.regs.X21 = m.regs.X1
  x23 : d.regs.X23.toBitVec = P
  x24 : d.regs.X24.toBitVec = BitVec.ofNat 64 r.zeros
  x25 : d.regs.X25.toBitVec = BitVec.ofNat 64 (17 * nBlocks r)
  x26 : d.regs.X26.toBitVec = BitVec.ofNat 64 (8 * r.row)
  x29 : d.regs.X29 = m.regs.X2

/-- Registers and spill slots available to the whole-block path at `b82`. -/
structure Whole (m : MachineData) (r : RowsW) (P : BitVec 64) (d : MachineData) : Prop where
  x8 : d.regs.X8.toBitVec = BitVec.ofNat 64 r.row
  x20 : d.regs.X20 = m.regs.X0
  x21 : d.regs.X21 = m.regs.X1
  x22 : d.regs.X22 = m.regs.X4
  x23 : d.regs.X23.toBitVec = P
  x24 : d.regs.X24.toBitVec = BitVec.ofNat 64 r.zeros
  x25 : d.regs.X25.toBitVec = BitVec.ofNat 64 (17 * nBlocks r)
  x26 : d.regs.X26.toBitVec = BitVec.ofNat 64 (8 * r.row)
  x27 : d.regs.X27.toBitVec = BitVec.ofNat 64 r.bytes.length
  x28 : d.regs.X28.toBitVec = BitVec.ofNat 64 (k m * (8 * r.row))
  x29 : d.regs.X29 = m.regs.X2
  s36 : NativeRustcVm.BytesAt d.dmem (off (fb m) 36) (List.replicate 4 0)
  s40 : NativeRustcVm.WordAt d.dmem (off (fb m) 40) (rowEnd r (k m)).toUInt64
  s48 : NativeRustcVm.WordAt d.dmem (off (fb m) 48) (rowStart r (k m)).toUInt64

end

public section

variable {m d d' : MachineData} {r : RowsW} {a : NativeRustcVm.Region} {P : BitVec 64}

private theorem keep [Labels] {S T : SState} {e : Env} (h : Match e S d) (h' : Match e T d')
    {rs : List XReg} (hs : Keep S rs) (ht : Keep T rs) :
    ∀ x ∈ rs, d'.regs.getXReg x = d.regs.getXReg x :=
  fun x hx ↦ Match.reg_eq h h' (hs x hx) (ht x hx)

private theorem bvNat (x : UInt64) : x.toBitVec = BitVec.ofNat 64 x.toNat := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]
  rfl

private theorem firstIndex_eval : ∀ w < 65,
    let x := BitVec.ofNat 64 (8 * w)
    let n := UnOp.apply (.ubfm 32 63) .W64 (BinOp.apply .mul .W64
      (UnOp.apply .trunc .W32 (BinOp.apply .and .W64 x 65535)) 31580642)
    BinOp.apply .add .W64 n (UnOp.apply (.shift .LSL 4) .W64 n) =
      BitVec.ofNat 64 (17 * (w / 17)) := by native_decide

private abbrev rowsEnv (m d : MachineData) := frameEnv m d 352 [(rowsPtr m, 48)]

private theorem Input.keepRowWord (g : Input m a r P) (h : StackOk m keccak256WordsLeafStack)
    (hb : Body m d) {o : Nat} {w : UInt64} (ho : o + 8 ≤ 48)
    (hw : NativeRustcVm.WordAt m.dmem (off (rowsPtr m) o) w) :
    NativeRustcVm.WordAt d.dmem (off (rowsPtr m) o) w := by
  have hn := g.rWrap
  have hN : (rowsPtr m).toNat + 48 ≤ 2 ^ 64 := hn
  have hx : (off (rowsPtr m) o).toNat = (rowsPtr m).toNat + o := toNat_off (by omega)
  have hap := g.rStack
  unfold NativeRustcVm.Apart at hap
  refine NativeRustcVm.BytesAt.of_sameOutside_apart hw hb.same ?_ ?_ (stack_nw h)
  · unfold NativeRustcVm.Apart; rw [length_wordBytes]; omega
  · unfold NativeRustcVm.NoWrap; rw [length_wordBytes]; omega

private theorem Input.rowsMap (g : Input m a r P) : Mapped m.dmem (rowsPtr m) 48 := by
  obtain ⟨_, hr⟩ := g.ra
  have hword (j : Nat) (hj : j < 6) : ∃ w, NativeRustcVm.WordAt m.dmem (off (rowsPtr m) (8 * j)) w := by
    interval_cases j
    · exact ⟨_, by simpa only [Nat.mul_zero, off_zero] using g.base⟩
    · exact ⟨_, g.size⟩
    · exact ⟨_, hr.positions_ptr⟩
    · exact ⟨_, hr.positions_len⟩
    · exact ⟨_, hr.row⟩
    · exact ⟨_, hr.zeros⟩
  intro i hi
  obtain ⟨_, hw⟩ := hword (i / 8) (by omega)
  have hw' := NativeRustcVmArm.Sumcheck.RowsLeaf.mapped_of_word hw (i % 8) (by omega)
  rwa [off_add, show 8 * (i / 8) + i % 8 = i by omega] at hw'

private theorem Input.envWF (g : Input m a r P) (h : StackOk m keccak256WordsLeafStack) (hb : Body m d) :
    (rowsEnv m d).WF := Env.wf_of
  ⟨⟨frame_map h hb.frame.kept, frame_nw h⟩, ⟨Mapped.keeps g.rowsMap hb.frame.kept, g.rWrap⟩, trivial⟩
  (List.pairwise_pair.mpr (Apart.symm' (apart_frame g.rStack h.2.1 (by native_decide))))

private theorem Input.envMatch [Labels] (h : StackOk m keccak256WordsLeafStack) (hb : Body m d)
    (hx : d.regs.X23 = m.regs.X3) : Match (rowsEnv m d) rowsS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_al h, rfl, nofun, trivial⟩
    (hb.frame.sp.trans (eval_ptr00 (F := 352) _ rfl).symm)
    ⟨known_ptr rfl (congrArg UInt64.toBitVec hx), trivial⟩ trivial trivial trivial

private theorem Body.rowsStep [Labels] (h : StackOk m keccak256WordsLeafStack) (hb : Body m d)
    {S : SState} (hwf : (rowsEnv m d).WF) (hm : Match (rowsEnv m d) S d')
    (hok : MidOk slots S = true) (hW : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 352) : Body m d' := by
  have hs := sameOutside_region hwf hm (r := 0) rfl fun w hw ↦ ⟨(hW w hw).1, Nat.zero_le _, (hW w hw).2⟩
  exact ⟨hb.frame.of_block hwf hm hok slots_le, fun p hp ↦
    (hs p (fun hq ↦ hp (stk_frame h hq))).trans (hb.same p hp)⟩

section
variable [Labels] {e : Env}

/-- A valid row makes both multiply and subtraction overflow checks false. -/
private theorem rowArithmetic (g : Input m a r P)
    (h8 : e.regs .X8 = BitVec.ofNat 64 r.row)
    (h22 : e.regs .X22 = BitVec.ofNat 64 (k m))
    (h27 : e.regs .X27 = BitVec.ofNat 64 r.bytes.length) :
    rowSize.eval e = BitVec.ofNat 64 (8 * r.row) ∧
    skipped.eval e = BitVec.ofNat 64 (k m * (8 * r.row)) ∧
    endOff.eval e = BitVec.ofNat 64 (rowEnd r (k m)) ∧
    startOff.eval e = BitVec.ofNat 64 (rowStart r (k m)) ∧
    hasHigh.eval e = 0#64 ∧ noBorrow.eval e = true ∧ noShort.eval e = true := by
  obtain ⟨_, hr⟩ := g.ra
  have hW : r.zeros + r.row ≤ 64 := hr.width_le
  have hE : k m * (8 * r.row) + 8 * r.row ≤ r.bytes.length := g.ends
  have hL := g.len
  have hK : k m < 2 ^ 64 := m.regs.X4.toNat_lt
  have hs : rowSize.eval e = BitVec.ofNat 64 (8 * r.row) := by
    change UnOp.apply (.ubfm 61 60) .W64 (e.regs .X8) = _
    rw [h8, lsl3, NativeRustcVmArm.Sumcheck.RowsLeaf.toNat_ofNat_lt (by omega)]
  have hm : skipped.eval e = BitVec.ofNat 64 (k m * (8 * r.row)) := by
    change BinOp.apply .mul .W64 (e.regs .X22) (rowSize.eval e) = _
    rw [h22, hs, mul64, ofNat_mul]
  have hend : endOff.eval e = BitVec.ofNat 64 (rowEnd r (k m)) := by
    change BinOp.apply .sub .W64 (e.regs .X27) (skipped.eval e) = _
    rw [h27, hm, sub64, ofNat_sub (by omega) (by omega)]
  have hstart : startOff.eval e = BitVec.ofNat 64 (rowStart r (k m)) := by
    change BinOp.apply .sub .W64 (endOff.eval e) (rowSize.eval e) = _
    rw [hend, hs, sub64, ofNat_sub (by unfold rowEnd; omega) (by unfold rowEnd; omega)]
    congr 1
    simp only [rowEnd, rowStart, Nat.add_mul, Nat.one_mul]
    omega
  have hup : (Sym.bin .umulh .W64 (.reg .X22) rowSize).eval e = 0#64 := by
    change BinOp.apply .umulh .W64 (e.regs .X22) (rowSize.eval e) = _
    rw [h22, hs]
    exact NativeRustcVmArm.Sumcheck.RowsLeaf.umulh_small (by omega) hK (by omega)
  have hb : CmpOp.apply .ult .W64 (e.regs .X27) (skipped.eval e) = false := by
    rw [h27, hm]
    simp only [CmpOp.apply, low_W64]
    rw [ofNat_ult (by omega) (by omega)]
    exact decide_eq_false (by omega)
  have hge : noShort.eval e = true := by
    change (!CmpOp.apply .ult .W64 (endOff.eval e) (rowSize.eval e)) = true
    rw [hend, hs]
    simp only [CmpOp.apply, low_W64]
    rw [ofNat_ult (by unfold rowEnd; omega) (by omega)]
    simp [show ¬ rowEnd r (k m) < 8 * r.row by unfold rowEnd; omega]
  refine ⟨hs, hm, hend, hstart, ?_, ?_, hge⟩
  · change (if CmpOp.apply .eq .W64 0 ((Sym.bin .umulh .W64 (.reg .X22) rowSize).eval e)
      then 0 else BitVec.ofNat 64 1) = _
    rw [hup]
    rfl
  · change (!CmpOp.apply .ult .W64 (e.regs .X27) (skipped.eval e)) = true
    rw [hb]
    rfl

end

variable [Host] {c : Nat}

/-- The row fits, so the final rate block starts at `b13`. -/
theorem startLast (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b12Offset))
    (hb : Body m st.data) (hs : Last m r P st.data) {f : Nat → UInt64}
    (hL : LanesAt st.data.dmem m f) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b13Offset) → Body m st'.data → Last m r P st'.data →
      LanesAt st'.data.dmem m f → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := frameWF h hb
  have hm := frameMatch h hb
  have hL' := g.len
  have hE : k m * (8 * r.row) + 8 * r.row ≤ r.bytes.length := g.ends
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hm0, hk⟩ := ok_b12
  have hB := hb.frameStep h hf hm' hok (fun w hw ↦ by rw [hm0] at hw; cases hw)
  have hk' := keep hm hm' (by decide : Keep frameS [.X9, .X10, .X20, .X21, .X23, .X24, .X25, .X26, .X29]) hk
  have hcond : CmpOp.apply .ult .W64 st.data.regs.X10.toBitVec st.data.regs.X26.toBitVec = false := by
    rw [hs.x10, hs.x26]
    simp only [CmpOp.apply, low_W64]
    rw [ofNat_ult (by unfold rowEnd; omega) (by omega)]
    exact decide_eq_false (by unfold rowEnd; omega)
  have hnext : st'.pc = Host.addrOf (c + b13Offset) := by
    simpa only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs,
      show CmpOp.apply .ult .W64 (st.data.regs.getXReg .X10).toBitVec
        (st.data.regs.getXReg .X26).toBitVec = false from hcond,
      Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b12_next] using hpc'
  exact cont st' hnext hB
    ⟨(congrArg UInt64.toBitVec (hk' .X9 (by simp))).trans hs.x9,
      (congrArg UInt64.toBitVec (hk' .X10 (by simp))).trans hs.x10,
      (hk' .X20 (by simp)).trans hs.x20, (hk' .X21 (by simp)).trans hs.x21,
      (congrArg UInt64.toBitVec (hk' .X23 (by simp))).trans hs.x23,
      (congrArg UInt64.toBitVec (hk' .X24 (by simp))).trans hs.x24,
      (congrArg UInt64.toBitVec (hk' .X25 (by simp))).trans hs.x25,
      (congrArg UInt64.toBitVec (hk' .X26 (by simp))).trans hs.x26,
      (hk' .X29 (by simp)).trans hs.x29⟩
    (by rw [hm'.dmem_eq hf hm0]; exact hL)

private theorem shortPath (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b2Offset))
    (hb : Body m st.data) (s : Shape m r st.data)
    (hL : LanesAt st.data.dmem m (fun _ ↦ 0)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b13Offset) → Body m st'.data → Last m r P st'.data →
      LanesAt st'.data.dmem m (fun _ ↦ 0) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let e := rowsEnv m st.data
  have hf : e.WF := g.envWF h hb
  have hm : Match e rowsS st.data := Input.envMatch h hb s.args.x23
  obtain ⟨hSize, -, hEnd, hStart, hM, hB, -⟩ :=
    rowArithmetic (e := e) g s.x8 ((congrArg UInt64.toBitVec s.args.x22).trans (bvNat _)) s.x27
  have hFlag : shortFlag.eval e = 0#64 := by
    change (if noBorrow.eval e then UnOp.apply .trunc .W32 (hasHigh.eval e) else 1) = _
    rw [hB, hM]
    rfl
  have hP : (Sym.load 1 0 8).eval e = P := by
    have hW := g.keepRowWord h hb (o := 0) (by native_decide)
      (by rw [off_zero]; exact g.base)
    exact (load_ofMachine (o := 0) rfl hW).trans (UInt64.toBitVec_ofBitVec P)
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hm0, h9, h10, h23, h26, hk⟩ := ok_b2
  have hb' := hb.rowsStep h hf hm' hok (fun w hw ↦ by rw [hm0] at hw; cases hw)
  have hr := keep hm hm' (by decide : Keep rowsS [.X20, .X21, .X24, .X25, .X29]) hk
  have hd := hm'.dmem_eq hf hm0
  have hPc : st'.pc = Host.addrOf (c + b3Offset) := by
    change PcOk e _ _ _ at hpc'
    have hf' : (SBool.bit .W32 shortFlag 0).eval e = false := by
      simp only [SBool.eval, hFlag]
      rfl
    simpa only [PcOk, hf', Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b2_next] using hpc'
  have hf' := frameWF h hb'
  have hm'0 := frameMatch h hb'
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hf' hPc hm'0 fun st'' hm'' hpc'' ↦ ?_
  rw [ok_b3] at hm''
  have hmem : frameS.mem = [] := rfl
  have hb'' := hb'.frameStep h hf' hm'' (by native_decide)
    (fun w hw ↦ by rw [hmem] at hw; cases hw)
  have hd' := hm''.dmem_eq hf' hmem
  have hr' := keep hm'0 hm''
    (by decide : Keep frameS [.X9, .X10, .X20, .X21, .X23, .X24, .X25, .X26, .X29])
    (by native_decide)
  have hPc12 : st''.pc = Host.addrOf (c + b12Offset) := by
    simpa only [PcOk, hp.label (j := b12Offset) label_8_at] using hpc''
  refine startLast hp h g hPc12 hb'' ?_ ?_ cont
  · exact ⟨(congrArg UInt64.toBitVec (hr' .X9 (by simp))).trans ((hm'.regs .X9 _ h9).trans hStart),
      (congrArg UInt64.toBitVec (hr' .X10 (by simp))).trans ((hm'.regs .X10 _ h10).trans hEnd),
      (hr' .X20 (by simp)).trans ((hr .X20 (by simp)).trans s.args.x20),
      (hr' .X21 (by simp)).trans ((hr .X21 (by simp)).trans s.args.x21),
      (congrArg UInt64.toBitVec (hr' .X23 (by simp))).trans ((hm'.regs .X23 _ h23).trans hP),
      (congrArg UInt64.toBitVec ((hr' .X24 (by simp)).trans (hr .X24 (by simp)))).trans s.x24,
      (congrArg UInt64.toBitVec ((hr' .X25 (by simp)).trans (hr .X25 (by simp)))).trans s.x25,
      (congrArg UInt64.toBitVec (hr' .X26 (by simp))).trans ((hm'.regs .X26 _ h26).trans hSize),
      (hr' .X29 (by simp)).trans ((hr .X29 (by simp)).trans s.args.x29)⟩
  · have hd1 : st'.data.dmem = st.data.dmem := hd
    have hd2 : st''.data.dmem = st'.data.dmem := hd'
    rw [hd2, hd1]
    exact hL

private theorem longPath (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b4Offset))
    (hb : Body m st.data) (s : Shape m r st.data)
    (hL : LanesAt st.data.dmem m (fun _ ↦ 0)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b82Offset) → Body m st'.data → Whole m r P st'.data →
      LanesAt st'.data.dmem m (fun _ ↦ 0) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let e := rowsEnv m st.data
  have hf : e.WF := g.envWF h hb
  have hm : Match e rowsS st.data := Input.envMatch h hb s.args.x23
  obtain ⟨hSize, hSkip, hEnd, hStart, hM, hB, hS⟩ :=
    rowArithmetic (e := e) g s.x8 ((congrArg UInt64.toBitVec s.args.x22).trans (bvNat _)) s.x27
  have hb0 : CmpOp.apply .ult .W64 (e.regs .X27) (skipped.eval e) = false := by
    change (!CmpOp.apply .ult .W64 (e.regs .X27) (skipped.eval e)) = true at hB
    cases he : CmpOp.apply .ult .W64 (e.regs .X27) (skipped.eval e) <;> simp [he] at hB ⊢
  have hFlag : fullFlag.eval e = 1#64 := by
    change BinOp.apply .bic .W32 (if CmpOp.apply .ult .W64 (e.regs .X27) (skipped.eval e)
      then 0 else 1) (UnOp.apply .trunc .W32 (hasHigh.eval e)) = _
    rw [hb0, hM]
    rfl
  have hP : (Sym.load 1 0 8).eval e = P := by
    have hW := g.keepRowWord h hb (o := 0) (by native_decide)
      (by rw [off_zero]; exact g.base)
    exact (load_ofMachine (o := 0) rfl hW).trans (UInt64.toBitVec_ofBitVec P)
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hf hpc hm fun st' hm' hpc' ↦ ?_
  have hPc : st'.pc = Host.addrOf (c + b5Offset) := by
    change PcOk e _ _ _ at hpc'
    have hf' : (SBool.bit .W32 fullFlag 0).not.eval e = false := by
      simp only [SBool.eval, hFlag]
      rfl
    simpa only [PcOk, hf', Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b4_next] using hpc'
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hf hPc hm' fun st'' hm'' hpc'' ↦ ?_
  obtain ⟨hok, hmW, h36, h40, h48, h23, h26, h28, hk⟩ := ok_b5
  have hb' := hb.rowsStep h hf hm'' hok (fun w hw ↦ ⟨(hmW w hw).1, by have := (hmW w hw).2.2; omega⟩)
  have hr := keep hm hm'' (by decide : Keep rowsS [.X8, .X20, .X21, .X22, .X24, .X25, .X27, .X29]) hk
  have hPc82 : st''.pc = Host.addrOf (c + b82Offset) := by
    change PcOk e _ _ _ at hpc''
    simpa only [PcOk, hS, ↓reduceIte, hp.label (j := b82Offset) label_78_at] using hpc''
  have hs36 : NativeRustcVm.BytesAt st''.data.dmem (off (fb m) 36) (List.replicate 4 0) := by
    have hw := Match.bytesAt_write hm'' (r := 0) (o := 36)
      (show e.regions[0]? = some (fb m, 352) from rfl) (by native_decide) h36
    rw [hM] at hw
    exact hw
  have hs40 : NativeRustcVm.WordAt st''.data.dmem (off (fb m) 40) (rowEnd r (k m)).toUInt64 := by
    have hw := wordAt_write hm'' (r := 0) (o := 40)
      (show e.regions[0]? = some (fb m, 352) from rfl) (by native_decide) h40
    rw [hEnd] at hw
    exact hw
  have hs48 : NativeRustcVm.WordAt st''.data.dmem (off (fb m) 48) (rowStart r (k m)).toUInt64 := by
    have hw := wordAt_write hm'' (r := 0) (o := 48)
      (show e.regions[0]? = some (fb m, 352) from rfl) (by native_decide) h48
    rw [hStart] at hw
    exact hw
  have hs := sameOutside_touch hf hm'' (r := 0)
    (show e.regions[0]? = some (fb m, 352) from rfl) (by native_decide) hmW
  have hL' : LanesAt st''.data.dmem m (fun _ ↦ 0) := by
    intro i hi
    refine NativeRustcVm.BytesAt.of_sameOutside (hL i hi) hs ?_
    intro t ht ht'
    rw [off_add, off_off] at ht'
    have hn : (fb m).toNat + 352 ≤ 2 ^ 64 := frame_nw h
    have ht8 : t < 8 := by simpa only [length_wordBytes] using ht
    have hnt : ¬ Touch (fb m) 352 (fun j ↦ 36 ≤ j ∧ j < 56) (off (fb m) (56 + (8 * i + t))) := by
      intro ⟨j, hj, hj', he⟩
      have h1 : (off (fb m) j).toNat = (fb m).toNat + j := toNat_off (by omega)
      have h2 : (off (fb m) (56 + (8 * i + t))).toNat =
        (fb m).toNat + (56 + (8 * i + t)) := toNat_off (by omega)
      have h3 := congrArg BitVec.toNat he
      change (off (fb m) (56 + (8 * i + t))).toNat = (off (fb m) j).toNat at h3
      rw [h1, h2] at h3
      omega
    exact ht'.elim hnt id
  exact cont st'' hPc82 hb'
    ⟨(congrArg UInt64.toBitVec (hr .X8 (by simp))).trans s.x8,
      (hr .X20 (by simp)).trans s.args.x20, (hr .X21 (by simp)).trans s.args.x21,
      (hr .X22 (by simp)).trans s.args.x22, (hm''.regs .X23 _ h23).trans hP,
      (congrArg UInt64.toBitVec (hr .X24 (by simp))).trans s.x24,
      (congrArg UInt64.toBitVec (hr .X25 (by simp))).trans s.x25,
      (hm''.regs .X26 _ h26).trans hSize,
      (congrArg UInt64.toBitVec (hr .X27 (by simp))).trans s.x27,
      (hm''.regs .X28 _ h28).trans hSkip, (hr .X29 (by simp)).trans s.args.x29,
      hs36, hs40, hs48⟩ hL'

/-- Read the dimensions and continue at the last block or at the first whole block. -/
theorem dimensions (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b1Offset))
    (hb : Body m st.data) (s : Args m st.data) (hL : LanesAt st.data.dmem m (fun _ ↦ 0))
    {R : MachineState → Prop}
    (small : ∀ st', st'.pc = Host.addrOf (c + b13Offset) → Body m st'.data → Last m r P st'.data →
      nBlocks r = 0 → LanesAt st'.data.dmem m (fun _ ↦ 0) → Eventually (step1 Host.exe) R st')
    (large : ∀ st', st'.pc = Host.addrOf (c + b82Offset) → Body m st'.data → Whole m r P st'.data →
      0 < nBlocks r → LanesAt st'.data.dmem m (fun _ ↦ 0) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let e := rowsEnv m st.data
  have hf : e.WF := g.envWF h.1 hb
  have hm : Match e rowsS st.data := Input.envMatch h.1 hb s.x23
  have hz : st.data.regs.X29.toBitVec = BitVec.ofNat 64 (8 * width r) := by
    rw [s.x29, bvNat, h.2.2.2.2.2.1]
  obtain ⟨_, hr⟩ := g.ra
  have hW : width r ≤ 64 := hr.width_le
  have hFirst : (firstIndex (.reg .X29)).eval e = BitVec.ofNat 64 (17 * nBlocks r) := by
    let calcQ (x : BitVec 64) := UnOp.apply (.ubfm 32 63) .W64 (BinOp.apply .mul .W64
      (UnOp.apply .trunc .W32 (BinOp.apply .and .W64 x 65535)) 31580642)
    change BinOp.apply .add .W64 (calcQ st.data.regs.X29.toBitVec)
      (UnOp.apply (.shift .LSL 4) .W64 (calcQ st.data.regs.X29.toBitVec)) = _
    rw [hz]
    exact firstIndex_eval (width r) (by omega)
  have hrow : (Sym.load 1 32 8).eval e = BitVec.ofNat 64 r.row :=
    load_ofMachine (o := 32) rfl (g.keepRowWord h.1 hb (by native_decide) hr.row)
  have hzeros : (Sym.load 1 40 8).eval e = BitVec.ofNat 64 r.zeros :=
    load_ofMachine (o := 40) rfl (g.keepRowWord h.1 hb (by native_decide) hr.zeros)
  have hlen : (Sym.load 1 8 8).eval e = BitVec.ofNat 64 r.bytes.length :=
    load_ofMachine (o := 8) rfl (g.keepRowWord h.1 hb (by native_decide) g.size)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hm0, h8, h24, h25, h27, h23, hk⟩ := ok_b1
  have hb' := hb.rowsStep h.1 hf hm' hok (fun w hw ↦ by rw [hm0] at hw; cases hw)
  have hR := keep hm hm' (by decide : Keep rowsS [.X20, .X21, .X22, .X29]) hk
  have hx23 : st'.data.regs.X23 = m.regs.X3 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm'.regs .X23 _ h23).trans ?_
    change rowsPtr m + 0#64 = rowsPtr m
    exact BitVec.add_zero _
  have s' : Shape m r st'.data :=
    ⟨⟨(hR .X20 (by simp)).trans s.x20, (hR .X21 (by simp)).trans s.x21,
      (hR .X22 (by simp)).trans s.x22, hx23, (hR .X29 (by simp)).trans s.x29⟩,
      (hm'.regs .X8 _ h8).trans hrow, (hm'.regs .X24 _ h24).trans hzeros,
      (hm'.regs .X25 _ h25).trans hFirst, (hm'.regs .X27 _ h27).trans hlen⟩
  have hL' : LanesAt st'.data.dmem m (fun _ ↦ 0) := by rw [hm'.dmem_eq hf hm0]; exact hL
  have hLong : longer.eval e = decide (0 < nBlocks r) := by
    have hlt : 8 * width r < 2 ^ 64 := by omega
    change (!CmpOp.apply .ult .W64 st.data.regs.X29.toBitVec 135#64 &&
      !CmpOp.apply .eq .W64 st.data.regs.X29.toBitVec 135#64) = _
    rw [hz]
    simp only [CmpOp.apply, low_W64]
    rw [NativeRustcVmArm.Sumcheck.RowsLeaf.ofNat_beq hlt (by decide : 135 < 2 ^ 64),
      ofNat_ult hlt (by decide : 135 < 2 ^ 64)]
    by_cases h : 0 < nBlocks r
    · have h' : ¬ 8 * width r < 135 := by change 0 < width r / 17 at h; omega
      have h'' : 8 * width r ≠ 135 := by omega
      simp only [h, h', h'', decide_false, Bool.not_false, Bool.and_self, decide_true]
    · have h' : 8 * width r < 135 := by change ¬ 0 < width r / 17 at h; omega
      simp only [h, h', decide_true, Bool.not_true, Bool.false_and, decide_false]
  change PcOk e _ _ _ at hpc'
  by_cases hn : 0 < nBlocks r
  · have hPc : st'.pc = Host.addrOf (c + b4Offset) := by
      simpa only [PcOk, hLong, hn, decide_true, ↓reduceIte, hp.label (j := b4Offset) label_2_at] using hpc'
    exact longPath hp h.1 g hPc hb' s' hL' fun st' hpc hb hg hl ↦ large st' hpc hb hg hn hl
  · have hPc : st'.pc = Host.addrOf (c + b2Offset) := by
      simpa only [PcOk, hLong, hn, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b1_next] using hpc'
    have hn' : nBlocks r = 0 := by omega
    exact shortPath hp h.1 g hPc hb' s' hL' fun st' hpc hb hg hl ↦ small st' hpc hb hg hn' hl

end
end NativeRustcVmArm.Sumcheck.Leaf
