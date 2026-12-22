module

public import NativeRustcVmArm.Sumcheck.Leaf.WholeBase
public meta import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings
public meta import NativeRustcVmArm.Sumcheck.Leaf.Exec

/-! Initialize and advance the whole-rate loop, and restore the tail's arguments. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model
open NativeRustcVmArm.Sumcheck.RowsLeaf (lsl3 ofNat_sub ofNat_beq ofNat_ult toNat_ofNat_lt)

private def fullBaseSym : Sym :=
  .bin .add .W64 (.bin .add .W64
    (.bin .sub .W64 (.bin .add .W64 (.reg .X27)
      (.un (.shift .LSL 3) .W64 (.bin .mul .W64 (.bin .orn .W64 (.lit 0) (.reg .X22)) (.reg .X8))))
      (.un (.ubfm 61 60) .W64 (.reg .X24))) (.reg .X23)) (.lit 64)

private def incBytes : Sym := .bin .add .W64 (.reg .X23) (.lit 136)
private def incWords : Sym := .bin .add .W64 (.reg .X20) (.lit 17)
private def fullDone : SBool := .cmp .eq .W64 (.reg .X22) incBytes
private def restoreTest : SBool :=
  (SBool.bit .W32 (.ite (SBool.cmp .ult .W64 (.reg .X27) (.reg .X28)).not (.load 0 36 4) (.lit 1)) 0).not
private abbrev setupKept : List XReg := [.X21, .X24, .X25, .X26, .X27, .X28]
private abbrev advanceKept : List XReg := [.X19, .X21, .X22, .X24, .X25, .X26, .X27, .X28, .X29]
private abbrev restoreKept : List XReg := [.X21, .X24, .X25, .X26]

set_option Elab.async false

sym_block runSetup := exec b82 frameS
sym_block runAdvance := exec b85 frameS
sym_block runRestore := exec b153 frameS

private theorem exitSetup : exec b82 frameS = some (after b82 frameS, .jump label_81) :=
  runSetup.trans (by rw [after_eq runSetup])

private theorem okSetup : MidOk slots (after b82 frameS) = true ∧
    (∀ w ∈ (after b82 frameS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 32) ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b82 frameS).mem = some (.reg .X23, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) (after b82 frameS).mem = some (.reg .X29, j)) ∧
    (∀ j < 8, findWrite 0 (24 + j) (after b82 frameS).mem = some (.reg .X20, j)) ∧
    (after b82 frameS).reg .X19 = some fullBaseSym ∧
    (after b82 frameS).reg .X20 = some (.lit 16) ∧
    (after b82 frameS).reg .X22 = some (.un (.ubfm 61 60) .W64 (.reg .X25)) ∧
    (after b82 frameS).reg .X23 = some (.lit 0) ∧
    (after b82 frameS).reg .X29 = some (.bin .sub .W64 (.lit 0) (.un (.ubfm 61 60) .W64 (.reg .X24))) ∧
    Keep (after b82 frameS) setupKept := by native_decide

private theorem exitAdvance : exec b85 frameS = some (after b85 frameS, .cond fullDone label_147) :=
  runAdvance.trans (by rw [after_eq runAdvance, fullDone, incBytes])

private theorem okAdvance : MidOk slots (after b85 frameS) = true ∧ (after b85 frameS).mem = [] ∧
    (after b85 frameS).reg .X20 = some incWords ∧ (after b85 frameS).reg .X23 = some incBytes ∧
    Keep (after b85 frameS) advanceKept := by native_decide

private theorem exitRestore : exec b153 frameS = some (after b153 frameS, .cond restoreTest label_8) :=
  runRestore.trans (by rw [after_eq runRestore, restoreTest])

private theorem okRestore : MidOk slots (after b153 frameS) = true ∧ (after b153 frameS).mem = [] ∧
    (after b153 frameS).reg .X9 = some (.load 0 48 8) ∧ (after b153 frameS).reg .X10 = some (.load 0 40 8) ∧
    (after b153 frameS).reg .X20 = some (.load 0 24 8) ∧ (after b153 frameS).reg .X23 = some (.load 0 8 8) ∧
    (after b153 frameS).reg .X29 = some (.load 0 16 8) ∧ Keep (after b153 frameS) restoreKept := by native_decide

private theorem bvNat (x : UInt64) : x.toBitVec = BitVec.ofNat 64 x.toNat := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]
  rfl

private theorem shift3 (x : BitVec 64) : x <<< 3 = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul]
  rfl

private theorem setupAddr [Labels] {m d : MachineData} {r : RowsW} {P : BitVec 64}
    {a : NativeRustcVm.Region} (g : Input m a r P) (s : Whole m r P d) :
    fullBaseSym.eval (frameEnv m d 352 []) = fullReg m r P 0 .X19 := by
  have hw : width r ≤ 64 := by obtain ⟨_, hr⟩ := g.ra; exact hr.width_le
  have hl := g.len
  have he := g.ends
  have hz : r.zeros < 2 ^ 64 := by unfold width at hw; omega
  have hx22 : d.regs.X22.toBitVec = BitVec.ofNat 64 (k m) := (congrArg UInt64.toBitVec s.x22).trans (bvNat _)
  have hnot : ~~~(BitVec.ofNat 64 (k m)) = -(BitVec.ofNat 64 (k m + 1)) := by
    rw [BitVec.not_eq_neg_add, BitVec.ofNat_add, BitVec.neg_add]
  have hprod : (~~~(BitVec.ofNat 64 (k m)) * BitVec.ofNat 64 r.row) <<< 3 =
      -(BitVec.ofNat 64 ((k m + 1) * (8 * r.row))) := by
    rw [shift3, hnot, BitVec.neg_mul, BitVec.neg_mul, BitVec.mul_assoc,
      BitVec.mul_comm (BitVec.ofNat 64 r.row), ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
  have hStart : BitVec.ofNat 64 r.bytes.length + -(BitVec.ofNat 64 ((k m + 1) * (8 * r.row))) =
      BitVec.ofNat 64 (rowStart r (k m)) := by
    rw [← BitVec.sub_eq_add_neg, ofNat_sub (by simpa only [Nat.add_mul, Nat.one_mul] using he) (by omega)]
  have hU : evalUBFM d.regs.X24.toBitVec 61 60 = BitVec.ofNat 64 (8 * d.regs.X24.toBitVec.toNat) := by
    simpa only [UnOp.apply, ext_W64, low_W64] using lsl3 d.regs.X24.toBitVec
  simp only [fullBaseSym, Sym.eval, Env.ofMachine_regs, fullReg, BinOp.apply, low_W64, ext_W64,
    UnOp.apply, shiftW, BitVec.zero_or]
  show d.regs.X27.toBitVec +
      ((~~~(d.regs.X22.toBitVec) * d.regs.X8.toBitVec) <<< 3) -
        evalUBFM d.regs.X24.toBitVec 61 60 + d.regs.X23.toBitVec + 64#64 = _
  rw [hU, s.x27, hx22, s.x8, s.x24, s.x23, hprod, hStart, toNat_ofNat_lt hz, BitVec.sub_add_comm,
    BitVec.add_comm (BitVec.ofNat 64 (rowStart r (k m))) P]

public section

variable [Host] {c : Nat} {m : MachineData} {r : RowsW} {P : BitVec 64} {a : NativeRustcVm.Region}

/-- Spill the tail's arguments and start the first whole-rate block. -/
theorem setupWhole (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b82Offset))
    (hb : Body m st.data) (s : Whole m r P st.data) {f : Nat → UInt64}
    (hL : LanesAt st.data.dmem m f) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b86Offset) → FullCtx m r P 0 st'.data →
      LanesAt st'.data.dmem m f → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := frameWF h.1 hb
  have hm := frameMatch h.1 hb
  refine exec_at (infix_of b82_in_code (by simp [b82]) hp) exitSetup hf hpc hm fun st' hm' hc ↦ ?_
  obtain ⟨hok, hW, h8, h16, h24, x19, x20, x22, x23, x29, hk⟩ := okSetup
  have hb' := hb.frameStep h.1 hf hm' hok (fun w hw ↦ ⟨(hW w hw).1, by have := (hW w hw).2.2; omega⟩)
  have hStay : ∀ j < 352, 32 ≤ j →
      st'.data.dmem.get? (off (fb m) j) = st.data.dmem.get? (off (fb m) j) := by
    have hs := sameOutside_touch hf hm' (r := 0)
      (show (frameEnv m st.data 352 []).regions[0]? = some (fb m, 352) from rfl) (by native_decide) hW
    intro j hj hj' 
    refine hs _ ?_
    rintro (⟨j', hj', hwin, he⟩ | he)
    · have hEq := off_inj (frame_nw h.1) hj' hj he
      omega
    · exact he
  have keepBytes {j : Nat} {bs : List UInt8} (hlo : 32 ≤ j) (hhi : j + bs.length ≤ 352)
      (hw : NativeRustcVm.BytesAt st.data.dmem (off (fb m) j) bs) :
      NativeRustcVm.BytesAt st'.data.dmem (off (fb m) j) bs := by
    intro i hi
    rw [off_add, hStay _ (by omega) (by omega), ← off_add]
    exact hw i hi
  have hr := regKeep hm hm' (by decide : Keep frameS setupKept) hk
  have hW21 : st.data.regs.X21.toBitVec = BitVec.ofNat 64 (width r) := by
    rw [s.x21, bvNat]
    exact congrArg (BitVec.ofNat 64) h.2.2.2.2.1
  obtain ⟨_, hR⟩ := g.ra
  have hwidth : width r ≤ 64 := hR.width_le
  have hZeros : r.zeros < 2 ^ 64 := by unfold width at hwidth; omega
  have hBlocks : 17 * nBlocks r < 2 ^ 64 := by
    have hDiv : nBlocks r ≤ 64 := le_trans (Nat.div_le_self _ _) hwidth
    omega
  have hx22 : st'.data.regs.X22.toBitVec = BitVec.ofNat 64 (136 * nBlocks r) := by
    refine (hm'.regs _ _ x22).trans ?_
    change UnOp.apply (.ubfm 61 60) .W64 st.data.regs.X25.toBitVec = _
    rw [s.x25, lsl3, toNat_ofNat_lt hBlocks]
    congr 1
    omega
  have hx29 : st'.data.regs.X29.toBitVec = 0#64 - BitVec.ofNat 64 (8 * r.zeros) := by
    refine (hm'.regs _ _ x29).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    show 0#64 - UnOp.apply (.ubfm 61 60) .W64 st.data.regs.X24.toBitVec = _
    rw [s.x24, lsl3, toNat_ofNat_lt hZeros]
  have hr' : FullRegs m r P 0 st'.data := by
    intro x hx
    simp only [fullKept, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm'.regs _ _ x19).trans (setupAddr g s)
    · exact hm'.regs _ _ x20
    · exact (congrArg UInt64.toBitVec (hr .X21 (by simp))).trans hW21
    · exact hx22
    · exact hm'.regs _ _ x23
    · exact (congrArg UInt64.toBitVec (hr .X24 (by simp))).trans s.x24
    · exact (congrArg UInt64.toBitVec (hr .X25 (by simp))).trans s.x25
    · exact (congrArg UInt64.toBitVec (hr .X26 (by simp))).trans s.x26
    · exact (congrArg UInt64.toBitVec (hr .X27 (by simp))).trans s.x27
    · exact (congrArg UInt64.toBitVec (hr .X28 (by simp))).trans s.x28
    · exact hx29
  have hs8 := wordAt_write hm' (r := 0) (o := 8) (b := fb m) (sz := 352) rfl (by native_decide) h8
  have hs16 := wordAt_write hm' (r := 0) (o := 16) (b := fb m) (sz := 352) rfl (by native_decide) h16
  have hs24 := wordAt_write hm' (r := 0) (o := 24) (b := fb m) (sz := 352) rfl (by native_decide) h24
  have hs' : FullScratch m r P st'.data := by
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec st.data.regs.X23.toBitVec) at hs8
    change NativeRustcVm.WordAt _ _ st.data.regs.X29 at hs16
    change NativeRustcVm.WordAt _ _ st.data.regs.X20 at hs24
    rw [s.x23] at hs8
    rw [s.x29] at hs16
    rw [s.x20] at hs24
    exact ⟨hs8, hs16, hs24, keepBytes (by native_decide) (by native_decide) s.s36,
      keepBytes (by native_decide) (by rw [length_wordBytes]; native_decide) s.s40,
      keepBytes (by native_decide) (by rw [length_wordBytes]; native_decide) s.s48⟩
  have hn : st'.pc = Host.addrOf (c + b86Offset) := by
    simpa only [PcOk, hp.label (j := b86Offset) label_81_at] using hc
  refine cont st' hn ⟨hb', hr', hs'⟩ fun i hi ↦ ?_
  have hw := hL i hi
  rw [off_off] at hw ⊢
  exact keepBytes (by omega) (by rw [length_wordBytes]; omega) hw

/-- Advance both counters, and leave the loop precisely when every full block was absorbed. -/
theorem advanceWhole (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b85Offset))
    {n : Nat} (s : FullCtx m r P n st.data) (hn : n < nBlocks r) {f : Nat → UInt64}
    (hL : LanesAt st.data.dmem m f) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = (if n + 1 = nBlocks r then Host.addrOf (c + b153Offset)
        else Host.addrOf (c + b86Offset)) → FullCtx m r P (n + 1) st'.data →
      LanesAt st'.data.dmem m f → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  refine exec_at (infix_of b85_in_code (by simp [b85]) hp) exitAdvance hf hpc hm fun st' hm' hc ↦ ?_
  obtain ⟨hok, hmem, x20, x23, hk⟩ := okAdvance
  have hb := s.body.frameStep h hf hm' hok (fun w hw ↦ by rw [hmem] at hw; cases hw)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hf hmem
  have hr := regKeep hm hm' (by decide : Keep frameS advanceKept) hk
  have h20 : incWords.eval (frameEnv m st.data 352 []) = BitVec.ofNat 64 (17 * (n + 1) + 16) := by
    simp only [incWords, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
    rw [s.regs .X20 (by simp), fullReg, ← BitVec.ofNat_add]
    congr 1
  have h23 : incBytes.eval (frameEnv m st.data 352 []) = BitVec.ofNat 64 (136 * (n + 1)) := by
    simp only [incBytes, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
    rw [s.regs .X23 (by simp), fullReg, ← BitVec.ofNat_add]
    congr 1
  have ht : fullDone.eval (frameEnv m st.data 352 []) = decide (n + 1 = nBlocks r) := by
    simp only [fullDone, SBool.eval, CmpOp.apply, low_W64]
    show ((st.data.regs.getXReg .X22).toBitVec == incBytes.eval (frameEnv m st.data 352 [])) = _
    obtain ⟨_, hrows⟩ := g.ra
    have hw : width r ≤ 64 := hrows.width_le
    have hDiv : nBlocks r ≤ 64 := le_trans (Nat.div_le_self _ _) hw
    rw [s.regs .X22 (by simp), fullReg, h23, Sym.ofNat_beq (by omega) (by omega)]
    have hEq : 136 * nBlocks r = 136 * (n + 1) ↔ n + 1 = nBlocks r := by omega
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_iff] using hEq)
  have hnext : st'.pc = if n + 1 = nBlocks r then Host.addrOf (c + b153Offset) else Host.addrOf (c + b86Offset) := by
    by_cases hn' : n + 1 = nBlocks r
    · simpa only [PcOk, ht, hn', decide_true, ↓reduceIte, hp.label (j := b153Offset) label_147_at] using hc
    · simpa only [PcOk, ht, hn', decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b85_next] using hc
  refine cont st' hnext ⟨hb, ?_, s.scratch.keep (by intro j hj; rw [hd])⟩ (by rw [hd]; exact hL)
  intro x hx
  simp only [fullKept, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (congrArg UInt64.toBitVec (hr .X19 (by simp))).trans (s.regs .X19 (by simp))
  · exact (hm'.regs _ _ x20).trans h20
  · exact (congrArg UInt64.toBitVec (hr .X21 (by simp))).trans (s.regs .X21 (by simp))
  · exact (congrArg UInt64.toBitVec (hr .X22 (by simp))).trans (s.regs .X22 (by simp))
  · exact (hm'.regs _ _ x23).trans h23
  · exact (congrArg UInt64.toBitVec (hr .X24 (by simp))).trans (s.regs .X24 (by simp))
  · exact (congrArg UInt64.toBitVec (hr .X25 (by simp))).trans (s.regs .X25 (by simp))
  · exact (congrArg UInt64.toBitVec (hr .X26 (by simp))).trans (s.regs .X26 (by simp))
  · exact (congrArg UInt64.toBitVec (hr .X27 (by simp))).trans (s.regs .X27 (by simp))
  · exact (congrArg UInt64.toBitVec (hr .X28 (by simp))).trans (s.regs .X28 (by simp))
  · exact (congrArg UInt64.toBitVec (hr .X29 (by simp))).trans (s.regs .X29 (by simp))

/-- Restore the spilled pointer, bounds and output after the full blocks. -/
theorem restoreWhole (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b153Offset))
    (s : FullCtx m r P (nBlocks r) st.data) {f : Nat → UInt64}
    (hL : LanesAt st.data.dmem m f) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b13Offset) → Body m st'.data → Last m r P st'.data →
      LanesAt st'.data.dmem m f → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let e := frameEnv m st.data 352 []
  have hf := frameWF h.1 s.body
  have hm := frameMatch h.1 s.body
  refine exec_at (infix_of b153_in_code (by simp [b153]) hp) exitRestore hf hpc hm fun st' hm' hc ↦ ?_
  obtain ⟨hok, hmem, x9, x10, x20, x23, x29, hk⟩ := okRestore
  have hb := s.body.frameStep h.1 hf hm' hok (fun w hw ↦ by rw [hmem] at hw; cases hw)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hf hmem
  have hr := regKeep hm hm' (by decide : Keep frameS restoreKept) hk
  have hL36 : e.load 0 36 4 = 0#64 := by
    have hw := s.scratch.s36
    change NativeRustcVm.BytesAt e.mem0 (e.base 0 + BitVec.ofNat 64 36) (List.replicate 4 0) at hw
    rw [Env.load_of_bytesAt (n := 4) rfl hw]
    rfl
  have hEnds := g.ends
  have hLen := g.len
  have hlt : CmpOp.apply .ult .W64 (e.regs .X27) (e.regs .X28) = false := by
    change CmpOp.apply .ult .W64 (st.data.regs.getXReg .X27).toBitVec (st.data.regs.getXReg .X28).toBitVec = _
    rw [s.regs .X27 (by simp), s.regs .X28 (by simp), fullReg, fullReg]
    simp only [CmpOp.apply, low_W64]
    change (BitVec.ofNat 64 r.bytes.length).ult (BitVec.ofNat 64 (m.regs.X4.toNat * (8 * r.row))) = false
    rw [ofNat_ult (by omega) (by omega), decide_eq_false (by omega)]
  have ht : restoreTest.eval e = true := by
    simp only [restoreTest, SBool.eval, hlt, Bool.not_false, Sym.eval, ↓reduceIte, hL36]
    rfl
  have h12 : st'.pc = Host.addrOf (c + b12Offset) := by
    change PcOk e (.cond restoreTest label_8) _ st' at hc
    simpa only [PcOk, ht, ↓reduceIte, hp.label (j := b12Offset) label_8_at] using hc
  have hs : Last m r P st'.data := by
    refine ⟨(hm'.regs _ _ x9).trans (load_ofMachine (o := 48) rfl s.scratch.s48),
      (hm'.regs _ _ x10).trans (load_ofMachine (o := 40) rfl s.scratch.s40), ?_, ?_,
      (hm'.regs _ _ x23).trans (load_ofMachine (o := 8) rfl s.scratch.s8), ?_, ?_, ?_, ?_⟩
    · exact UInt64.toBitVec_inj.mp ((hm'.regs _ _ x20).trans (load_ofMachine (o := 24) rfl s.scratch.s24))
    · exact (hr .X21 (by simp)).trans (by
        apply UInt64.toBitVec_inj.mp
        refine (s.regs .X21 (by simp)).trans ?_
        rw [bvNat m.regs.X1, h.2.2.2.2.1]
        rfl)
    · exact (congrArg UInt64.toBitVec (hr .X24 (by simp))).trans (s.regs .X24 (by simp))
    · exact (congrArg UInt64.toBitVec (hr .X25 (by simp))).trans (s.regs .X25 (by simp))
    · exact (congrArg UInt64.toBitVec (hr .X26 (by simp))).trans (s.regs .X26 (by simp))
    · exact UInt64.toBitVec_inj.mp ((hm'.regs _ _ x29).trans (load_ofMachine (o := 16) rfl s.scratch.s16))
  exact startLast hp h.1 g h12 hb hs (by rw [hd]; exact hL) cont

end
end NativeRustcVmArm.Sumcheck.Leaf
