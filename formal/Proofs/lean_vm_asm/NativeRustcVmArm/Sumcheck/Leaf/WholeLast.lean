module

public import NativeRustcVmArm.Sumcheck.Leaf.WholeLane

/-! Absorb lanes 15 and 16 of a whole block, then permute its state. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak
open NativeRustcVmArm.Sumcheck.RowsLeaf (sub64 ofNat_sub ofNat_ult)

public section

variable [Host] {c n : Nat} {m : MachineData} {r : RowsW} {P : BitVec 64} {a : NativeRustcVm.Region}

private theorem permuteFull (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (hc : RcAt m keccak256WordsLeafStack)
    (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + b84Offset)) (s : FullCtx m r P n st.data)
    (hL : LanesAt st.data.dmem m (fullPrefix m r n 16))
    (hv : st.data.regs.X8.toBitVec = (word r (k m) (17 * n + 16)).toBitVec) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b85Offset) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (Keccak.lane (wordBlocks (word r (k m)) (n + 1))) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  refine exec_at (infix_of b84_in_code (by simp [b84]) hp) exit_b84 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hr, hW, hw, h0⟩ := ok_b84
  have vx : (Sym.reg .X8).eval (frameEnv m st.data 336 []) = (word r (k m) (17 * n + 16)).toBitVec := hv
  obtain ⟨hb', hL', hmW⟩ := laneStore h s.body hf hm' hok (by decide : 16 < 17) vx hW hw hL
  rw [prefixStep] at hL'
  have hR := regKeep hm hm' (by decide : Keep frameS fullKept) hr
  have s' := s.keep hb' hR hmW
  have h0' : st'.data.regs.X0.toBitVec = lb m := hm'.regs .X0 _ h0
  refine callKf h hc hkf hpc' hb' h0' hL' fun st'' hpc'' hb'' hL'' hsv hmem ↦ ?_
  have hcs : ∀ x ∈ fullKept, calleeSaved x = true := by decide
  have s'' := s'.keep hb'' (fun x hx ↦ hsv.1 x (hcs x hx)) (fun o ho ↦ hmem o (Or.inl ho) (by omega))
  have hpc85 : st''.pc = Host.addrOf (c + b85Offset) := by rw [hpc'', Nat.add_assoc, b84_next]
  rw [prefixRate] at hL''
  exact cont st'' hpc85 s'' hL''

private theorem lastFullLane (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) (hn : n < nBlocks r) {st : MachineState} (s : FullCtx m r P n st.data)
    (hpc : st.pc = Host.addrOf (c + (fullCheck 16).pos)) (hL : LanesAt st.data.dmem m (fullPrefix m r n 16))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b84Offset) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n 16) →
      st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + 16)).toBitVec →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hW : width r ≤ 64 := g.width
  have hlt : 17 * n + 16 < width r := indexInBlock hn (by decide)
  have hRange := fullRange s.regs hW hn (by decide : 16 < 17)
  obtain ⟨hok, hm0, hk⟩ := ok_b151
  refine runFullQuiet h s (infix_of b151_in_code (by simp [b151]) hp) hpc exit_b151 hok hk hm0
    fun st1 hp1 s1 hd1 ↦ ?_
  have hpR : st1.pc = Host.addrOf (c + b152Offset) := by
    simpa only [PcOk, hRange, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
      show (fullCheck 16).pos = b151Offset from rfl, b151_next] using hp1
  obtain ⟨hmem, hkeep, hx8, hk'⟩ := ok_b152
  refine readLane h g s1.body hlt (infix_of b152_in_code (by simp [b152]) hp) hpR exit_b152 hmem hkeep hx8
    (fullAddress s1.regs _ 16) fun st2 hp2 hb2 hd2 hv keep ↦ ?_
  have s2 := s1.keep hb2 (fun x hx ↦ keep x (hk' x hx)) (fun o _ ↦ by rw [hd2])
  have hp84 : st2.pc = Host.addrOf (c + b84Offset) := by
    simpa only [PcOk, hp.label (j := b84Offset) label_64_at] using hp2
  exact cont st2 hp84 s2 (by rw [hd2, hd1]; exact hL) hv

/-- One complete 17-word absorption, ending before the loop increments its counters. -/
theorem absorbWholeBlock (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P) (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    (hn : n < nBlocks r) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b86Offset))
    (s : FullCtx m r P n st.data) (hL : LanesAt st.data.dmem m (Keccak.lane (wordBlocks (word r (k m)) n)))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b85Offset) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (Keccak.lane (wordBlocks (word r (k m)) (n + 1))) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hL0 : LanesAt st.data.dmem m (fullPrefix m r n 0) := by
    intro i hi
    simpa only [lanePrefix, Nat.not_lt_zero, ↓reduceIte] using hL i hi
  have hW : width r ≤ 64 := g.width
  have hlt : 17 * n + 0 < width r := indexInBlock hn (by decide)
  have h29 : st.data.regs.X29.toBitVec = BitVec.ofNat 64 (17 * n + 16) := s.regs .X29 (by simp [fullKept])
  have h21 : st.data.regs.X21.toBitVec = BitVec.ofNat 64 (width r) := s.regs .X21 (by simp [fullKept])
  have hgate : (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .X29) (.lit 16)) (.reg .X21)).not.eval
      (frameEnv m st.data 336 []) = false := by
    change (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 st.data.regs.X29.toBitVec (BitVec.ofNat 64 16))
      st.data.regs.X21.toBitVec) = false
    rw [h29, h21, sub64, ofNat_sub (by omega) (by omega)]
    simp only [CmpOp.apply, low_W64]
    rw [ofNat_ult (by omega) (by omega), decide_eq_true (by omega)]
    rfl
  obtain ⟨hok, hm0, hk⟩ := ok_b86
  refine runFullQuiet h.1 s (infix_of b86_in_code (by simp [b86]) hp) hpc exit_b86 hok hk hm0
    fun st1 hp1 s1 hd1 ↦ ?_
  have hp87 : st1.pc = Host.addrOf (c + (fullCheck 0).pos) := by
    simpa only [PcOk, hgate, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b86_next,
      show (fullCheck 0).pos = b87Offset from rfl] using hp1
  refine fullLanes hp h.1 g hn 0 s1 hp87 (by rw [hd1]; exact hL0) fun st2 hp2 s2 hL2 ↦ ?_
  refine lastFullLane hp h.1 g hn s2 hp2 hL2 fun st3 hp3 s3 hL3 hv ↦ ?_
  exact permuteFull hp h.1 h.2.1 hkf hp3 s3 hL3 hv cont

end
end NativeRustcVmArm.Sumcheck.Leaf
