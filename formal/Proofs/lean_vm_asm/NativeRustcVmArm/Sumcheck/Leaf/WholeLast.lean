module

public import NativeRustcVmArm.Sumcheck.Leaf.WholeLane

/-! Absorb lanes 15 and 16 of a whole block, then permute its state. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak

public section

variable [Host] {c n : Nat} {m : MachineData} {r : RowsW} {P : BitVec 64} {a : NativeRustcVm.Region}

omit [Host] in
private theorem indexInBlock (hn : n < nBlocks r) {i : Nat} (hi : i < 17) : 17 * n + i < width r := by
  change n < width r / 17 at hn
  omega

omit [Host] in
private theorem wordZero {i : Nat} (hi : i < width r) (hz : i < r.zeros) : word r (k m) i = 0 := by
  rw [word, ite_eq_left hi, NativeRustcVm.Transcript.RowsLeaf.leafWord_zero hz]

private theorem fullSkip16 {d : MachineData} (s : FullRegs m r P n d) (hW : width r ≤ 64)
    (hn : n < nBlocks r) :
    (skipWord (.reg .X20)).eval (frameEnv m d 352 []) = decide (17 * n + 16 < r.zeros) := by
  have hlt : 17 * n + 16 < width r := indexInBlock hn (by native_decide)
  have hz : r.zeros < 2 ^ 64 := by change r.zeros + r.row ≤ 64 at hW; omega
  have hIdx : (Sym.reg .X20).eval (frameEnv m d 352 []) = BitVec.ofNat 64 (17 * n + 16) :=
    s .X20 (by simp [fullKept])
  have hs := skipWord_eval (by omega : 17 * n + 16 < 2 ^ 64) hz (by omega : width r < 2 ^ 64) hIdx
    (s .X24 (by simp [fullKept])) (s .X21 (by simp [fullKept]))
  simpa only [show ¬ width r ≤ 17 * n + 16 by omega, or_false] using hs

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
  obtain ⟨hok, hr, hw, h0⟩ := ok_b84
  have vx : (Sym.reg .X8).eval (frameEnv m st.data 352 []) = (word r (k m) (17 * n + 16)).toBitVec := hv
  obtain ⟨hb', hL', hmW⟩ := laneStore h s.body hm' hok (by decide : 16 < 17) vx hw.1 hw.2 hL
  rw [prefixStep] at hL'
  have hR := regKeep hm hm' (by decide : Keep frameS fullKept) hr
  have s' := s.keep hb' hR hmW
  have h0' : st'.data.regs.X0.toBitVec = lb m := hm'.regs .X0 _ h0
  refine callKf h hc hkf hpc' hb' h0' hL' fun st'' hpc'' hb'' hL'' hsv hmem ↦ ?_
  have hcs : ∀ x ∈ fullKept, calleeSaved x = true := by native_decide
  have s'' := s'.keep hb'' (fun x hx ↦ hsv.1 x (hcs x hx)) (fun o ho ↦ hmem o (Or.inl ho) (by omega))
  have hpc85 : st''.pc = Host.addrOf (c + b85Offset) := by rw [hpc'', Nat.add_assoc, b84_next]
  rw [prefixRate] at hL''
  exact cont st'' hpc85 s'' hL''

private theorem select16 (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) (hn : n < nBlocks r) {st : MachineState} (s : FullCtx m r P n st.data)
    (hpc : st.pc = Host.addrOf (c + if 17 * n + 16 < r.zeros then b83Offset else b151Offset))
    (hL : LanesAt st.data.dmem m (fullPrefix m r n 16)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b84Offset) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n 16) →
      st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + 16)).toBitVec →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hi : 17 * n + 16 < width r := indexInBlock hn (by native_decide)
  by_cases hz : 17 * n + 16 < r.zeros
  · simp only [hz, ↓reduceIte] at hpc
    refine runFullQuiet h s (infix_of b83_in_code (by simp [b83]) hp) hpc exit_b83
      ok_b83.1.1 ok_b83.1.2.1 ok_b83.1.2.2 fun st' hp' s' hd hr ↦ ?_
    have hp84 : st'.pc = Host.addrOf (c + b84Offset) := by
      simpa only [PcOk, Nat.add_assoc, b83_next] using hp'
    refine cont st' hp84 s' (by rw [hd]; exact hL) ?_
    rw [wordZero hi hz]
    exact hr _ _ ok_b83.2
  · simp only [hz, ↓reduceIte] at hpc
    have hz' : r.zeros ≤ 17 * n + 16 := by omega
    obtain ⟨_, row⟩ := g.ra
    have hW : width r ≤ 64 := row.width_le
    have hRange := fullRange s.regs hW hn (by decide : 16 ≤ 16) hz'
    refine runFullQuiet h s (infix_of b151_in_code (by simp [b151]) hp) hpc exit_b151
      ok_b151.1 ok_b151.2.1 ok_b151.2.2 fun st' hp' s' hd _ ↦ ?_
    have hpRead : st'.pc = Host.addrOf (c + b152Offset) := by
      simpa only [PcOk, hRange, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b151_next] using hp'
    refine runFullRead h g hz' hi s' (infix_of b152_in_code (by simp [b152]) hp) hpRead exit_b152
      ok_b152.1 ok_b152.2.1 ok_b152.2.2.1 ok_b152.2.2.2 fun st'' hp'' s'' hd' hv ↦ ?_
    have hp84 : st''.pc = Host.addrOf (c + b84Offset) := by
      simpa only [PcOk, hp.label (j := b84Offset) label_80_at] using hp''
    exact cont st'' hp84 s'' (by rw [hd', hd]; exact hL) hv

private theorem afterLastGate (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) (hn : n < nBlocks r) {st : MachineState} (s : FullCtx m r P n st.data)
    (hL : LanesAt st.data.dmem m (fullPrefix m r n 15))
    {b : List Directive} {p : Nat} {T : SState} {z : Sym}
    (hplace : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b frameS = some (T, .cond (skipWord (.reg .X20)) label_79))
    (hok : MidOk slots T = true) (hkeep : Keep T fullKept) (hW : WritesLane T 15 z)
    (hz : z.eval (frameEnv m st.data 352 []) =
      (fullPrefix m r n 15 15 ^^^ word r (k m) (17 * n + 15)).toBitVec)
    {R : MachineState → Prop}
    (fall : ∀ st', st'.pc = Host.addrOf (p + b.length) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n 16) →
      (∀ st'', st''.pc = Host.addrOf (c + b151Offset) → FullCtx m r P n st''.data →
        LanesAt st''.data.dmem m (fullPrefix m r n 16) → Eventually (step1 Host.exe) R st'') →
      Eventually (step1 Host.exe) R st')
    (cont : ∀ st', st'.pc = Host.addrOf (c + b84Offset) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n 16) →
      st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + 16)).toBitVec →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨_, row⟩ := g.ra
  have hw : width r ≤ 64 := row.width_le
  have hSkip := fullSkip16 s.regs hw hn
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  refine exec_at hplace hrun hf hpc hm fun st' hm' hp' ↦ ?_
  obtain ⟨hb', hL', hmW⟩ := laneStoreAs h s.body hm' hok (by decide : 15 < 17) hW.1 hW.2 hz hL
  rw [prefixStep] at hL'
  have hR := regKeep hm hm' (by decide : Keep frameS fullKept) hkeep
  have s' := s.keep hb' hR hmW
  by_cases hz' : 17 * n + 16 < r.zeros
  · have hx : st'.pc = Host.addrOf (c + if 17 * n + 16 < r.zeros then b83Offset else b151Offset) := by
      simp only [hz', ↓reduceIte]
      simpa only [PcOk, hSkip, hz', decide_true, ↓reduceIte, hp.label (j := b83Offset) label_79_at] using hp'
    exact select16 hp h g hn s' hx hL' cont
  · have hx : st'.pc = Host.addrOf (p + b.length) := by
      simpa only [PcOk, hSkip, hz', decide_false, Bool.false_eq_true, ↓reduceIte] using hp'
    refine fall st' hx s' hL' fun st'' hpc'' s'' hL'' ↦ ?_
    exact select16 hp h g hn s'' (by simpa only [hz', ↓reduceIte] using hpc'') hL'' cont

private theorem lastFullLanes (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) (hn : n < nBlocks r) {st : MachineState} (s : FullCtx m r P n st.data)
    (hpc : st.pc = Host.addrOf (c + b146Offset)) (hL : LanesAt st.data.dmem m (fullPrefix m r n 14))
    (hv : st.data.regs.X8.toBitVec = (word r (k m) (17 * n + 14)).toBitVec) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b84Offset) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n 16) →
      st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + 16)).toBitVec →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨_, row⟩ := g.ra
  have hW : width r ≤ 64 := row.width_le
  have hSkip := fullSkip s.regs hW hn (by decide : 15 ≤ 16)
  have hlt : 17 * n + 15 < width r := indexInBlock hn (by native_decide)
  refine runFullGate h (by decide : 15 ≤ 16) s hL (infix_of b146_in_code (by simp [b146]) hp)
    hpc exit_b146 ok_b146.1 ok_b146.2.1 (fun hf ↦ by omega)
    (fun _ ↦ ok_b146.2.2.1) (fun _ ↦ ok_b146.2.2.2) (fun _ ↦ hv) fun st' hp' s' hL' ↦ ?_
  by_cases hz : 17 * n + 15 < r.zeros
  · have hp150 : st'.pc = Host.addrOf (c + b150Offset) := by
      simpa only [PcOk, hSkip, hz, decide_true, ↓reduceIte, hp.label (j := b150Offset) label_144_at] using hp'
    have hv0 : (Sym.load 0 176 8).eval (frameEnv m st'.data 352 []) =
        (fullPrefix m r n 15 15 ^^^ word r (k m) (17 * n + 15)).toBitVec := by
      rw [wordZero hlt hz, UInt64.xor_zero]
      exact laneLoad (j := 15) (by native_decide) hL'
    refine afterLastGate hp h g hn s' hL' (infix_of b150_in_code (by simp [b150]) hp) hp150 exit_b150
      ok_b150.1 ok_b150.2.1 ok_b150.2.2 hv0 ?_ cont
    intro st'' hp'' s'' hL'' k'
    exact k' st'' (by rw [hp'', Nat.add_assoc, b150_next]) s'' hL''
  · have hp147 : st'.pc = Host.addrOf (c + b147Offset) := by
      simpa only [PcOk, hSkip, hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b146_next] using hp'
    have hz' : r.zeros ≤ 17 * n + 15 := by omega
    have hRange := fullRange s'.regs hW hn (by decide : 15 ≤ 16) hz'
    refine runFullQuiet h s' (infix_of b147_in_code (by simp [b147]) hp) hp147 exit_b147
      ok_b147.1 ok_b147.2.1 ok_b147.2.2 fun st'' hp'' s'' hd _ ↦ ?_
    have hp148 : st''.pc = Host.addrOf (c + b148Offset) := by
      simpa only [PcOk, hRange, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b147_next] using hp''
    have hi := infix_of b148_in_code (by simp [b148]) hp
    rw [read15_split] at hi
    obtain ⟨hiR, hiT⟩ := List.IsInfixAt.append hi
    refine runFullRead h g hz' hlt s'' hiR hp148 exit_read15
      ok_read15.1 ok_read15.2.1 ok_read15.2.2.1 ok_read15.2.2.2 fun st3 hp3 s3 hd' val ↦ ?_
    have hL3 : LanesAt st3.data.dmem m (fullPrefix m r n 15) := by rw [hd', hd]; exact hL'
    have hx : (Sym.reg .X8).eval (frameEnv m st3.data 352 []) = (word r (k m) (17 * n + 15)).toBitVec := val
    refine afterLastGate hp h g hn s3 hL3 hiT hp3 exit_test16 ok_test16.1 ok_test16.2.1 ok_test16.2.2
      (laneValue_eval (by decide : 15 < 25) hx hL3) ?_ cont
    intro st4 hp4 s4 hL4 k'
    have hnext : b148Offset + read15.length + test16.length = b149Offset := by native_decide
    have hp149 : st4.pc = Host.addrOf (c + b149Offset) := by
      rw [hp4, Nat.add_assoc c b148Offset, Nat.add_assoc c, hnext]
    refine runFullQuiet h s4 (infix_of b149_in_code (by simp [b149]) hp) hp149 exit_b149
      ok_b149.1 ok_b149.2.1 ok_b149.2.2 fun st5 hp5 s5 hd5 _ ↦ ?_
    have hp151 : st5.pc = Host.addrOf (c + b151Offset) := by
      simpa only [PcOk, hp.label (j := b151Offset) label_145_at] using hp5
    exact k' st5 hp151 s5 (by rw [hd5]; exact hL4)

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
  refine fullLanes hp h.1 g hn ⟨0, by decide⟩ s hpc hL0 (fun hf ↦ (hf rfl).elim)
    fun st' hp' s' hL' hv ↦ ?_
  refine lastFullLanes hp h.1 g hn s' hp' hL' hv fun st'' hp'' s'' hL'' hv' ↦ ?_
  exact permuteFull hp h.1 h.2.1 hkf hp'' s'' hL'' hv' cont

end
end NativeRustcVmArm.Sumcheck.Leaf
