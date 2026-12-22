module

public import NativeRustcVmArm.Sumcheck.Leaf.LastExec

/-! Absorb the final rate block, one lane at a time, then pad and return. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak Native.Keccak.Proof
open NativeRustcVmArm.Sumcheck.RowsLeaf (add64 sub64 lsl3 ofNat_add ofNat_sub toNat_ofNat_lt)

@[expose] public section

abbrev rb (m : MachineData) (r : RowsW) (P : BitVec 64) := off P (rowStart r (k m))

def lastReg (m : MachineData) (r : RowsW) : XReg → BitVec 64
  | .X20 => out m
  | .X21 => BitVec.ofNat 64 (width r)
  | .X24 => BitVec.ofNat 64 r.zeros
  | .X25 => BitVec.ofNat 64 (17 * nBlocks r)
  | .X26 => BitVec.ofNat 64 (8 * r.row)
  | .X29 => BitVec.ofNat 64 (8 * width r)
  | _ => 0

/-- The registers kept through the unrolled absorption. -/
def LastRegs (m : MachineData) (r : RowsW) (d : MachineData) : Prop :=
  ∀ x ∈ lastKept, (d.regs.getXReg x).toBitVec = lastReg m r x

/-- At lane `i`'s gate the preceding lane, if any, is about to be written. -/
structure AtLast (m : MachineData) (r : RowsW) (P : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  body : Body m d
  regs : LastRegs m r d
  addr0 : i = 0 → d.regs.X23.toBitVec = P ∧ d.regs.X9.toBitVec = BitVec.ofNat 64 (rowStart r (k m))
  addr : i ≠ 0 → d.regs.X8.toBitVec = rb m r P
  prev : i ≠ 0 → d.regs.X9.toBitVec = (word r (k m) (17 * nBlocks r + (i - 1))).toBitVec
  lanes : LanesAt d.dmem m (lanePrefix (wordBlocks (word r (k m)) (nBlocks r))
    (word r (k m)) (17 * nBlocks r) (i - 1))

end

public section

variable [Host] {c : Nat} {m : MachineData} {r : RowsW} {a : NativeRustcVm.Region} {P : BitVec 64}

private theorem indexEval {e : Env} (r : RowsW) (i : Nat)
    (h25 : e.regs .X25 = BitVec.ofNat 64 (17 * nBlocks r)) :
    (lastIndex i).eval e = BitVec.ofNat 64 (17 * nBlocks r + i) := by
  by_cases hz : i = 0
  · subst i; exact h25
  · simp only [lastIndex, hz, ↓reduceIte]
    change BinOp.apply .add .W64 (e.regs .X25) (BitVec.ofNat 64 i) = _
    rw [h25, add64, ofNat_add]

private theorem stepLast (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) (i : Fin 17) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + (lastCode i).test.pos)) (s : AtLast m r P i.val st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + (lastCode i).join.pos) → Body m st'.data → LastRegs m r st'.data →
      (i.val < 16 → st'.data.regs.X8.toBitVec = rb m r P) →
      (st'.data.regs.getXReg (lastValueReg i.val)).toBitVec = (word r (k m) (17 * nBlocks r + i.val)).toBitVec →
      LanesAt st'.data.dmem m (lanePrefix (wordBlocks (word r (k m)) (nBlocks r))
        (word r (k m)) (17 * nBlocks r) i.val) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let C := lastCode i
  have hc := lastCert i
  obtain ⟨hbT, hbC, hbR, hbZ, lblZ, lblJ⟩ := lastPlaced i
  obtain ⟨hnT, hnC, hnR, hnZ⟩ := lastNonempty i
  let b := 17 * nBlocks r
  let I := b + i.val
  let A := wordBlocks (word r (k m)) (nBlocks r)
  let w := word r (k m)
  obtain ⟨_, hr⟩ := g.ra
  have hW : r.zeros + r.row ≤ 64 := hr.width_le
  have hW' : width r ≤ 64 := hr.width_le
  have hi := i.isLt
  have hnb : nBlocks r ≤ 3 := by change (r.zeros + r.row) / 17 ≤ 3; omega
  have hi64 : I < 2 ^ 64 := by dsimp [I, b]; omega
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  let e := frameEnv m st.data 352 []
  have he21 : e.regs .X21 = BitVec.ofNat 64 (width r) := s.regs .X21 (by simp [lastKept])
  have he24 : e.regs .X24 = BitVec.ofNat 64 r.zeros := s.regs .X24 (by simp [lastKept])
  have he25 : e.regs .X25 = BitVec.ofNat 64 b := s.regs .X25 (by simp [lastKept])
  have hI : (lastIndex i.val).eval e = BitVec.ofNat 64 I := indexEval r _ he25
  have hSkip := skipWord_eval hi64 (by omega : r.zeros < 2 ^ 64) (by omega : width r < 2 ^ 64) hI he24 he21
  refine exec_at (infix_of hbT hnT hp) hc.test hf hpc hm fun st1 hm1 hp1 ↦ ?_
  have hr1 := regKeep hm hm1 (by decide : Keep frameS lastKept) hc.testKeep
  have R1 : LastRegs m r st1.data := fun x hx ↦ (congrArg UInt64.toBitVec (hr1 x hx)).trans (s.regs x hx)
  have hBase : st1.data.regs.X8.toBitVec = rb m r P := by
    have he : st1.data.regs.X8.toBitVec = _ := hm1.regs .X8 _ hc.testStart
    rw [he]
    by_cases hz : i.val = 0
    · obtain ⟨hp', h9⟩ := s.addr0 hz
      simp only [hz, ↓reduceIte]
      change BinOp.apply .add .W64 st.data.regs.X23.toBitVec st.data.regs.X9.toBitVec = _
      rw [hp', h9, add64]
    · simp only [hz, ↓reduceIte]
      exact s.addr hz
  have h1 : Body m st1.data ∧ LanesAt st1.data.dmem m (lanePrefix A w b i.val) := by
    by_cases hz : i.val = 0
    · have hmem := hc.testMem0 hz
      refine ⟨s.body.frameStep h hf hm1 hc.testOk (fun w hw ↦ by rw [hmem] at hw; cases hw), ?_⟩
      have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hf hmem
      rw [hd, hz]
      have hs := s.lanes
      rw [hz] at hs
      exact hs
    · have hx : (Sym.reg .X9).eval e = (w (b + (i.val - 1))).toBitVec := s.prev hz
      obtain ⟨hb, hL, -⟩ := laneStore h s.body hm1 hc.testOk (by omega : i.val - 1 < 17)
        hx (hc.testMem hz) (hc.testStore hz) s.lanes
      rw [prefixStep, show i.val - 1 + 1 = i.val by omega] at hL
      exact ⟨hb, hL⟩
  obtain ⟨hb1, hL1⟩ := h1
  have zeroPath : st1.pc = Host.addrOf (c + C.zero.pos) → (I < r.zeros ∨ width r ≤ I) →
      Eventually (step1 Host.exe) R st1 := by
    intro hpZ hZ
    have hf1 := frameWF h hb1
    have hm1a := frameMatch h hb1
    refine exec_at (infix_of hbZ hnZ hp) hc.zero hf1 hpZ hm1a fun st2 hm2 hp2 ↦ ?_
    have hb2 := hb1.frameStep h hf1 hm2 hc.zeroOk (fun w hw ↦ by rw [hc.zeroMem] at hw; cases hw)
    have hd : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hf1 hc.zeroMem
    have hKeep0 : Keep frameS (if i.val = 16 then lastKept else .X8 :: lastKept) := by
      split <;> decide
    have hR := regKeep hm1a hm2 hKeep0 hc.zeroKeep
    have hRegs : LastRegs m r st2.data := fun x hx ↦ by
      have hx' : x ∈ (if i.val = 16 then lastKept else .X8 :: lastKept) := by split <;> simp [hx]
      exact (congrArg UInt64.toBitVec (hR x hx')).trans (R1 x hx)
    have h0 : w I = 0 := by
      change word r (k m) I = 0
      rcases hZ with hlt | hge
      · by_cases hw : I < width r
        · rw [word, ite_eq_left hw, NativeRustcVm.Transcript.RowsLeaf.leafWord_zero hlt]
        · exact ite_eq_right hw
      · exact ite_eq_right (by omega)
    have hpcJ : st2.pc = Host.addrOf (c + C.join.pos) := by
      change st2.pc = Host.addrOf (c + C.zero.pos + C.zero.code.length) at hp2
      rwa [Nat.add_assoc, hc.afterZero] at hp2
    refine cont st2 hpcJ hb2 hRegs (fun hi' ↦ ?_) ?_ (by rw [hd]; exact hL1)
    · exact (congrArg UInt64.toBitVec (hR .X8 (by simp [show i.val ≠ 16 by omega]))).trans hBase
    · change (st2.data.regs.getXReg (lastValueReg i.val)).toBitVec = (w I).toBitVec
      rw [h0]
      exact hm2.regs _ _ hc.zeroWord
  change PcOk e _ _ _ at hp1
  by_cases hs : I < r.zeros ∨ width r ≤ I
  · apply zeroPath ?_ hs
    simpa only [PcOk, hSkip, hs, decide_true, ↓reduceIte, hp.label lblZ] using hp1
  · have hlo : r.zeros ≤ I := by omega
    have hhi : I < width r := by omega
    have hf1 := frameWF h hb1
    have hm1a := frameMatch h hb1
    let e1 := frameEnv m st1.data 352 []
    have hpC : st1.pc = Host.addrOf (c + C.check.pos) := by
      simpa only [PcOk, hSkip, hs, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
        hc.afterTest] using hp1
    have hDelta : (lastDelta i.val).eval e1 = BitVec.ofNat 64 (8 * (I - r.zeros)) := by
      have h24 : e1.regs .X24 = BitVec.ofNat 64 r.zeros := R1 .X24 (by simp [lastKept])
      have h25 : e1.regs .X25 = BitVec.ofNat 64 b := R1 .X25 (by simp [lastKept])
      by_cases hz : i.val = 0
      · have hbz : I = b := by simp [I, hz]
        simp only [lastDelta, hz, ↓reduceIte]
        change UnOp.apply (.ubfm 61 60) .W64 (BinOp.apply .sub .W64 (e1.regs .X25) (e1.regs .X24)) = _
        rw [h25, h24, sub64, ofNat_sub (by omega) (by omega), lsl3, toNat_ofNat_lt (by omega), hbz]
      · have h10 : e1.regs .X10 = BitVec.ofNat 64 (I - r.zeros) := by
          change st1.data.regs.X10.toBitVec = _
          have hh : st1.data.regs.X10.toBitVec = _ := hm1.regs .X10 _ (hc.testDelta hz)
          change st1.data.regs.X10.toBitVec = BinOp.apply .sub .W64 ((lastIndex i.val).eval e) (e.regs .X24) at hh
          rw [hh, hI, he24, sub64, ofNat_sub hlo hi64]
        simp only [lastDelta, hz, ↓reduceIte]
        change UnOp.apply (.ubfm 61 60) .W64 (e1.regs .X10) = _
        rw [h10, lsl3, toNat_ofNat_lt (by omega)]
    have h26 : e1.regs .X26 = BitVec.ofNat 64 (8 * r.row) := R1 .X26 (by simp [lastKept])
    have hS := skipOffset_eval (by change I < r.zeros + r.row at hhi; omega) (by omega) hDelta h26
    refine exec_at (infix_of hbC hnC hp) hc.check hf1 hpC hm1a fun st2 hm2 hp2 ↦ ?_
    have hb2 := hb1.frameStep h hf1 hm2 hc.checkOk (fun w hw ↦ by rw [hc.checkMem] at hw; cases hw)
    have hd : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hf1 hc.checkMem
    have hR := regKeep hm1a hm2 (by decide : Keep frameS (.X8 :: lastKept)) hc.checkKeep
    have hRegs : LastRegs m r st2.data := fun x hx ↦ by
      exact (congrArg UInt64.toBitVec (hR x (List.mem_cons_of_mem _ hx))).trans (R1 x hx)
    have h8 : st2.data.regs.X8.toBitVec = rb m r P := (congrArg UInt64.toBitVec (hR .X8 (by simp))).trans hBase
    have h9 : st2.data.regs.X9.toBitVec = BitVec.ofNat 64 (8 * (I - r.zeros)) := (hm2.regs .X9 _ hc.checkX9).trans hDelta
    have hpR : st2.pc = Host.addrOf (c + C.read.pos) := by
      change PcOk e1 _ _ _ at hp2
      simpa only [PcOk, hS, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, hc.afterCheck] using hp2
    refine readLane h g hb2 hlo hhi (infix_of hbR hnR hp) hpR hc.read hc.readMem hc.readFrame hc.readWord ?_
      fun st3 hp3 hb3 hd' val keep ↦ ?_
    · change BinOp.apply .add .W64 st2.data.regs.X8.toBitVec st2.data.regs.X9.toBitVec = _
      rw [h8, h9, add64, ofInt_zero64, BitVec.add_zero, ← off_off]
    · have hpcJ : st3.pc = Host.addrOf (c + C.join.pos) := by
        simpa only [PcOk, hp.label lblJ] using hp3
      refine cont st3 hpcJ hb3 (fun x hx ↦ ?_) (fun hi' ↦ ?_) val (by rw [hd', hd]; exact hL1)
      · have hx' : x ∈ (if i.val = 16 then lastKept else .X8 :: lastKept) := by split <;> simp [hx]
        exact (congrArg UInt64.toBitVec (keep x (hc.readKeep x hx'))).trans (hRegs x hx)
      · exact (congrArg UInt64.toBitVec (keep .X8 (hc.readKeep .X8 (by simp [show i.val ≠ 16 by omega])))).trans h8

private theorem loopLast (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P)
    (hkf : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    (i : Fin 17) {st : MachineState} (hpc : st.pc = Host.addrOf (c + (lastCode i).test.pos))
    (s : AtLast m r P i.val st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost r m s.data) st := by
  have hi := i.isLt
  refine stepLast hp h.1 g i hpc s fun st' hpc' hb' hR' hX8 hVal hL ↦ ?_
  by_cases hlt : i.val < 16
  · have hn : i.val + 1 < 17 := by omega
    let j : Fin 17 := ⟨i.val + 1, hn⟩
    have hstep : i.val + 1 - 1 = i.val := by omega
    have hnew : st'.pc = Host.addrOf (c + (lastCode j).test.pos) := by
      rwa [lastNext i hlt] at hpc'
    refine loopLast hp h g hkf j hnew ⟨hb', hR', (fun h0 ↦ ?_), (fun _ ↦ hX8 hlt), ?_, ?_⟩
    · change i.val + 1 = 0 at h0
      omega
    · intro _
      change st'.data.regs.X9.toBitVec = (word r (k m) (17 * nBlocks r + (i.val + 1 - 1))).toBitVec
      rw [hstep]
      rw [lastValueReg, ite_eq_right (by omega)] at hVal
      exact hVal
    · change LanesAt st'.data.dmem m (lanePrefix _ _ _ (i.val + 1 - 1))
      rwa [hstep]
  · have he : i = ⟨16, by decide⟩ := Fin.ext (by change i.val = 16; omega)
    subst i
    rw [lastFinal] at hpc'
    have hf := frameWF h.1 hb'
    have hm := frameMatch h.1 hb'
    refine exec_at (infix_of b81_in_code (by simp [b81]) hp) exit_b81 hf hpc' hm fun st'' hm'' hpc'' ↦ ?_
    obtain ⟨hok, hW, hw, hk⟩ := ok_b81
    have hx : (Sym.reg .X8).eval (frameEnv m st'.data 352 []) =
        (word r (k m) (17 * nBlocks r + 16)).toBitVec := hVal
    obtain ⟨hb'', hL', -⟩ := laneStore h.1 hb' hm'' hok (by decide : 16 < 17) hx hW hw hL
    rw [prefixStep] at hL'
    have hrem : LanesAt st''.data.dmem m (beforePad r (k m)) := by
      intro n hn
      unfold beforePad
      rw [← prefixRate, lane_ofFn _ hn]
      exact hL' n hn
    have hk' := regKeep hm hm'' (by decide : Keep frameS lastKept) hk
    simp only [PcOk, hp.label (j := b154Offset) label_148_at] at hpc''
    exact padFinish hp h hkf hpc'' hb''
      ((congrArg UInt64.toBitVec (hk' .X20 (by simp [lastKept]))).trans (hR' .X20 (by simp [lastKept])))
      ((congrArg UInt64.toBitVec (hk' .X29 (by simp [lastKept]))).trans (hR' .X29 (by simp [lastKept]))) hrem
termination_by 17 - i.val
decreasing_by omega

/-- The last rate block follows `nBlocks` whole blocks. -/
theorem absorbLast (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P)
    (hkf : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + b13Offset)) (hb : Body m st.data)
    (s : Last m r P st.data)
    (hL : LanesAt st.data.dmem m (Keccak.lane (wordBlocks (word r (k m)) (nBlocks r)))) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost r m s.data) st := by
  have bvNat (x : UInt64) : x.toBitVec = BitVec.ofNat 64 x.toNat := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]; rfl
  refine loopLast hp h g hkf ⟨0, by decide⟩ hpc ⟨hb, ?_, fun _ ↦ ⟨s.x23, s.x9⟩,
    fun hf ↦ (hf rfl).elim, fun hf ↦ (hf rfl).elim, ?_⟩
  · intro x hx
    simp only [lastKept, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg UInt64.toBitVec s.x20
    · rw [show (st.data.regs.getXReg .X21) = _ from s.x21, bvNat, h.2.2.2.2.1]; rfl
    · exact s.x24
    · exact s.x25
    · exact s.x26
    · rw [show (st.data.regs.getXReg .X29) = _ from s.x29, bvNat, h.2.2.2.2.2.1]; rfl
  · intro j hj
    simpa only [Nat.zero_sub, lanePrefix, Nat.not_lt_zero, ↓reduceIte] using hL j hj

end
end NativeRustcVmArm.Sumcheck.Leaf
