module

public import NativeRustcVmArm.Sumcheck.Leaf.LastExec

/-! Absorb the final rate block, one lane at a time, then pad and return. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak Native.Keccak.Proof
open NativeRustcVmArm.Sumcheck.RowsLeaf (add64 sub64 lsl3 ofNat_add ofNat_sub ofNat_ult toNat_ofNat_lt)

@[expose] public section

abbrev rb (m : MachineData) (r : RowsW) (P : BitVec 64) := off P (rowStart r (k m))

def lastReg (m : MachineData) (r : RowsW) (P : BitVec 64) : XReg → BitVec 64
  | .X8 => rb m r P
  | .X19 => out m
  | .X20 => BitVec.ofNat 64 (8 * width r)
  | .X21 => BitVec.ofNat 64 (width r)
  | .X24 => BitVec.ofNat 64 (17 * nBlocks r)
  | .X25 => BitVec.ofNat 64 (8 * width r)
  | _ => 0

/-- The registers kept through the unrolled absorption. -/
def LastRegs (m : MachineData) (r : RowsW) (P : BitVec 64) (d : MachineData) : Prop :=
  ∀ x ∈ lastKept, (d.regs.getXReg x).toBitVec = lastReg m r P x

/-- Before lane `i`: the lanes before it absorbed, its index in `X10`. -/
structure AtLast (m : MachineData) (r : RowsW) (P : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  body : Body m d
  regs : LastRegs m r P d
  index : i ≠ 0 → d.regs.X10.toBitVec = BitVec.ofNat 64 (17 * nBlocks r + i)
  lanes : LanesAt d.dmem m (lanePrefix (wordBlocks (word r (k m)) (nBlocks r))
    (word r (k m)) (17 * nBlocks r) i)

/-- Lane `i`'s entry: its check when its word is one of the leaf's, else its zero path. -/
def lastPos (r : RowsW) (i : Fin 17) : Nat :=
  if 17 * nBlocks r + i.val < width r then (lastCheck i).pos else (lastZero i).pos

end

public section

variable [Host] {c : Nat} {m : MachineData} {r : RowsW} {a : NativeRustcVm.Region} {P : BitVec 64}

omit [Host] in
private theorem nextIn_eval [Labels] {e : Env} (hw : width r ≤ 64) (i : Fin 16)
    (h24 : e.regs .X24 = BitVec.ofNat 64 (17 * nBlocks r))
    (h21 : e.regs .X21 = BitVec.ofNat 64 (width r)) :
    (nextIn i.val).eval e = decide (17 * nBlocks r + (i.val + 1) < width r) := by
  have hi := i.isLt
  have hb : 17 * nBlocks r ≤ 64 := by
    have : 17 * nBlocks r ≤ width r := Nat.mul_div_le _ _
    omega
  change CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (e.regs .X24) (BitVec.ofNat 64 (i.val + 1)))
    (e.regs .X21) = _
  rw [h24, h21, add64, ← BitVec.ofNat_add]
  simp only [CmpOp.apply, low_W64]
  exact ofNat_ult (by omega) (by omega)

private theorem stepLast (hp : Placed code c) (h : StackOk m keccak256WordsLeafStack)
    (g : Input m a r P) (i : Fin 16) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + lastPos r i.castSucc)) (s : AtLast m r P i.val st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + lastPos r (next i)) → AtLast m r P (i.val + 1) st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := lastCert i
  obtain ⟨hbC, hbR, hbJ, hbZ⟩ := lastPlaced i
  obtain ⟨hnC, hnR, hnJ, hnZ⟩ := lastNonempty i
  let b := 17 * nBlocks r
  let I := b + i.val
  let A := wordBlocks (word r (k m)) (nBlocks r)
  let w := word r (k m)
  have hW : width r ≤ 64 := g.width
  have hi := i.isLt
  have hb64 : b ≤ 64 := by
    have : 17 * nBlocks r ≤ width r := Nat.mul_div_le _ _
    change 17 * nBlocks r ≤ 64
    omega
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  have h21 : st.data.regs.X21.toBitVec = BitVec.ofNat 64 (width r) := s.regs .X21 (by simp [lastKept])
  have h24 : st.data.regs.X24.toBitVec = BitVec.ofNat 64 b := s.regs .X24 (by simp [lastKept])
  -- the common end: the registers, the index and the lanes give the next lane's invariant
  have finish : ∀ st' : MachineState, Body m st'.data → LastRegs m r P st'.data →
      st'.data.regs.X10.toBitVec = BitVec.ofNat 64 (b + (i.val + 1)) →
      LanesAt st'.data.dmem m (lanePrefix A w b (i.val + 1)) →
      st'.pc = Host.addrOf (c + lastPos r (next i)) → Eventually (step1 Host.exe) R st' :=
    fun st' hb' hR h10 hL hpc' ↦ cont st' hpc' ⟨hb', hR, fun _ ↦ h10, hL⟩
  have h10v : (Sym.bin .add .W64 (.reg .X24) (.lit (i.val + 1 : Nat))).eval (frameEnv m st.data 336 []) =
      BitVec.ofNat 64 (b + (i.val + 1)) := by
    change BinOp.apply .add .W64 st.data.regs.X24.toBitVec (BitVec.ofNat 64 (i.val + 1)) = _
    rw [h24, add64, ← BitVec.ofNat_add]
  unfold lastPos at hpc
  simp only [Fin.val_castSucc] at hpc
  by_cases hI : I < width r
  swap
  · simp only [show ¬ 17 * nBlocks r + i.val < width r from hI, ↓reduceIte] at hpc
    refine exec_at (infix_of hbZ hnZ hp) hc.zero hf hpc hm fun st1 hm1 hp1 ↦ ?_
    obtain ⟨hb1, hL1, -⟩ := laneStoreAs h s.body hf hm1 hc.zeroOk (by omega : i.val < 17)
      hc.zeroWrites hc.zeroStore (laneLoad (by omega) s.lanes) s.lanes
    have h0 : w I = 0 := ite_eq_right hI
    rw [show lanePrefix A w b i.val i.val = lanePrefix A w b i.val i.val ^^^ w (b + i.val) by
      rw [show w (b + i.val) = 0 from h0, UInt64.xor_zero], prefixStep] at hL1
    have hR := regKeep hm hm1 (by decide : Keep frameS lastKept) hc.zeroKeep
    have h10 : st1.data.regs.X10.toBitVec = BitVec.ofNat 64 (b + (i.val + 1)) :=
      (hm1.regs .X10 _ hc.zeroX10).trans h10v
    refine finish st1 hb1 (fun x hx ↦ (congrArg UInt64.toBitVec (hR x hx)).trans (s.regs x hx)) h10 hL1 ?_
    have hn : (nextIn i.val).not.eval (frameEnv m st.data 336 []) =
        !decide (b + (i.val + 1) < width r) := by
      rw [SBool.eval, nextIn_eval (r := r) (e := frameEnv m st.data 336 []) hW i h24 h21]
    change PcOk (frameEnv m st.data 336 []) _ _ _ at hp1
    have hne : ¬ b + (i.val + 1) < width r := by omega
    simp only [PcOk, hn, hne, decide_false, Bool.not_false, ↓reduceIte,
      hp.label (lastZeroAt (next i))] at hp1
    unfold lastPos
    simp only [show ¬ 17 * nBlocks r + (next i).val < width r from hne, ↓reduceIte]
    exact hp1
  · simp only [show 17 * nBlocks r + i.val < width r from hI, ↓reduceIte] at hpc
    have hOff : (lastOffset i.val).eval (frameEnv m st.data 336 []) = BitVec.ofNat 64 (8 * I) := by
      have h10 : (st.data.regs.getXReg (if i.val = 0 then .X24 else .X10)).toBitVec = BitVec.ofNat 64 I := by
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]
          rw [show I = b by simp [I, h0]]
          exact h24
        · simp only [h0, ↓reduceIte]
          exact s.index h0
      change UnOp.apply (.ubfm 61 60) .W64 (st.data.regs.getXReg (if i.val = 0 then .X24 else .X10)).toBitVec = _
      rw [h10, lsl3, toNat_ofNat_lt (by omega)]
    have h25 : (frameEnv m st.data 336 []).regs .X25 = BitVec.ofNat 64 (8 * width r) :=
      s.regs .X25 (by simp [lastKept])
    have hS := skipOffset_eval (by omega : 8 * I < 2 ^ 64) (by omega : 8 * width r < 2 ^ 64) hOff h25
    rw [decide_eq_false (by omega : ¬ 8 * width r ≤ 8 * I)] at hS
    refine exec_at (infix_of hbC hnC hp) hc.check hf hpc hm fun st1 hm1 hp1 ↦ ?_
    have hb1 := s.body.frameStep h hf hm1 hc.checkOk (fun w hw ↦ by rw [hc.checkMem] at hw; cases hw)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hf hc.checkMem
    have hR := regKeep hm hm1 (by decide : Keep frameS lastKept) hc.checkKeep
    have R1 : LastRegs m r P st1.data :=
      fun x hx ↦ (congrArg UInt64.toBitVec (hR x hx)).trans (s.regs x hx)
    have h9 : st1.data.regs.X9.toBitVec = BitVec.ofNat 64 (8 * I) := (hm1.regs .X9 _ hc.checkX9).trans hOff
    have hpR : st1.pc = Host.addrOf (c + (lastRead i).pos) := by
      change PcOk (frameEnv m st.data 336 []) _ _ _ at hp1
      simpa only [PcOk, hS, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, hc.afterCheck] using hp1
    have h8 : st1.data.regs.X8.toBitVec = rb m r P := R1 .X8 (by simp [lastKept])
    refine readStore h g hb1 hI (by omega : i.val < 17) (infix_of hbR hnR hp) hpR hc.read hc.readOk
      hc.readWrites hc.readStore ?_ (by rw [hd]; exact s.lanes) fun st2 hp2 hb2 hL2 _ hr2 ↦ ?_
    · change BinOp.apply .add .W64 st1.data.regs.X8.toBitVec st1.data.regs.X9.toBitVec = _
      rw [h8, h9, add64, ofInt_zero64, BitVec.add_zero, ← off_off]
    rw [prefixStep] at hL2
    let e1 := frameEnv m st1.data 336 [(off P (rowStart r (k m) + 8 * I), 8)]
    have h24' : e1.regs .X24 = BitVec.ofNat 64 (17 * nBlocks r) := R1 .X24 (by simp [lastKept])
    have h21' : e1.regs .X21 = BitVec.ofNat 64 (width r) := R1 .X21 (by simp [lastKept])
    have R2 : LastRegs m r P st2.data := fun x hx ↦ by
      refine (hr2 x (.reg x) (hc.readKeep x hx)).trans ?_
      exact R1 x hx
    have h10 : st2.data.regs.X10.toBitVec = BitVec.ofNat 64 (b + (i.val + 1)) := by
      refine (hr2 .X10 _ hc.readX10).trans ?_
      change BinOp.apply .add .W64 (e1.regs .X24) (BitVec.ofNat 64 (i.val + 1)) = _
      rw [h24', add64, ← BitVec.ofNat_add]
    have hn := nextIn_eval (r := r) hW i h24' h21'
    -- the jump after the read
    have jump : st2.pc = Host.addrOf (c + (lastJump i).pos) →
        (∀ st3 : MachineState, PcOk (frameEnv m st2.data 336 []) (.jump (lastJumpLabel i))
            (Host.addrOf (c + (lastJump i).pos + (lastJump i).code.length)) st3 →
          Body m st3.data → LastRegs m r P st3.data →
          st3.data.regs.X10.toBitVec = BitVec.ofNat 64 (b + (i.val + 1)) →
          LanesAt st3.data.dmem m (lanePrefix A w b (i.val + 1)) →
          Eventually (step1 Host.exe) R st3) → Eventually (step1 Host.exe) R st2 := by
      intro hpJ k3
      have hf2 := frameWF h hb2
      have hm2 := frameMatch h hb2
      refine exec_at (infix_of hbJ hnJ hp) hc.jump hf2 hpJ hm2 fun st3 hm3 hp3 ↦ ?_
      have hb3 := hb2.frameStep h hf2 hm3 hc.jumpOk (fun w hw ↦ by rw [hc.jumpMem] at hw; cases hw)
      have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hf2 hc.jumpMem
      have hR3 := regKeep hm2 hm3 (by decide : Keep frameS (.X10 :: lastKept)) hc.jumpKeep
      exact k3 st3 hp3 hb3
        (fun x hx ↦ (congrArg UInt64.toBitVec (hR3 x (List.mem_cons_of_mem _ hx))).trans (R2 x hx))
        ((congrArg UInt64.toBitVec (hR3 .X10 (by simp))).trans h10) (by rw [hd3]; exact hL2)
    have hfall : Host.addrOf (c + (lastRead i).pos + (lastRead i).code.length) =
        Host.addrOf (c + (lastJump i).pos) := by rw [Nat.add_assoc, hc.afterRead]
    change PcOk e1 _ _ _ at hp2
    by_cases hN : b + (i.val + 1) < width r
    · have hpos : lastPos r (next i) = (lastCheck (next i)).pos := by
        unfold lastPos
        exact ite_eq_left hN
      by_cases h0 : i.val = 0
      · refine finish st2 hb2 R2 h10 hL2 ?_
        have hn0 : (nextIn 0).eval e1 = true := by
          rw [h0] at hn hN
          simpa only [b, hN, decide_true] using hn
        simpa only [lastReadExit, h0, ↓reduceIte, PcOk, hn0, hpos,
          hp.label (lastCheckAt i)] using hp2
      · have hn1 : (nextIn i.val).not.eval e1 = false := by
          rw [SBool.eval, hn, decide_eq_true (show 17 * nBlocks r + (i.val + 1) < width r from hN)]
          rfl
        refine jump ?_ fun st3 hp3 hb3 hR3 h103 hL3 ↦ finish st3 hb3 hR3 h103 hL3 ?_
        · simpa only [lastReadExit, h0, ↓reduceIte, PcOk, hn1, Bool.false_eq_true, hfall] using hp2
        · simpa only [PcOk, lastJumpLabel, h0, ↓reduceIte, hpos, hp.label (lastCheckAt i)] using hp3
    · have hpos : lastPos r (next i) = (lastZero (next i)).pos := by
        unfold lastPos
        exact ite_eq_right hN
      by_cases h0 : i.val = 0
      · have hn0 : (nextIn 0).eval e1 = false := by
          rw [h0] at hn hN
          simpa only [b, hN, decide_false] using hn
        refine jump ?_ fun st3 hp3 hb3 hR3 h103 hL3 ↦ finish st3 hb3 hR3 h103 hL3 ?_
        · simpa only [lastReadExit, h0, ↓reduceIte, PcOk, hn0, Bool.false_eq_true, hfall] using hp2
        · simpa only [PcOk, lastJumpLabel, h0, ↓reduceIte, hpos, hp.label (lastZeroAt (next i))] using hp3
      · refine finish st2 hb2 R2 h10 hL2 ?_
        have hn1 : (nextIn i.val).not.eval e1 = true := by
          rw [SBool.eval, hn, decide_eq_false (show ¬ 17 * nBlocks r + (i.val + 1) < width r from hN)]
          rfl
        simpa only [lastReadExit, h0, ↓reduceIte, PcOk, hn1, hpos, hp.label (lastZeroAt (next i))] using hp2

private theorem lastLane (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P)
    (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + lastPos r 16)) (s : AtLast m r P 16 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost r m s.data) st := by
  have hW : width r ≤ 64 := g.width
  have hb64 : 17 * nBlocks r ≤ 64 := by
    have : 17 * nBlocks r ≤ width r := Nat.mul_div_le _ _
    omega
  let I := 17 * nBlocks r + 16
  let w := word r (k m)
  -- the XOR into lane `16` and the padding
  have store : ∀ st' : MachineState, st'.pc = Host.addrOf (c + b81Offset) → Body m st'.data →
      (∀ x ∈ [XReg.X19, .X20, .X21], (st'.data.regs.getXReg x).toBitVec = lastReg m r P x) →
      st'.data.regs.X8.toBitVec = (w I).toBitVec →
      LanesAt st'.data.dmem m (lanePrefix (wordBlocks w (nBlocks r)) w (17 * nBlocks r) 16) →
      Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost r m s.data) st' := by
    intro st' hpc' hb' hR' hVal hL
    have hf := frameWF h.1 hb'
    have hm := frameMatch h.1 hb'
    refine exec_at (infix_of b81_in_code (by simp [b81]) hp) exit_b81 hf hpc' hm fun st'' hm'' hpc'' ↦ ?_
    obtain ⟨hok, hWr, hw, hk⟩ := ok_b81
    have hx : (Sym.reg .X8).eval (frameEnv m st'.data 336 []) = (w I).toBitVec := hVal
    obtain ⟨hb'', hL', -⟩ := laneStore h.1 hb' hf hm'' hok (by decide : 16 < 17) hx hWr hw hL
    rw [prefixStep] at hL'
    have hrem : LanesAt st''.data.dmem m (beforePad r (k m)) := by
      intro n hn
      unfold beforePad
      rw [← prefixRate, lane_ofFn _ hn]
      exact hL' n hn
    have hk' := regKeep hm hm'' (by decide : Keep frameS [.X19, .X20, .X21]) hk
    simp only [PcOk, hp.label (j := b154Offset) label_117_at] at hpc''
    exact padFinish hp h hkf hpc'' hb''
      ((congrArg UInt64.toBitVec (hk' .X19 (by simp))).trans (hR' .X19 (by simp)))
      ((congrArg UInt64.toBitVec (hk' .X20 (by simp))).trans (hR' .X20 (by simp))) hrem
  have hsub : ∀ x ∈ [XReg.X19, .X20, .X21], x ∈ lastKept := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lastKept]
  have hf := frameWF h.1 s.body
  have hm := frameMatch h.1 s.body
  unfold lastPos at hpc
  by_cases hI : I < width r
  swap
  · simp only [show ¬ 17 * nBlocks r + (16 : Fin 17).val < width r from hI, ↓reduceIte] at hpc
    refine exec_at (infix_of b80_in_code (by simp [b80]) hp) exit_b80 hf hpc hm fun st1 hm1 hp1 ↦ ?_
    obtain ⟨hok, hm0, h8, hk⟩ := ok_b80
    have hb1 := s.body.frameStep h.1 hf hm1 hok (fun w hw ↦ by rw [hm0] at hw; cases hw)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hf hm0
    have hR := regKeep hm hm1 (by decide : Keep frameS [.X19, .X20, .X21, .X24, .X25]) hk
    have hp81 : st1.pc = Host.addrOf (c + b81Offset) := by
      simpa only [PcOk, Nat.add_assoc, b80_next] using hp1
    refine store st1 hp81 hb1 (fun x hx ↦ (congrArg UInt64.toBitVec (hR x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp))).trans (s.regs x (hsub x hx))) ?_ (by rw [hd]; exact s.lanes)
    have h0 : w I = 0 := ite_eq_right hI
    rw [h0]
    exact hm1.regs .X8 _ h8
  · simp only [show 17 * nBlocks r + (16 : Fin 17).val < width r from hI, ↓reduceIte] at hpc
    have hOff : (lastOffset 16).eval (frameEnv m st.data 336 []) = BitVec.ofNat 64 (8 * I) := by
      change UnOp.apply (.ubfm 61 60) .W64 st.data.regs.X10.toBitVec = _
      rw [s.index (by decide), lsl3, toNat_ofNat_lt (by omega)]
    have h25 : (frameEnv m st.data 336 []).regs .X25 = BitVec.ofNat 64 (8 * width r) :=
      s.regs .X25 (by simp [lastKept])
    have hS := skipOffset_eval (by omega : 8 * I < 2 ^ 64) (by omega : 8 * width r < 2 ^ 64) hOff h25
    rw [decide_eq_false (by omega : ¬ 8 * width r ≤ 8 * I)] at hS
    refine exec_at (infix_of b78_in_code (by simp [b78]) hp) exit_b78 hf hpc hm fun st1 hm1 hp1 ↦ ?_
    obtain ⟨hok, hm0, h9, hk⟩ := ok_b78
    have hb1 := s.body.frameStep h.1 hf hm1 hok (fun w hw ↦ by rw [hm0] at hw; cases hw)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hf hm0
    have hR := regKeep hm hm1 (by decide : Keep frameS lastKept) hk
    have R1 : LastRegs m r P st1.data :=
      fun x hx ↦ (congrArg UInt64.toBitVec (hR x hx)).trans (s.regs x hx)
    have h9' : st1.data.regs.X9.toBitVec = BitVec.ofNat 64 (8 * I) := (hm1.regs .X9 _ h9).trans hOff
    have hpR : st1.pc = Host.addrOf (c + b79Offset) := by
      change PcOk (frameEnv m st.data 336 []) _ _ _ at hp1
      simpa only [PcOk, hS, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b78_next] using hp1
    obtain ⟨hmem, hkeep, hx8, hk'⟩ := ok_b79
    refine readLane h.1 g hb1 hI (infix_of b79_in_code (by simp [b79]) hp) hpR exit_b79 hmem hkeep hx8 ?_
      fun st2 hp2 hb2 hd2 hv keep ↦ ?_
    · change BinOp.apply .add .W64 st1.data.regs.X8.toBitVec st1.data.regs.X9.toBitVec = _
      rw [show st1.data.regs.X8.toBitVec = rb m r P from R1 .X8 (by simp [lastKept]), h9', add64,
        ofInt_zero64, BitVec.add_zero, ← off_off]
    have hp81 : st2.pc = Host.addrOf (c + b81Offset) := by
      simpa only [PcOk, hp.label (j := b81Offset) label_61_at] using hp2
    exact store st2 hp81 hb2 (fun x hx ↦ (congrArg UInt64.toBitVec (keep x (hk' x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)))).trans (R1 x (hsub x hx))) hv (by rw [hd2, hd]; exact s.lanes)

private theorem loopLast (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P)
    (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    (i : Fin 17) {st : MachineState} (hpc : st.pc = Host.addrOf (c + lastPos r i))
    (s : AtLast m r P i.val st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost r m s.data) st := by
  have hi := i.isLt
  by_cases hlt : i.val < 16
  · refine stepLast hp h.1 g ⟨i.val, hlt⟩ (by simpa only [Fin.castSucc_mk, Fin.eta] using hpc) s
      fun st' hpc' s' ↦ ?_
    exact loopLast hp h g hkf ⟨i.val + 1, by omega⟩ hpc' s'
  · have he : i = 16 := Fin.ext (by change i.val = 16; omega)
    subst i
    exact lastLane hp h g hkf hpc s
termination_by 17 - i.val
decreasing_by omega

/-- The last rate block follows `nBlocks` whole blocks. -/
theorem absorbLast (hp : Placed code c) {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P)
    (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + b13Offset)) (hb : Body m st.data)
    (s : Last m r P st.data)
    (hL : LanesAt st.data.dmem m (Keccak.lane (wordBlocks (word r (k m)) (nBlocks r)))) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost r m s.data) st := by
  have bvNat (x : UInt64) : x.toBitVec = BitVec.ofNat 64 x.toNat := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]; rfl
  have hW : width r ≤ 64 := g.width
  have hb64 : 17 * nBlocks r ≤ 64 := by
    have : 17 * nBlocks r ≤ width r := Nat.mul_div_le _ _
    omega
  have hf := frameWF h.1 hb
  have hm := frameMatch h.1 hb
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hm0, h8, hk⟩ := ok_b13
  have hb' := hb.frameStep h.1 hf hm' hok (fun w hw ↦ by rw [hm0] at hw; cases hw)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hf hm0
  have hR := regKeep hm hm' (by decide : Keep frameS [.X19, .X20, .X21, .X24, .X25]) hk
  have h21 : st.data.regs.X21.toBitVec = BitVec.ofNat 64 (width r) := by
    rw [s.x21, bvNat, h.2.2.2.2.1]
  have h20 : st.data.regs.X20.toBitVec = BitVec.ofNat 64 (8 * width r) := by
    rw [s.x20, bvNat, h.2.2.2.2.2.1]
  have hx8 : st'.data.regs.X8.toBitVec = rb m r P := by
    refine (hm'.regs .X8 _ h8).trans ?_
    change BinOp.apply .add .W64 st.data.regs.X28.toBitVec st.data.regs.X9.toBitVec = _
    rw [s.x28, s.x9, add64]
  have regs : LastRegs m r P st'.data := by
    intro x hx
    simp only [lastKept, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx8
    · exact (congrArg UInt64.toBitVec (hR .X19 (by simp))).trans (congrArg UInt64.toBitVec s.x19)
    · exact (congrArg UInt64.toBitVec (hR .X20 (by simp))).trans h20
    · exact (congrArg UInt64.toBitVec (hR .X21 (by simp))).trans h21
    · exact (congrArg UInt64.toBitVec (hR .X24 (by simp))).trans s.x24
    · exact (congrArg UInt64.toBitVec (hR .X25 (by simp))).trans s.x25
  have hcond : (SBool.cmp .ult .W64 (.reg .X24) (.reg .X21)).not.eval (frameEnv m st.data 336 []) =
      !decide (17 * nBlocks r < width r) := by
    change (!CmpOp.apply .ult .W64 st.data.regs.X24.toBitVec st.data.regs.X21.toBitVec) = _
    rw [s.x24, h21]
    simp only [CmpOp.apply, low_W64]
    rw [ofNat_ult (by omega) (by omega)]
  have hpos : st'.pc = Host.addrOf (c + lastPos r 0) := by
    change PcOk (frameEnv m st.data 336 []) _ _ _ at hpc'
    unfold lastPos
    by_cases h0 : 17 * nBlocks r < width r
    · simp only [PcOk, hcond, h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.add_assoc, b13_next] at hpc'
      simp only [Fin.val_zero, Nat.add_zero, h0, ↓reduceIte]
      exact hpc'
    · simp only [PcOk, hcond, h0, decide_false, Bool.not_false, ↓reduceIte,
        hp.label (lastZeroAt 0)] at hpc'
      simp only [Fin.val_zero, Nat.add_zero, h0, ↓reduceIte]
      exact hpc'
  refine loopLast hp h g hkf 0 hpos ⟨hb', regs, fun hf ↦ (hf rfl).elim, ?_⟩
  intro j hj
  rw [hd]
  simpa only [Fin.val_zero, lanePrefix, Nat.not_lt_zero, ↓reduceIte] using hL j hj

end
end NativeRustcVmArm.Sumcheck.Leaf
