module

public import NativeRustcVmArm.Sumcheck.Leaf.WholeBase

/-! Read and accumulate the ordinary lanes of a whole rate block. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model LeanVM.Semantics NativeRustcVm.Keccak
open NativeRustcVmArm.Sumcheck.RowsLeaf (add64 sub64 ofNat_sub ofNat_add)

@[expose] public section

abbrev fullPrefix (m : MachineData) (r : RowsW) (n i : Nat) :=
  lanePrefix (wordBlocks (word r (k m)) n) (word r (k m)) (17 * n) i

end

public section

variable {m : MachineData} {r : RowsW} {P : BitVec 64} {n : Nat}

private theorem indexBits {d : MachineData} (s : FullRegs m r P n d) {i : Nat} (hi : i ≤ 16) :
    BinOp.apply .sub .W64 d.regs.X20.toBitVec (BitVec.ofNat 64 (16 - i)) =
      BitVec.ofNat 64 (17 * n + i) := by
  have h20 : d.regs.X20.toBitVec = BitVec.ofNat 64 (17 * n + 16) := s .X20 (by simp [fullKept])
  rw [h20, sub64]
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.ofNat_add, show 17 * n + i + (16 - i) = 17 * n + 16 by omega]

private theorem deltaBits {i z : Nat} (hi : z ≤ 17 * n + i) :
    (0#64 - BitVec.ofNat 64 (8 * z)) + BitVec.ofNat 64 (136 * n) + BitVec.ofNat 64 (8 * i) =
      BitVec.ofNat 64 (8 * (17 * n + i - z)) := by
  have hsum : BitVec.ofNat 64 (136 * n) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * (17 * n + i)) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  calc
    _ = (BitVec.ofNat 64 (136 * n) + BitVec.ofNat 64 (8 * i)) - BitVec.ofNat 64 (8 * z) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
      ring
    _ = _ := by
      rw [hsum]
      apply BitVec.sub_eq_iff_eq_add.mpr
      rw [← BitVec.ofNat_add]
      congr 1
      omega

private theorem biasBits (i : Nat) : BitVec.ofInt 64 (64 - 8 * (i : Int)) = 64#64 - BitVec.ofNat 64 (8 * i) := by
  symm
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.ofInt_natCast 64 (8 * i), ← BitVec.ofInt_add]
  push_cast
  rw [show (64 - 8 * (i : Int) + 8 * (i : Int)) = 64 by omega]
  rfl

/-- The gate's word index, tested against the zeros and width. -/
theorem fullSkip [Kraken.Labels] {d : MachineData} (s : FullRegs m r P n d) (hW : width r ≤ 64)
    (hn : n < nBlocks r) {i : Nat} (hi : i ≤ 16) :
    (skipWord (fullIndex i)).eval (frameEnv m d 352 []) = decide (17 * n + i < r.zeros) := by
  have hlt : 17 * n + i < width r := by change n < width r / 17 at hn; omega
  have hz : r.zeros < 2 ^ 64 := by change r.zeros + r.row ≤ 64 at hW; omega
  have hIdx : (fullIndex i).eval (frameEnv m d 352 []) = BitVec.ofNat 64 (17 * n + i) :=
    indexBits s hi
  have hs := skipWord_eval (by omega : 17 * n + i < 2 ^ 64) hz (by omega : width r < 2 ^ 64) hIdx
    (s .X24 (by simp [fullKept])) (s .X21 (by simp [fullKept]))
  simpa only [show ¬ width r ≤ 17 * n + i by omega, or_false] using hs

/-- A nonzero word of a whole block lies inside its row. -/
theorem fullRange [Kraken.Labels] {d : MachineData} (s : FullRegs m r P n d) (hW : width r ≤ 64)
    (hn : n < nBlocks r) {i : Nat} (hi : i ≤ 16) (hz : r.zeros ≤ 17 * n + i) :
    (skipOffset (fullDelta i)).eval (frameEnv m d 352 []) = false := by
  have hlt : 17 * n + i < r.zeros + r.row := by
    change n < (r.zeros + r.row) / 17 at hn
    omega
  have hnd : 8 * r.row < 2 ^ 64 := by change r.zeros + r.row ≤ 64 at hW; omega
  have h23 : d.regs.X23.toBitVec = BitVec.ofNat 64 (136 * n) := s .X23 (by simp [fullKept])
  have h29 : d.regs.X29.toBitVec = 0#64 - BitVec.ofNat 64 (8 * r.zeros) := s .X29 (by simp [fullKept])
  have hDelta : (fullDelta i).eval (frameEnv m d 352 []) = BitVec.ofNat 64 (8 * (17 * n + i - r.zeros)) := by
    by_cases h0 : i = 0
    · subst i
      change BinOp.apply .add .W64 d.regs.X29.toBitVec d.regs.X23.toBitVec = _
      rw [h29, h23, add64]
      have hh := deltaBits (n := n) (i := 0) hz
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by decide, BitVec.add_zero] at hh
      exact hh
    · simp only [fullDelta, h0, ↓reduceIte]
      change BinOp.apply .add .W64 (BinOp.apply .add .W64 d.regs.X29.toBitVec d.regs.X23.toBitVec)
        (BitVec.ofNat 64 (8 * i)) = _
      rw [h29, h23, add64, add64]
      exact deltaBits hz
  exact skipOffset_eval (by omega) hnd hDelta (s .X26 (by simp [fullKept]))

/-- The reader's biased base gives the selected word after the load's displacement. -/
theorem fullAddress [Kraken.Labels] {d : MachineData} (s : FullRegs m r P n d) {regions : List (BitVec 64 × Nat)}
    {i : Nat} (hz : r.zeros ≤ 17 * n + i) :
    fullAddr.eval (Env.ofMachine d regions) =
      off P (rowStart r (k m) + 8 * (17 * n + i - r.zeros)) + BitVec.ofInt 64 (64 - 8 * i) := by
  have h19 : d.regs.X19.toBitVec = rb m r P - BitVec.ofNat 64 (8 * r.zeros) + 64#64 := s .X19 (by simp [fullKept])
  have h23 : d.regs.X23.toBitVec = BitVec.ofNat 64 (136 * n) := s .X23 (by simp [fullKept])
  change BinOp.apply .add .W64 d.regs.X19.toBitVec d.regs.X23.toBitVec = _
  rw [h19, h23, add64, ← off_off, biasBits]
  change _ = (rb m r P + BitVec.ofNat 64 (8 * (17 * n + i - r.zeros))) + _
  rw [← deltaBits hz]
  simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
  ring

variable [Host] {c : Nat} {a : NativeRustcVm.Region}

/-- Execute a gate (accumulating the preceding lane, except at the initial gate). -/
theorem runFullGate (h : StackOk m keccak256WordsLeafStack) {i : Nat} (hi : i ≤ 16)
    {st : MachineState} (s : FullCtx m r P n st.data)
    (hL : LanesAt st.data.dmem m (fullPrefix m r n (i - 1)))
    {b : List Directive} {p : Nat} {T : SState} {z : Sym} {lbl : Label}
    (hplace : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b frameS = some (T, .cond (skipWord (fullIndex i)) lbl))
    (hok : MidOk slots T = true) (hR : Keep T fullKept)
    (hmem0 : i = 0 → T.mem = [])
    (hmem : i ≠ 0 → ∀ w ∈ T.mem, w.r = 0 ∧ 56 + 8 * (i - 1) ≤ w.off ∧ w.off + w.n ≤ 56 + 8 * (i - 1) + 8)
    (hw : i ≠ 0 → ∀ t < 8, findWrite 0 (56 + 8 * (i - 1) + t) T.mem = some (laneValue (i - 1) z, t))
    (hz : i ≠ 0 → z.eval (frameEnv m st.data 352 []) = (word r (k m) (17 * n + (i - 1))).toBitVec)
    {R : MachineState → Prop}
    (cont : ∀ st', PcOk (frameEnv m st.data 352 []) (.cond (skipWord (fullIndex i)) lbl)
        (Host.addrOf (p + b.length)) st' → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n i) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  refine exec_at hplace hrun hf hpc hm fun st' hm' hpc' ↦ ?_
  have hr := regKeep hm hm' (by decide : Keep frameS fullKept) hR
  by_cases h0 : i = 0
  · have hn := hmem0 h0
    have hb' := s.body.frameStep h hf hm' hok (fun w hw ↦ by rw [hn] at hw; cases hw)
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hf hn
    refine cont st' hpc' (s.keep hb' hr (fun o _ ↦ by rw [hd])) ?_
    rw [hd, h0]
    rwa [h0] at hL
  · obtain ⟨hb', hL', hm'⟩ := laneStore h s.body hm' hok (by omega : i - 1 < 17) (hz h0) (hmem h0) (hw h0) hL
    rw [prefixStep, show i - 1 + 1 = i by omega] at hL'
    exact cont st' hpc' (s.keep hb' hr hm') hL'

/-- A check or jump that does not write memory keeps the whole-block state. -/
theorem runFullQuiet (h : StackOk m keccak256WordsLeafStack) {st : MachineState} (s : FullCtx m r P n st.data)
    {b : List Directive} {p : Nat} {T : SState} {x : Exit}
    (hplace : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b frameS = some (T, x)) (hok : MidOk slots T = true) (hR : Keep T fullKept) (hmem : T.mem = [])
    {R : MachineState → Prop}
    (cont : ∀ st', PcOk (frameEnv m st.data 352 []) x (Host.addrOf (p + b.length)) st' →
      FullCtx m r P n st'.data → st'.data.dmem = st.data.dmem →
      (∀ r v, T.reg r = some v → (st'.data.regs.getXReg r).toBitVec = v.eval (frameEnv m st.data 352 [])) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  refine exec_at hplace hrun hf hpc hm fun st' hm' hpc' ↦ ?_
  have hb' := s.body.frameStep h hf hm' hok (fun w hw ↦ by rw [hmem] at hw; cases hw)
  have hr := regKeep hm hm' (by decide : Keep frameS fullKept) hR
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hf hmem
  exact cont st' hpc' (s.keep hb' hr (fun o _ ↦ by rw [hd])) hd hm'.regs

/-- A whole block's biased reader keeps the loop and returns its word in X8. -/
theorem runFullRead (h : StackOk m keccak256WordsLeafStack) (g : Input m a r P)
    {i : Nat} (hz : r.zeros ≤ 17 * n + i) (hi : 17 * n + i < width r)
    {st : MachineState} (s : FullCtx m r P n st.data)
    {b : List Directive} {p : Nat} {T : SState} {x : Exit}
    (hplace : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b (fullReader i) = some (T, x)) (hmem : T.mem = [])
    (hframe : keeps (fullReader i) T = true) (hr : T.reg .X8 = some (le8 0 0))
    (hK : Keep T fullKept) {R : MachineState → Prop}
    (cont : ∀ st', PcOk (Env.ofMachine st.data
        [(off P (rowStart r (k m) + 8 * (17 * n + i - r.zeros)), 8)]) x (Host.addrOf (p + b.length)) st' →
      FullCtx m r P n st'.data → st'.data.dmem = st.data.dmem →
      st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + i)).toBitVec →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  readLaneAt (bias := 64 - 8 * i) h g s.body hz hi hplace hpc hrun hmem hframe hr (fullAddress s.regs hz)
    fun st' hpc' hb' hd hv hk ↦ cont st' hpc'
      (s.keep hb' (fun r hr ↦ hk r (hK r hr)) (fun o _ ↦ by rw [hd])) hd hv

private theorem stepFull (hp : Placed NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code c)
    (h : StackOk m keccak256WordsLeafStack) (g : Input m a r P) (hn : n < nBlocks r)
    (i : Fin 15) {st : MachineState} (s : FullCtx m r P n st.data)
    (hpc : st.pc = Host.addrOf (c + (fullCode i).test.pos))
    (hL : LanesAt st.data.dmem m (fullPrefix m r n (i.val - 1)))
    (hprev : i.val ≠ 0 → st.data.regs.X8.toBitVec = (word r (k m) (17 * n + (i.val - 1))).toBitVec)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + (fullCode i).join.pos) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n i.val) →
      st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + i.val)).toBitVec →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let C := fullCode i
  let I := 17 * n + i.val
  have hc := fullCert i
  obtain ⟨hbT, hbC, hbR, hbZ, lblZ, lblJ⟩ := fullPlaced i
  obtain ⟨hnT, hnC, hnR, hnZ⟩ := fullNonempty i
  obtain ⟨_, row⟩ := g.ra
  have hW : width r ≤ 64 := row.width_le
  have hi := i.isLt
  have hlt : I < width r := by change n < width r / 17 at hn; dsimp [I]; omega
  have hSkip : (skipWord (fullIndex i.val)).eval (frameEnv m st.data 352 []) = decide (I < r.zeros) :=
    fullSkip s.regs hW hn (by omega)
  refine runFullGate h (by omega) s hL (infix_of hbT hnT hp) hpc hc.test hc.testOk hc.testKeep
    hc.testMem0 hc.testMem hc.testStore hprev fun st1 hp1 s1 hL1 ↦ ?_
  by_cases hz : I < r.zeros
  · have hpZ : st1.pc = Host.addrOf (c + C.zero.pos) := by
      simpa only [PcOk, hSkip, hz, decide_true, ↓reduceIte, hp.label lblZ] using hp1
    refine runFullQuiet h s1 (infix_of hbZ hnZ hp) hpZ hc.zero hc.zeroOk hc.zeroKeep hc.zeroMem
      fun st2 hp2 s2 hd hR ↦ ?_
    have hpJ : st2.pc = Host.addrOf (c + C.join.pos) := by
      simpa only [PcOk, Nat.add_assoc, hc.afterZero] using hp2
    have hw : word r (k m) I = 0 := by
      rw [word, ite_eq_left hlt, NativeRustcVm.Transcript.RowsLeaf.leafWord_zero hz]
    refine cont st2 hpJ s2 (by rw [hd]; exact hL1) ?_
    change st2.data.regs.X8.toBitVec = (word r (k m) I).toBitVec
    rw [hw]
    exact hR _ _ hc.zeroWord
  · have hpC : st1.pc = Host.addrOf (c + C.check.pos) := by
      simpa only [PcOk, hSkip, hz, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_assoc, hc.afterTest] using hp1
    have hz' : r.zeros ≤ I := by omega
    have hRange := fullRange s1.regs hW hn (by omega : i.val ≤ 16) hz'
    refine runFullQuiet h s1 (infix_of hbC hnC hp) hpC hc.check hc.checkOk hc.checkKeep hc.checkMem
      fun st2 hp2 s2 hd _ ↦ ?_
    have hpR : st2.pc = Host.addrOf (c + C.read.pos) := by
      simpa only [PcOk, hRange, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, hc.afterCheck] using hp2
    refine runFullRead h g hz' hlt s2 (infix_of hbR hnR hp) hpR hc.read hc.readMem hc.readFrame hc.readWord
      hc.readKeep fun st3 hp3 s3 hd' hv ↦ ?_
    have hpJ : st3.pc = Host.addrOf (c + C.join.pos) := by
      simpa only [PcOk, hp.label lblJ] using hp3
    exact cont st3 hpJ s3 (by rw [hd', hd]; exact hL1) hv

/-- Absorb the first fifteen lanes, leaving lane 14 in X8 at the gate for lane 15. -/
theorem fullLanes (hp : Placed NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code c)
    (h : StackOk m keccak256WordsLeafStack) (g : Input m a r P) (hn : n < nBlocks r)
    (i : Fin 15) {st : MachineState} (s : FullCtx m r P n st.data)
    (hpc : st.pc = Host.addrOf (c + (fullCode i).test.pos))
    (hL : LanesAt st.data.dmem m (fullPrefix m r n (i.val - 1)))
    (hprev : i.val ≠ 0 → st.data.regs.X8.toBitVec = (word r (k m) (17 * n + (i.val - 1))).toBitVec)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.b146Offset) →
      FullCtx m r P n st'.data → LanesAt st'.data.dmem m (fullPrefix m r n 14) →
      st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + 14)).toBitVec → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hi := i.isLt
  refine stepFull hp h g hn i s hpc hL hprev fun st' hp' s' hL' hv ↦ ?_
  by_cases hlt : i.val < 14
  · let j : Fin 15 := ⟨i.val + 1, by omega⟩
    have hpJ : st'.pc = Host.addrOf (c + (fullCode j).test.pos) := by rwa [fullNext i hlt] at hp'
    have he : i.val + 1 - 1 = i.val := by omega
    refine fullLanes hp h g hn j s' hpJ ?_ (fun _ ↦ ?_) cont
    · change LanesAt st'.data.dmem m (fullPrefix m r n (i.val + 1 - 1))
      rwa [he]
    · change st'.data.regs.X8.toBitVec = (word r (k m) (17 * n + (i.val + 1 - 1))).toBitVec
      rwa [he]
  · have he : i = ⟨14, by decide⟩ := Fin.ext (by change i.val = 14; omega)
    subst i
    exact cont st' hp' s' hL' hv
termination_by 15 - i.val
decreasing_by omega

end
end NativeRustcVmArm.Sumcheck.Leaf
