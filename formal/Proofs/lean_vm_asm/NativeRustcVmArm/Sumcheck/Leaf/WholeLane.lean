module

public import NativeRustcVmArm.Sumcheck.Leaf.WholeBase
public import NativeRustcVmArm.Sumcheck.Leaf.WholeExec

/-! Read and accumulate the lanes of a whole rate block. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics NativeRustcVm.Keccak
open NativeRustcVmArm.Sumcheck.RowsLeaf (add64 sub64 lsl3 ofNat_sub ofNat_add ofNat_ult toNat_ofNat_lt)

@[expose] public section

abbrev fullPrefix (m : MachineData) (r : RowsW) (n i : Nat) :=
  lanePrefix (wordBlocks (word r (k m)) n) (word r (k m)) (17 * n) i

end

public section

variable {m : MachineData} {r : RowsW} {P : BitVec 64} {n : Nat}

/-- A block index is below the leaf's words. -/
theorem indexInBlock (hn : n < nBlocks r) {i : Nat} (hi : i < 17) : 17 * n + i < width r := by
  change n < width r / 17 at hn
  omega

private theorem biasBits (i : Nat) : BitVec.ofInt 64 (64 - 8 * (i : Int)) = 64#64 - BitVec.ofNat 64 (8 * i) := by
  symm
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.ofInt_natCast 64 (8 * i), ← BitVec.ofInt_add]
  push_cast
  rw [show (64 - 8 * (i : Int) + 8 * (i : Int)) = 64 by omega]
  rfl

/-- The reader's biased base gives the selected word after the load's displacement. -/
theorem fullAddress [Labels] {d : MachineData} (s : FullRegs m r P n d) (regions : List (BitVec 64 × Nat))
    (i : Nat) :
    fullAddr.eval (Env.ofMachine d regions) =
      off P (rowStart r (k m) + 8 * (17 * n + i)) + BitVec.ofInt 64 (64 - 8 * i) := by
  have h28 : d.regs.X28.toBitVec = rb m r P + 64#64 := s .X28 (by simp [fullKept])
  have h23 : d.regs.X23.toBitVec = BitVec.ofNat 64 (136 * n) := s .X23 (by simp [fullKept])
  change BinOp.apply .add .W64 d.regs.X28.toBitVec d.regs.X23.toBitVec = _
  rw [h28, h23, add64, ← off_off, biasBits, show 8 * (17 * n + i) = 136 * n + 8 * i by omega]
  change (rb m r P + 64#64) + BitVec.ofNat 64 (136 * n) =
    rb m r P + BitVec.ofNat 64 (136 * n + 8 * i) + (64#64 - BitVec.ofNat 64 (8 * i))
  rw [BitVec.ofNat_add]
  ring

/-- A whole block's offsets are inside the leaf. -/
theorem fullRange [Labels] {d : MachineData} (s : FullRegs m r P n d) (hW : width r ≤ 64)
    (hn : n < nBlocks r) {i : Nat} (hi : i < 17) :
    (skipOffset (fullOffset i)).eval (frameEnv m d 336 []) = false := by
  have hlt := indexInBlock hn hi
  have h23 : d.regs.X23.toBitVec = BitVec.ofNat 64 (136 * n) := s .X23 (by simp [fullKept])
  have hOff : (fullOffset i).eval (frameEnv m d 336 []) = BitVec.ofNat 64 (8 * (17 * n + i)) := by
    by_cases h0 : i = 0
    · simp only [fullOffset, h0, ↓reduceIte]
      change d.regs.X23.toBitVec = _
      rw [h23]
      congr 1
      omega
    · simp only [fullOffset, h0, ↓reduceIte]
      change BinOp.apply .add .W64 d.regs.X23.toBitVec (BitVec.ofNat 64 (8 * i)) = _
      rw [h23, add64, ← BitVec.ofNat_add]
      congr 1
      omega
  have h25 : (frameEnv m d 336 []).regs .X25 = BitVec.ofNat 64 (8 * width r) := s .X25 (by simp [fullKept])
  rw [skipOffset_eval (by omega) (by omega) hOff h25, decide_eq_false (by omega)]

/-- The test of the word after lane `i`. -/
theorem fullNextIn [Labels] {d : MachineData} {regions : List (BitVec 64 × Nat)} (s : FullRegs m r P n d)
    (hW : width r ≤ 64) (hn : n < nBlocks r) (i : Fin 16) :
    (SBool.cmp .ult .W64 (fullIndex i.val) (.reg .X21)).eval (Env.ofMachine d regions) = true := by
  have hi := i.isLt
  have hlt := indexInBlock hn (i := i.val + 1) (by omega)
  have h29 : d.regs.X29.toBitVec = BitVec.ofNat 64 (17 * n + 16) := s .X29 (by simp [fullKept])
  have h21 : d.regs.X21.toBitVec = BitVec.ofNat 64 (width r) := s .X21 (by simp [fullKept])
  have hIdx : (fullIndex i.val).eval (Env.ofMachine d regions) = BitVec.ofNat 64 (17 * n + (i.val + 1)) := by
    by_cases h15 : i.val = 15
    · simp only [fullIndex, h15, ↓reduceIte]
      exact h29
    · simp only [fullIndex, h15, ↓reduceIte]
      change BinOp.apply .sub .W64 d.regs.X29.toBitVec (BitVec.ofNat 64 (15 - i.val)) = _
      rw [h29, sub64, ofNat_sub (by omega) (by omega)]
      congr 1
      omega
  change CmpOp.apply .ult .W64 ((fullIndex i.val).eval (Env.ofMachine d regions)) d.regs.X21.toBitVec = _
  rw [hIdx, h21]
  simp only [CmpOp.apply, low_W64]
  rw [ofNat_ult (by omega) (by omega), decide_eq_true hlt]

variable [Host] {c : Nat} {a : NativeRustcVm.Region}

/-- A block that does not write memory keeps the whole-block state. -/
theorem runFullQuiet (h : StackOk m keccak256WordsLeafStack) {st : MachineState} (s : FullCtx m r P n st.data)
    {b : List Directive} {p : Nat} {T : SState} {x : Exit}
    (hplace : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b frameS = some (T, x)) (hok : MidOk slots T = true) (hR : Keep T fullKept) (hmem : T.mem = [])
    {R : MachineState → Prop}
    (cont : ∀ st', PcOk (frameEnv m st.data 336 []) x (Host.addrOf (p + b.length)) st' →
      FullCtx m r P n st'.data → st'.data.dmem = st.data.dmem →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hf := frameWF h s.body
  have hm := frameMatch h s.body
  refine exec_at hplace hrun hf hpc hm fun st' hm' hpc' ↦ ?_
  have hb' := s.body.frameStep h hf hm' hok (fun w hw ↦ by rw [hmem] at hw; cases hw)
  have hr := regKeep hm hm' (by decide : Keep frameS fullKept) hR
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hf hmem
  exact cont st' hpc' (s.keep hb' hr (fun o _ ↦ by rw [hd])) hd

private theorem stepFull (hp : Placed NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code c)
    (h : StackOk m keccak256WordsLeafStack) (g : Input m a r P) (hn : n < nBlocks r)
    (i : Fin 16) {st : MachineState} (s : FullCtx m r P n st.data)
    (hpc : st.pc = Host.addrOf (c + (fullCheck i.castSucc).pos))
    (hL : LanesAt st.data.dmem m (fullPrefix m r n i.val)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + (fullCheck (next i)).pos) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n (i.val + 1)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := fullCert i
  obtain ⟨hbC, hbR, hbJ⟩ := fullPlaced i
  obtain ⟨hnC, hnR, hnJ⟩ := fullNonempty i
  have hW : width r ≤ 64 := g.width
  have hi := i.isLt
  have hlt : 17 * n + i.val < width r := indexInBlock hn (by omega)
  have hRange := fullRange s.regs hW hn (by omega : i.val < 17)
  refine runFullQuiet h s (infix_of hbC hnC hp) hpc hc.check hc.checkOk hc.checkKeep hc.checkMem
    fun st1 hp1 s1 hd1 ↦ ?_
  have hpR : st1.pc = Host.addrOf (c + (fullRead i).pos) := by
    simpa only [PcOk, hRange, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, hc.afterCheck] using hp1
  refine readStore h g s1.body hlt (by omega : i.val < 17) (infix_of hbR hnR hp) hpR hc.read hc.readOk
    hc.readWrites hc.readStore (fullAddress s1.regs _ i.val) (by rw [hd1]; exact hL)
    fun st2 hp2 hb2 hL2 hlow hr2 ↦ ?_
  rw [prefixStep] at hL2
  have hR2 : ∀ x ∈ fullKept, st2.data.regs.getXReg x = st1.data.regs.getXReg x := fun x hx ↦
    UInt64.toBitVec_inj.mp (hr2 x (.reg x) (hc.readKeep x hx))
  have s2 := s1.keep hb2 hR2 hlow
  have hN := fullNextIn (regions := [(fb m, 336), (off P (rowStart r (k m) + 8 * (17 * n + i.val)), 8)])
    s1.regs hW hn i
  by_cases h0 : i.val = 0
  · refine cont st2 ?_ s2 hL2
    unfold fullReadExit at hp2
    rw [ite_eq_left h0] at hp2
    rw [h0] at hN hp2
    change st2.pc = if _ then _ else _ at hp2
    exact (hp2.trans (ite_eq_left hN)).trans (hp.label (fullCheckAt i))
  · have hn1 : (SBool.cmp .ult .W64 (fullIndex i.val) (.reg .X21)).not.eval
        (frameEnv m st1.data 336 [(off P (rowStart r (k m) + 8 * (17 * n + i.val)), 8)]) = false := by
      change (!SBool.eval (Env.ofMachine st1.data [(fb m, 336), (off P (rowStart r (k m) + 8 * (17 * n + i.val)), 8)])
        (SBool.cmp .ult .W64 (fullIndex i.val) (.reg .X21))) = false
      rw [hN]
      rfl
    have hpJ : st2.pc = Host.addrOf (c + (fullJump i).pos) := by
      simpa only [fullReadExit, h0, ↓reduceIte, PcOk, hn1, Bool.false_eq_true, Nat.add_assoc,
        hc.afterRead h0] using hp2
    refine runFullQuiet h s2 (infix_of hbJ hnJ hp) hpJ (hc.jump h0) (hc.jumpOk h0) (hc.jumpKeep h0)
      (hc.jumpMem h0) fun st3 hp3 s3 hd3 ↦ ?_
    refine cont st3 ?_ s3 (by rw [hd3]; exact hL2)
    simpa only [PcOk, hp.label (fullCheckAt i)] using hp3

/-- Absorb the first sixteen lanes. -/
theorem fullLanes (hp : Placed NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code c)
    (h : StackOk m keccak256WordsLeafStack) (g : Input m a r P) (hn : n < nBlocks r)
    (i : Fin 17) {st : MachineState} (s : FullCtx m r P n st.data)
    (hpc : st.pc = Host.addrOf (c + (fullCheck i).pos))
    (hL : LanesAt st.data.dmem m (fullPrefix m r n i.val)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + (fullCheck 16).pos) → FullCtx m r P n st'.data →
      LanesAt st'.data.dmem m (fullPrefix m r n 16) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hi := i.isLt
  by_cases hlt : i.val < 16
  · refine stepFull hp h g hn ⟨i.val, hlt⟩ s (by simpa only [Fin.castSucc_mk, Fin.eta] using hpc) hL
      fun st' hp' s' hL' ↦ ?_
    exact fullLanes hp h g hn ⟨i.val + 1, by omega⟩ s' hp' hL' cont
  · have he : i = 16 := Fin.ext (by change i.val = 16; omega)
    subst i
    exact cont st hpc s hL
termination_by 17 - i.val
decreasing_by omega

end
end NativeRustcVmArm.Sumcheck.Leaf
