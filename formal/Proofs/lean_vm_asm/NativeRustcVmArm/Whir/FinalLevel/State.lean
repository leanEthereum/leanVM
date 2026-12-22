module

public import NativeRustcVmArm.Whir.FinalLevel.Frame
public import NativeRustcVmArm.Whir.WhirLevels.Calls

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVmArm.Transcript (known_ptr load_ofMachine eval_ptr)

public section

/-- Registers that identify the final level before its sumcheck. -/
structure Base (m0 st : MachineData) : Prop where
  fr : FFr m0 st
  x19 : st.regs.X19 = m0.regs.X5
  x20 : st.regs.X20.toNat = 2 ^ mu m0
  x21 : st.regs.X21 = m0.regs.X7
  x22 : st.regs.X22 = m0.regs.X6
  x23 : st.regs.X23 = m0.regs.X1
  x24 : st.regs.X24 = m0.regs.X0

@[expose] def baseRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24]

theorem Base.saved {m0 st st' : MachineData} (h : Base m0 st) (hf : FFr m0 st')
    (hk : ∀ r ∈ baseRegs, st'.regs.getXReg r = st.regs.getXReg r) : Base m0 st' :=
  ⟨hf, (hk .X19 (by simp [baseRegs])).trans h.x19,
    (congrArg UInt64.toNat (hk .X20 (by simp [baseRegs]))).trans h.x20,
    (hk .X21 (by simp [baseRegs])).trans h.x21, (hk .X22 (by simp [baseRegs])).trans h.x22,
    (hk .X23 (by simp [baseRegs])).trans h.x23, (hk .X24 (by simp [baseRegs])).trans h.x24⟩

structure Live (m0 st : MachineData) (folded : Array EW) : Prop extends Base m0 st where
  size : folded.size = 2 ^ mu m0
  fold : NativeRustcVm.EWsAt st.dmem (loc m0 32) folded.toList

theorem Live.saved {m0 st st' : MachineData} {folded : Array EW}
    (h : Live m0 st folded) (hf : FFr m0 st')
    (hk : ∀ r ∈ baseRegs, st'.regs.getXReg r = st.regs.getXReg r)
    (hs : NativeRustcVm.Layout.Same st.dmem st'.dmem (loc m0 32) 768)
    (hle : 2 ^ mu m0 ≤ 32) : Live m0 st' folded :=
  ⟨h.toBase.saved hf hk, h.size, NativeRustcVm.Layout.BytesAt.of_same h.fold hs (by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.size]; omega)⟩

/-- The registers a block keeps, from its literal state. -/
theorem kept_of {S : SState} {rs : List XReg} (h : keptRegs S rs = true) :
    ∀ r ∈ rs, S.reg r = some (.reg r) := by
  simp only [keptRegs, List.all_eq_true, beq_iff_eq] at h
  exact h

/-- Callee-saved registers kept keep `baseRegs`. -/
theorem base_cs {st st' : MachineData}
    (hcs : ∀ r, calleeSaved r = true → st'.regs.getXReg r = st.regs.getXReg r) :
    ∀ r ∈ baseRegs, st'.regs.getXReg r = st.regs.getXReg r :=
  fun r hr ↦ hcs r ((by decide : ∀ r ∈ baseRegs, calleeSaved r = true) r hr)

theorem ev_add [Labels] (m : MachineData) (rs : List (BitVec 64 × Nat)) (r : XReg) (n : Nat) :
    (Sym.bin .add .W64 (.reg r) (.lit n)).eval (Env.ofMachine m rs) =
      (m.regs.getXReg r).toBitVec + BitVec.ofNat 64 n := by
  sym_simp; rfl

theorem ev_add2 [Labels] (m : MachineData) (rs : List (BitVec 64 × Nat)) (r r' : XReg) :
    (Sym.bin .add .W64 (.reg r) (.reg r')).eval (Env.ofMachine m rs) =
      (m.regs.getXReg r).toBitVec + (m.regs.getXReg r').toBitVec := by
  sym_simp; rfl

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData}

namespace Ctx

variable (c : Ctx a s0 level ba b w m0)
include c

/-- The frame's environment with an input region `(x, n)`. -/
theorem wf1 {st : MachineData} (hf : FFr m0 st) {x : BitVec 64} {n : Nat}
    (hx : WhirIn m0 x n finalLevelStack) : (fenv m0 st [(x, n)]).WF :=
  c.fwf1 hf hx.1.1 hx.1.2 hx.2

/-- The frame's state with an input region `(x, n)` at register `r`. -/
theorem match1 {st : MachineData} (hf : FFr m0 st) {x : BitVec 64} {n : Nat} {r : XReg}
    (hr : (st.regs.getXReg r).toBitVec = x) :
    Match (fenv m0 st [(x, n)]) (init [(frameBytes, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 0)]) st :=
  match_ofMachine ⟨rfl, fun _ ↦ c.aligned, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [hf.sp]; simp [Sym.eval]) ⟨known_ptr (i := 1) rfl hr, trivial⟩ trivial trivial trivial

/-- The sealed parts of the workspace: the old claim and glued-claim slots. -/
theorem same_p {st : MachineData} (hf : FFr m0 st) {o n : Nat}
    (hon : o + n ≤ queriesOff) (hal : o + n ≤ alphasOff ∨ gluedOff ≤ o) :
    NativeRustcVm.Layout.Same m0.dmem st.dmem (off (pA m0) o) n := by
  have hw : o + n ≤ whirBytes := hon.trans (by native_decide)
  have hin := WhirLevels.whirIn_sub c.pIn hw
  have hn := c.pnw
  have hsub {i : Nat} (hi : i < whirBytes) : (off (pA m0) i).toNat = (pA m0).toNat + i := by
    unfold NoWrap at hn
    exact toNat_off (by omega)
  have hpos := hsub (i := o) (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hon) (by native_decide))
  have halpos := hsub (i := alphasOff) (by native_decide)
  have hqpos := hsub (i := queriesOff) (by native_decide)
  refine NativeRustcVm.Layout.Same.of_sameOutside hf.same fun j hj hq ↦ ?_
  rcases hq with hq | (hq | hq) | hq
  · exact NativeRustcVm.Apart.not_inRange_add hin.2 hin.1.2 (base_noWrap c.hN) hj hq
  · refine NativeRustcVm.Apart.not_inRange_add ?_ hin.1.2 c.qnw hj hq
    unfold NativeRustcVm.Apart
    change (off (pA m0) o).toNat + n ≤ (off (pA m0) queriesOff).toNat ∨ _
    rw [hpos, hqpos]; omega
  · refine NativeRustcVm.Apart.not_inRange_add ?_ hin.1.2 c.anw hj hq
    unfold NativeRustcVm.Apart
    change (off (pA m0) o).toNat + n ≤ (off (pA m0) alphasOff).toNat ∨
      (off (pA m0) alphasOff).toNat + alphaBytes ≤ (off (pA m0) o).toNat
    rw [hpos, halpos]
    unfold alphaBytes alphasOff gluedOff at *
    omega
  · exact NativeRustcVm.Apart.not_inRange_add (WhirLevels.apart_sub c.pout.1.2.2.1 c.pnw hw)
      hin.1.2 c.tnw hj hq

theorem claim_at {st : MachineData} (hf : FFr m0 st) : NativeRustcVm.EWAt st.dmem (pA m0) w.claim :=
  NativeRustcVm.Layout.BytesAt.of_same c.wa.claim
    (by simpa only [off_zero] using c.same_p hf (o := 0) (n := 24) (by native_decide) (by native_decide))
    (by rw [NativeRustcVm.length_ewBytes])

theorem glued_len {st : MachineData} (hf : FFr m0 st) :
    NativeRustcVm.WordAt st.dmem (off (pA m0) gluedOff) w.glued.size.toUInt64 :=
  NativeRustcVm.Layout.BytesAt.of_same c.wa.glued_len
    (c.same_p hf (n := 8) (by native_decide) (Or.inr le_rfl)) (by rw [NativeRustcVm.length_wordBytes])

theorem glued_at {st : MachineData} (hf : FFr m0 st) (i : Nat) (hi : i < w.glued.size) :
    GluedAt st.dmem (off (pA m0) (gluedOff + 8 + gluedBytes * i)) w.glued[i] := by
  have hcap := c.wa.glued_le
  unfold gluedCap at hcap
  have hs := c.same_p hf (o := gluedOff + 8 + gluedBytes * i) (n := gluedBytes)
    (by unfold gluedOff gluedBytes queriesOff; omega) (Or.inr (by omega))
  exact gluedAt_of_agree (fun j hj _ ↦ hs j hj) (c.wa.glued i hi)

end Ctx

end

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData} {k : Nat}

/-- **A block of the frame alone** writing nothing. -/
theorem Ctx.fblock (c : Ctx a s0 level ba b w m0) (hp : Placed code k)
    {ds : List Directive} {j : Nat} (hk : ds.IsInfixAt code j) (hne : ds ≠ []) {S' : SState}
    {x : Exit} (hx : exec ds fS = some (S', x)) (hmem : S'.mem = []) (hsp : S'.sp = .ptr 0 0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hf : FFr m0 st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', Match (fenv m0 st.data []) S' st'.data →
      PcOk (fenv m0 st.data []) x (Host.addrOf (k + j + ds.length)) st' → FFr m0 st'.data →
      st'.data.dmem = st.data.dmem →
      (∀ r, S'.reg r = some (.reg r) → st'.data.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := c.fwf hf
  have hm := c.fmatch hf
  exact exec_at (inf hp hk hne) hx hwf hpc hm fun st' hm' hpc' ↦
    cont st' hm' hpc' (Fr.ofBlock hf hm hm' hwf rfl hmem (by rw [hsp]; rfl)
      (fun _ h ↦ by cases h)) (hm'.dmem_eq hwf hmem) fun r h ↦ reg_of hm' h rfl

end

end

end NativeRustcVmArm.Whir.FinalLevel
