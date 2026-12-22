module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Args
public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public meta import Bridge.NativeRustcVmArm.Code.Vm.KeccakOpen

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region EWAt WordAt)
open NativeRustcVm.KeccakGkr (off claimBytes)

set_option linter.concreteInstances false

@[expose] public section

def frameS : SState := init [(F, true)] (.ptr 0 0)
def claimS : SState := init [(F, true), (claimBytes, false)] (.ptr 0 0) [] [] [] [(.load 0 136 8, 1, 0)]
def readyRegs : List XReg := [.X19, .X23, .X25]

end

set_option Elab.async false

sym_block run_b37 := exec b37 claimS
sym_block run_b38 := exec b38 frameS
sym_block run_b39 := exec b39 frameS
sym_block run_b40 := exec b40 frameS
sym_block run_b41 := exec b41 frameS
sym_block run_b42 := exec b42 frameS
sym_block run_b43 := exec b43 frameS
sym_block run_b44 := exec b44 frameS
sym_block run_b45 := exec b45 frameS
sym_block run_b46 := exec b46 frameS

public section

abbrev MulSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev DotSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost
abbrev EqSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost
abbrev MleSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
  MleOfMultilinearEvalPre MleOfMultilinearEvalPost

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m orig : MachineData} {gamma value : EW} {k : Nat} {R : MachineState → Prop}

/-- The arithmetic call sites have the same frame and do not write memory. -/
theorem match_frame (hS : StackOk m N) {st : MachineData} (hb : Body m st) :
    (frameEnv m st F).WF ∧ Match (frameEnv m st F) frameS st := by
  have hw := frameReadable hS hb
  exact ⟨wf_one hw.1 hw.2,
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS frame_le rfl, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial⟩

omit [Host] in
theorem readyMove {st st' : MachineData} (h : Ready m gamma value st)
    (hm : st'.dmem = st.dmem) (hr : ∀ r ∈ readyRegs, st'.regs.getXReg r = st.regs.getXReg r) :
    Ready m gamma value st' := by
  refine ⟨(congrArg UInt64.toBitVec (hr .X19 (by simp [readyRegs]))).trans h.x19,
    (congrArg UInt64.toBitVec (hr .X23 (by simp [readyRegs]))).trans h.x23,
    (congrArg UInt64.toBitVec (hr .X25 (by simp [readyRegs]))).trans h.x25,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]; exact h.w8
  · rw [hm]; exact h.w16
  · rw [hm]; exact h.w24
  · rw [hm]; exact h.w32
  · rw [hm]; exact h.w40
  · rw [hm]; exact h.w48
  · rw [hm]; exact h.w96
  · rw [hm]; exact h.w128
  · rw [hm]; exact h.w136
  · rw [hm]; exact h.gammaAt

theorem glue {b : List Directive} {i : Nat} {A B : SState} {x : Exit} {st : MachineState}
    {rs : List (BitVec 64 × Nat)}
    (hp : Placed code k) (hin : b.IsInfixAt code i) (hne : b ≠ [])
    (execB : exec b A = some (B, x)) (hpc : st.pc = Host.addrOf (k + i))
    (hs : State m orig gamma value st.data)
    (hwf : (Env.ofMachine st.data ((fbA m, F) :: rs)).WF)
    (hm : Match (Env.ofMachine st.data ((fbA m, F) :: rs)) A st.data)
    (hk : keepsAll A B readyRegs = true)
    (cont : ∀ z, Match (Env.ofMachine st.data ((fbA m, F) :: rs)) B z.data →
      PcOk (Env.ofMachine st.data ((fbA m, F) :: rs)) x (Host.addrOf (k + i + b.length)) z →
      State m orig gamma value z.data → z.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  refine exec_at (hin.trans hp.1 hne) execB hwf hpc hm fun z hm' hz ↦ ?_
  have he := hk
  simp only [keepsAll, Bool.and_eq_true, List.isEmpty_iff] at he
  have hd : z.data.dmem = st.data.dmem := hm'.dmem_eq hwf he.2
  exact cont z hm' hz ⟨hs.body.of_block hm hm' hwf rfl
    (fun r hr hn ↦ absurd (all_slots r hr hn) List.not_mem_nil) hk,
    readyMove hs.ready hd (regs_eq_of hm hm' readyRegs he.1.1), hd.symm ▸ hs.same, hd.symm ▸ hs.kept⟩ hd

theorem loaded {st st' : MachineData} {rs : List (BitVec 64 × Nat)} {B : SState}
    {r : XReg} {o : Nat} {v : UInt64}
    (hm : Match (Env.ofMachine st ((fbA m, F) :: rs)) B st') (hr : B.reg r = some (.load 0 o 8))
    (hv : WordAt st.dmem (loc m o) v) : st'.regs.getXReg r = v :=
  UInt64.toBitVec_inj.mp ((hm.regs r _ hr).trans (Sumcheck.load_word hv))

theorem pointReg {st st' : MachineData} {rs : List (BitVec 64 × Nat)} {B : SState}
    (hm : Match (Env.ofMachine st ((fbA m, F) :: rs)) B st') {r : XReg} {o : Nat}
    (hr : B.reg r = some (.ptr 0 o)) : (st'.regs.getXReg r).toBitVec = loc m o := hm.regs r _ hr

/-- The frame after a leaf call, including the exact result slot and which other locals it kept. -/
theorem leaf {env : Env} {st : MachineState} {next : Int64} {l : Label} {n o : Nat} {v : EW}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : KeccakOpenPre a s inst first claim iw m) (hs : State m orig gamma value st.data)
    (hle : F + n ≤ N) (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328)
    (hpc : PcOk env (.call l) next st) (spec : Spec (Kraken.Labels.label! l) P Q) (hpre : P st.data)
    (hres : ∀ z, Q st.data z → EWAt z.dmem (loc m o) v ∧
      SameOutside st.data.dmem z.dmem (Clobber m st.data n o) ∧ Saved st.data z)
    (cont : ∀ z, z.pc = next → State m orig gamma value z.data → EWAt z.data.dmem (loc m o) v →
      SameOutside st.data.dmem z.data.dmem (Clobber m st.data n o) → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  refine call_then hpc spec hpre fun z hz hq ↦ ?_
  obtain ⟨hv, hsame, hsv⟩ := hres z.data hq
  exact cont z hz (hs.call h.1 (wsOff h) hle hlo hhi hsame hsv) hv hsame

theorem mul {env : Env} {st : MachineState} {next : Int64} {o p q : Nat} {x y : EW}
    (h : KeccakOpenPre a s inst first claim iw m) (spec : MulSpec) (hs : State m orig gamma value st.data)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next st)
    (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328) (hp : p + 24 ≤ F) (hq : q + 24 ≤ F)
    (ho : st.data.regs.X0.toBitVec = loc m o) (h1 : st.data.regs.X1.toBitVec = loc m p)
    (h2 : st.data.regs.X2.toBitVec = loc m q)
    (hx : EWAt st.data.dmem (loc m p) x) (hy : EWAt st.data.dmem (loc m q) y)
    (cont : ∀ z, z.pc = next → State m orig gamma value z.data → EWAt z.data.dmem (loc m o) (x * y) →
      SameOutside st.data.dmem z.data.dmem (Clobber m st.data ewMulStack o) → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  have hle : F + ewMulStack ≤ N := by decide
  have hpre : EWMulPre st.data := by
    refine ⟨hs.body.stackOk h.1 rfl hle, ?_⟩
    rw [ho, h1, h2]
    obtain ⟨h0, h0'⟩ := frameArg h.1 hs.body hle (Nat.le_trans hhi (by decide : 328 ≤ F))
    obtain ⟨h1, h1'⟩ := frameArg h.1 hs.body hle hp
    obtain ⟨h2, h2'⟩ := frameArg h.1 hs.body hle hq
    exact ⟨h0, h0', h1, h1', h2, h2'⟩
  refine leaf h hs hle hlo hhi hpc spec hpre (fun _ hz ↦ ?_) cont
  exact ⟨by rw [← ho]; exact hz.1 x y (h1 ▸ hx) (h2 ▸ hy),
    show Changes st.data _ ewMulStack (loc m o) 24 from ho ▸ hz.2.1, hz.2.2⟩

/-- `dot` and `eq_eval` share the cubic indirect-result and two-slice ABI. -/
theorem eval₂ {env : Env} {st : MachineState} {next : Int64} {l : Label} {n o : Nat}
    {f : Array EW → Array EW → EW} {b c : BitVec 64} {xs ys : Array EW}
    (h : KeccakOpenPre a s inst first claim iw m) (hle : F + n ≤ N)
    (spec : Spec (Kraken.Labels.label! l)
      (fun z ↦ StackOk z n ∧ SliceOk z z.regs.X1 z.regs.X2 n ∧ SliceOk z z.regs.X3 z.regs.X4 n ∧
        Readable z z.regs.X0.toBitVec 24 ∧ OffStack z z.regs.X0.toBitVec 24 n)
      (fun z z' ↦ EWAt z'.dmem z.regs.X0.toBitVec (f (slice z z.regs.X1 z.regs.X2) (slice z z.regs.X3 z.regs.X4)) ∧
        Changes z z' n z.regs.X0.toBitVec 24 ∧ Saved z z'))
    (hs : State m orig gamma value st.data) (hpc : PcOk env (.call l) next st)
    (sx : Source m orig b xs) (sy : Source m orig c ys) (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328)
    (ho : st.data.regs.X0.toBitVec = loc m o) (h1 : st.data.regs.X1.toBitVec = b) (h2 : st.data.regs.X2.toNat = xs.size)
    (h3 : st.data.regs.X3.toBitVec = c) (h4 : st.data.regs.X4.toNat = ys.size)
    (cont : ∀ z, z.pc = next → State m orig gamma value z.data → EWAt z.data.dmem (loc m o) (f xs ys) →
      SameOutside st.data.dmem z.data.dmem (Clobber m st.data n o) → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hx, ex⟩ := sx.args h.1 hs hle h1 h2
  obtain ⟨hy, ey⟩ := sy.args h.1 hs hle h3 h4
  have hf := frameArg h.1 hs.body hle (Nat.le_trans hhi (by decide : 328 ≤ F))
  refine leaf h hs hle hlo hhi hpc spec ⟨hs.body.stackOk h.1 rfl hle, hx, hy, ho ▸ hf.1, ho ▸ hf.2⟩
    (fun _ hz ↦ ?_) cont
  exact ⟨by simpa only [ho, ex, ey] using hz.1,
    show Changes st.data _ n (loc m o) 24 from ho ▸ hz.2.1, hz.2.2⟩

/-- `dot`: `eval₂`'s ABI, both slices nonempty. -/
theorem evalDot {env : Env} {st : MachineState} {next : Int64} {o : Nat} {b c : BitVec 64}
    {xs ys : Array EW} (h : KeccakOpenPre a s inst first claim iw m) (hle : F + dotStack ≤ N)
    (spec : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hs : State m orig gamma value st.data)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.Dot.entryLabel) next st)
    (sx : Source m orig b xs) (sy : Source m orig c ys) (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328)
    (hxs : 0 < xs.size) (hys : 0 < ys.size)
    (ho : st.data.regs.X0.toBitVec = loc m o) (h1 : st.data.regs.X1.toBitVec = b) (h2 : st.data.regs.X2.toNat = xs.size)
    (h3 : st.data.regs.X3.toBitVec = c) (h4 : st.data.regs.X4.toNat = ys.size)
    (cont : ∀ z, z.pc = next → State m orig gamma value z.data → EWAt z.data.dmem (loc m o) (dot xs ys) →
      SameOutside st.data.dmem z.data.dmem (Clobber m st.data dotStack o) → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hx, ex⟩ := sx.args h.1 hs hle h1 h2
  obtain ⟨hy, ey⟩ := sy.args h.1 hs hle h3 h4
  have hf := frameArg h.1 hs.body hle (Nat.le_trans hhi (by decide : 328 ≤ F))
  refine leaf h hs hle hlo hhi hpc spec ⟨hs.body.stackOk h.1 rfl hle, hx, hy, ho ▸ hf.1, ho ▸ hf.2,
    by rw [h2, h4]; omega⟩ (fun _ hz ↦ ?_) cont
  exact ⟨by simpa only [ho, ex, ey] using hz.1,
    show Changes st.data _ dotStack (loc m o) 24 from ho ▸ hz.2.1, hz.2.2⟩

/-- The specialized MLE uses the same indirect output, preceded by its entry count in X1. -/
theorem mle {env : Env} {st : MachineState} {next : Int64} {b c : BitVec 64} {xs ys : Array EW}
    (h : KeccakOpenPre a s inst first claim iw m) (spec : MleSpec) (hs : State m orig gamma value st.data)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) next st)
    (sx : Source m orig b xs) (sy : Source m orig c ys) (hlen : ys.size ≤ 5)
    (ho : st.data.regs.X0.toBitVec = loc m 304) (h1 : st.data.regs.X1 = st.data.regs.X3)
    (h2 : st.data.regs.X2.toBitVec = b) (h3 : st.data.regs.X3.toNat = xs.size)
    (h4 : st.data.regs.X4.toBitVec = c) (h5 : st.data.regs.X5.toNat = ys.size)
    (cont : ∀ z, z.pc = next → State m orig gamma value z.data → EWAt z.data.dmem (loc m 304) (multilinearEval xs ys) →
      Eventually (step1 Host.exe) R z) : Eventually (step1 Host.exe) R st := by
  have hle : F + mleStack ≤ N := by decide
  obtain ⟨hx, ex⟩ := sx.args h.1 hs hle h2 h3
  obtain ⟨hy, ey⟩ := sy.args h.1 hs hle h4 h5
  have hf := frameArg h.1 hs.body hle (by decide : 304 + 24 ≤ F)
  have hpre : MleOfMultilinearEvalPre st.data := by
    refine ⟨hs.body.stackOk h.1 rfl hle, h1, h5 ▸ hlen, hx, hy, ?_⟩
    rw [ho, h2, h3, h4, h5]
    exact ⟨hf.1, hf.2, sx.frameApart h.1 (by decide), sy.frameApart h.1 (by decide)⟩
  refine leaf h hs hle (by decide) (by decide) hpc spec hpre (fun _ hz ↦ ?_)
    (fun z hz hs' hv _ ↦ cont z hz hs' hv)
  exact ⟨by simpa only [ho, ex, ey] using hz.1,
    show Changes st.data _ mleStack (loc m 304) 24 from ho ▸ hz.2.1, hz.2.2⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
