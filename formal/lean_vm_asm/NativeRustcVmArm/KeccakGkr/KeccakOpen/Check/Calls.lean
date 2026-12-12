module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Args

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVm (Region)

@[expose] public section

abbrev Pair (m : MachineData) (lo hi : XReg) : EW :=
  ⟨m.regs.getXReg lo, m.regs.getXReg hi⟩

end

public section

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 orig : MachineData} {k : Nat} {R : MachineState → Prop}

/-- Read-only glue at the opening's call sites. -/
theorem block {b : List Directive} {i : Nat} {env : Env} {A B : SState} {x : Exit} {st : MachineState}
    (hp : Placed NativeRustcVmArm.Vm.KeccakOpen.code k) (hin : b.IsInfixAt NativeRustcVmArm.Vm.KeccakOpen.code i)
    (hne : b ≠ []) (execB : exec b A = some (B, x)) (hpc : st.pc = Host.addrOf (k + i))
    (hb : Body m0 st.data) (hs : Stable m0 orig st.data) (hwf : env.WF) (hm : Match env A st.data)
    (hd : st.data.dmem = env.mem0) (hk : keepsAll A B [] = true) (hmem : B.mem = [])
    (cont : ∀ z, Match env B z.data → PcOk env x (Host.addrOf (k + i + b.length)) z →
      Body m0 z.data → Stable m0 orig z.data → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  refine exec_at (hin.trans hp.1 hne) execB hwf hpc hm fun z hm' hpc' ↦ ?_
  have he := (hm'.dmem_eq hwf hmem).trans hd.symm
  exact cont z hm' hpc' (hb.of_block hm hm' hwf hd all_slots hk)
    ⟨by rw [he]; exact hs.same, by rw [he]; exact hs.kept⟩

abbrev MulSpec := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev DotSpec := Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost
abbrev EqSpec := Spec (Labels.label NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost
abbrev MleSpec := Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
  MleOfMultilinearEvalPre MleOfMultilinearEvalPost

/-- Multiplication, preserving the original check's inputs. -/
theorem mul {env : Env} {st : MachineState} {next : Int64} {x y : EW}
    (h : KeccakOpenPre a s inst first claim iw m0) (spec : MulSpec)
    (hb : Body m0 st.data) (hs : Stable m0 orig st.data)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next st)
    (hx : ewRet st.data = x) (hy : Pair st.data .X2 .X3 = y)
    (cont : ∀ z, z.pc = next → Body m0 z.data → Stable m0 orig z.data → ewRet z.data = x * y →
      Saved st.data z.data → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  have hle : 272 + ewMulStack ≤ keccakOpenStack := by decide
  refine leaf h hle hb hs hpc spec (hb.stackOk h.1 rfl hle) (fun _ hz ↦ ⟨hz.2.2.1, hz.2.2.2⟩)
    fun z hz hb' hs' hq hsv ↦ cont z hz hb' hs' ?_ hsv
  rw [ewRet, hq.1, hq.2.1]
  change ewRet st.data * Pair st.data .X2 .X3 = x * y
  rw [hx, hy]

/-- Two-slice arithmetic whose callee writes only below SP. -/
theorem eval₂ {env : Env} {st : MachineState} {next : Int64} {l : Label} {n : Nat}
    {f : Array EW → Array EW → EW} {b c : BitVec 64} {xs ys : Array EW}
    (h : KeccakOpenPre a s inst first claim iw m0) (hle : 272 + n ≤ keccakOpenStack)
    (spec : Spec (Labels.label l)
      (fun m ↦ StackOk m n ∧ SliceOk m m.regs.X0 m.regs.X1 n ∧ SliceOk m m.regs.X2 m.regs.X3 n)
      (fun m m' ↦ ewRet m' = f (slice m m.regs.X0 m.regs.X1) (slice m m.regs.X2 m.regs.X3) ∧
        Changes m m' n 0 0 ∧ Saved m m'))
    (hb : Body m0 st.data) (hs : Stable m0 orig st.data) (hpc : PcOk env (.call l) next st)
    (sx : Source m0 orig b xs) (sy : Source m0 orig c ys)
    (h0 : st.data.regs.X0.toBitVec = b) (h1 : st.data.regs.X1.toNat = xs.size)
    (h2 : st.data.regs.X2.toBitVec = c) (h3 : st.data.regs.X3.toNat = ys.size)
    (cont : ∀ z, z.pc = next → Body m0 z.data → Stable m0 orig z.data → ewRet z.data = f xs ys →
      Saved st.data z.data → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hx, ex⟩ := sx.args h.1 hb hs hle h0 h1
  obtain ⟨hy, ey⟩ := sy.args h.1 hb hs hle h2 h3
  refine leaf h hle hb hs hpc spec ⟨hb.stackOk h.1 rfl hle, hx, hy⟩
    (fun _ hz ↦ ⟨changes_stack hz.2.1, hz.2.2⟩) fun z hz hb' hs' hq hsv ↦ ?_
  exact cont z hz hb' hs' (by rw [hq.1, ex, ey]) hsv

/-- The specialised `multilinear_eval_by` takes the same arrays in shifted registers. -/
theorem mle {env : Env} {st : MachineState} {next : Int64} {b c : BitVec 64} {xs ys : Array EW}
    (h : KeccakOpenPre a s inst first claim iw m0) (spec : MleSpec)
    (hb : Body m0 st.data) (hs : Stable m0 orig st.data)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) next st)
    (sx : Source m0 orig b xs) (sy : Source m0 orig c ys) (hlen : ys.size < 64)
    (h0 : st.data.regs.X0 = st.data.regs.X2)
    (h1 : st.data.regs.X1.toBitVec = b) (h2 : st.data.regs.X2.toNat = xs.size)
    (h3 : st.data.regs.X3.toBitVec = c) (h4 : st.data.regs.X4.toNat = ys.size)
    (cont : ∀ z, z.pc = next → Body m0 z.data → Stable m0 orig z.data → ewRet z.data = multilinearEval xs ys →
      Saved st.data z.data → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  have hle : 272 + mleStack ≤ keccakOpenStack := by decide
  obtain ⟨hx, ex⟩ := sx.args h.1 hb hs hle h1 h2
  obtain ⟨hy, ey⟩ := sy.args h.1 hb hs hle h3 h4
  refine leaf h hle hb hs hpc spec ⟨hb.stackOk h.1 rfl hle, h0, h4 ▸ hlen, hx, hy⟩
    (fun _ hz ↦ ⟨changes_stack hz.2.1, hz.2.2⟩) fun z hz hb' hs' hq hsv ↦ ?_
  exact cont z hz hb' hs' (by rw [hq.1, ex, ey]) hsv

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
