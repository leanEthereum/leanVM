module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsRead
public import NativeRustcVmX64.Code.Vm.ScaledMul.Names

/-! # The two `Scaled::mul`s in one layer-weight iteration -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- After the two products: the kernel's element `j` in R13, R12; `β (eq₄ + β eq₃)` in RAX, RDX. -/
structure WMul (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch b : EW)
    (pt lp t : Array EW) (s6 : TState) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 (wFront m0) 24 d
  mem : WMem m0 a c ch b pt lp t s6 j d.dmem
  r14 : reg d .r14 = BitVec.ofNat 64 j
  rbp : reg d .rbp = BitVec.ofNat 64 (16 * j)
  r13 : reg d .r13 = ((eqKernel lp).getD j 0).c0.toBitVec
  r12 : reg d .r12 = ((eqKernel lp).getD j 0).c1.toBitVec
  value : ewArg (reg d .rax) (reg d .rdx) =
    b * ((eqKernel lp).getD (keccakAlong j 4) 0 + b * (eqKernel lp).getD (keccakAlong j 3) 0)

end

public section

variable [Host] {m0 : MachineData} {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {ch b : EW} {pt lp t : Array EW} {j k : Nat}

theorem weights_mul (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (hsm : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hpt : pt.size ≤ 30) (hlp : lp.size = 11)
    {d : MachineData} (h : WHead m0 a c ch b pt lp t s6 j d)
    (hbx : reg d .rbx = ((eqKernel lp).getD (keccakAlong j 4) 0).c0.toBitVec)
    (hw32 : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 2016) 32)
      ((eqKernel lp).getD (keccakAlong j 4) 0).c1)
    (he3 : ewArg (reg d .rsi) (reg d .rdx) = (eqKernel lp).getD (keccakAlong j 3) 0)
    {R : MachineState → Prop}
    (cont : ∀ d', WMul m0 a c ch b pt lp t s6 j d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b73Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b71Offset)⟩ := by
  have g := geo_of hpre
  have cx := ctx hpre (F := 2000) (by decide)
  have hWo := wFront_outs hpre
  have hw80 := h.mem.fw (80, .ofBitVec (sA m0)) (by apply List.mem_append_left; fw_mem)
  have hw104 := h.mem.fw (104, .ofBitVec (dA m0)) (by apply List.mem_append_left; fw_mem)
  have hj := h.lt
  -- `b71`: the kernel's element `j` into R13, R12; `Scaled::mul(scaled, eq₃)`.
  have hwf := wfScratch hpre h.body (p := 107520 + 16 * j) (n := 16)
    (by omega) (by omega)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b71Offset + b71.length)).toBitVec)
  have hal1 : a72a.eval (envB m0 d [(sA m0 + BitVec.ofNat 64 (107520 + 16 * j), 16)]
      (fun _ ↦ 0) (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b71Offset + b71.length)).toBitVec) =
      sA m0 + BitVec.ofNat 64 (107520 + 16 * j) + BitVec.ofInt 64 (-107520) := by
    change BinOp.apply .add .W64 (reg d .r8) (reg d .rbp) = _
    rw [add64, h.r8, h.rbp]
    bv_omega
  have hal2 : a72b.eval (envB m0 d [(sA m0 + BitVec.ofNat 64 (107520 + 16 * j), 16)]
      (fun _ ↦ 0) (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b71Offset + b71.length)).toBitVec) =
      sA m0 + BitVec.ofNat 64 (107520 + 16 * j) + BitVec.ofInt 64 (-107520) := by
    simp only [a72b, Sym.eval]
    rw [fload8 hw80, add64]
    change sA m0 + reg d .rbp = _
    rw [h.rbp]
    bv_omega
  have hm : Match (envB m0 d [(sA m0 + BitVec.ofNat 64 (107520 + 16 * j), 16)]
      (fun _ ↦ 0) (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b71Offset + b71.length)).toBitVec)
      (fr 24 [16] [] [] [(a72a, 1, -107520), (a72b, 1, -107520)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.body.rsp, trivial⟩ trivial trivial ⟨hal1, hal2, trivial⟩
  have hl := scratchLoads (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b71Offset + b71.length)).toBitVec) h.mem.eq
    (i := j) (by rw [NativeVm.Math.Keccak.eqKernel_size, hlp]; omega)
  refine Body.blk (o' := 16) g h.body hwf (blk hp b71_in_code (by simp [b71])) e72
    (fun _ _ ↦ rfl) hm (by decide +kernel) (hex0 (by decide +kernel)) fun st hm1 hpc1 hb1 _ ↦ ?_
  have hm1' := h.mem.blk hpre hpt hlp (by omega) hwf hm1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hf1 := frSame_blk (o := 24) (n := 1944) hwf hm1 (by decide +kernel) (by decide)
    (by decide +kernel)
  have hw32_1 := (hf1.sub (o' := 32) (n' := 8) (by decide) (by decide)).word hw32 (by decide)
  have hdi1 : reg st.data .rdi = dA m0 := (hm1.regs .rdi _ rfl).trans (fload8 hw104)
  have h15_1 : reg st.data .r15 = dA m0 := (hm1.regs .r15 _ rfl).trans (fload8 hw104)
  have hA1 : ewArg (reg st.data .rsi) (reg st.data .rdx) =
      (eqKernel lp).getD (keccakAlong j 3) 0 := by
    rw [show reg st.data .rsi = _ from hm1.regs .rsi _ rfl,
      show reg st.data .rdx = _ from hm1.regs .rdx _ rfl]
    exact he3
  have h131 := (hm1.regs .r13 _ rfl).trans hl.1
  have h12_1 := (hm1.regs .r12 _ rfl).trans hl.2
  have h14_1 := (hm1.regs .r14 _ rfl).trans h.r14
  have hbp_1 := (hm1.regs .rbp _ rfl).trans h.rbp
  have hbx1 := (hm1.regs .rbx _ rfl).trans hbx
  have hD1 := scaledArea hpre hWo hb1 (Sk := scaledMulStack) (by decide)
  refine leafX hpre hWo (Sk := scaledMulStack) (by decide) hsm
    (fun _ _ hq ↦ ⟨hq.2.1, hq.2.2⟩) hpc1 hb1
    ⟨cx.stackOk (hb1.at_ hpre hWo (by decide)) (by decide),
      by rw [hdi1, scaled_eq]; exact hD1⟩
    fun d2 hq2 hb2 hf2 ht2 hc2 hs2 ↦ ?_
  have hm2 := hm1'.leaf hpre hpt hlp (by omega) hb1 hf2 (ht2 _ hm1'.ts) (by decide) hs2
  have hp2 : ewArg (reg d2 .rax) (reg d2 .rdx) = b * (eqKernel lp).getD (keccakAlong j 3) 0 := by
    rw [(hq2.1 _ (hdi1 ▸ hm1'.sc)).1, (hq2.1 _ (hdi1 ▸ hm1'.sc)).2, ewArg_ew, Scaled.mul_fill]
    exact congrArg (b * ·) hA1
  have h14_2 := (hc2 .r14 rfl).trans h14_1
  have hbp_2 := (hc2 .rbp rfl).trans hbp_1
  have h15_2 := (hc2 .r15 rfl).trans h15_1
  have h132 := (hc2 .r13 rfl).trans h131
  have h12_2 := (hc2 .r12 rfl).trans h12_1
  have hbx2 := (hc2 .rbx rfl).trans hbx1
  have hw32_2 := (hf2.sub (o' := 32) (n' := 8) (by decide) (by decide)).word hw32_1 (by decide)
  rw [show k + NativeRustcVmX64.Vm.VerifyLayer.b71Offset + b71.length =
      k + NativeRustcVmX64.Vm.VerifyLayer.b72Offset from by
    rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyLayer.b71_next]]
  -- `b72`: `eq₄ + β eq₃` into RSI, RDX; `Scaled::mul(scaled, ·)`.
  have hwf3 := wf0 (pre_stack hpre) hb2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b72Offset + b72.length)).toBitVec)
  have hm3 : Match (envB m0 d2 [] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b72Offset + b72.length)).toBitVec) (fr 24) d2 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb2.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 16) g hb2 hwf3 (blk hp b72_in_code (by simp [b72])) e73
    (fun _ _ ↦ rfl) hm3 (by decide +kernel) (hex0 (by decide +kernel)) fun st3 hm4 hpc4 hb4 _ ↦ ?_
  have hm4' := hm2.blk hpre hpt hlp (by omega) hwf3 hm4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hdi4 : reg st3.data .rdi = dA m0 := (hm4.regs .rdi _ rfl).trans h15_2
  have hB4 : ewArg (reg st3.data .rsi) (reg st3.data .rdx) =
      (eqKernel lp).getD (keccakAlong j 4) 0 + b * (eqKernel lp).getD (keccakAlong j 3) 0 := by
    rw [show reg st3.data .rsi = _ from hm4.regs .rsi _ rfl,
      show reg st3.data .rdx = _ from hm4.regs .rdx _ rfl]
    simp only [Sym.eval, NativeRustcVmX64.Arrays.xor_eval]
    rw [fload8 hw32_2]
    change ewArg (reg d2 .rbx ^^^ reg d2 .rax)
      (reg d2 .rdx ^^^ ((eqKernel lp).getD (keccakAlong j 4) 0).c1.toBitVec) = _
    rw [BitVec.xor_comm (reg d2 .rdx), NativeRustcVmX64.Arrays.ewArg_xor, hbx2, ewArg_ew, hp2]
  have h134 := (hm4.regs .r13 _ rfl).trans h132
  have h12_4 := (hm4.regs .r12 _ rfl).trans h12_2
  have h14_4 := (hm4.regs .r14 _ rfl).trans h14_2
  have hbp_4 := (hm4.regs .rbp _ rfl).trans hbp_2
  have hD4 := scaledArea hpre hWo hb4 (Sk := scaledMulStack) (by decide)
  refine leafX hpre hWo (Sk := scaledMulStack) (by decide) hsm
    (fun _ _ hq ↦ ⟨hq.2.1, hq.2.2⟩) hpc4 hb4
    ⟨cx.stackOk (hb4.at_ hpre hWo (by decide)) (by decide),
      by rw [hdi4, scaled_eq]; exact hD4⟩
    fun d5 hq5 hb5 hf5 ht5 hc5 hs5 ↦ ?_
  have hm5 := hm4'.leaf hpre hpt hlp (by omega) hb4 hf5 (ht5 _ hm4'.ts) (by decide) hs5
  have hp5 : ewArg (reg d5 .rax) (reg d5 .rdx) =
      b * ((eqKernel lp).getD (keccakAlong j 4) 0 + b * (eqKernel lp).getD (keccakAlong j 3) 0) := by
    rw [(hq5.1 _ (hdi4 ▸ hm4'.sc)).1, (hq5.1 _ (hdi4 ▸ hm4'.sc)).2, ewArg_ew, Scaled.mul_fill]
    exact congrArg (b * ·) hB4
  exact cont d5 ⟨hb5, hm5, (hc5 .r14 rfl).trans h14_4, (hc5 .rbp rfl).trans hbp_4,
    (hc5 .r13 rfl).trans h134, (hc5 .r12 rfl).trans h12_4, hp5⟩

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
