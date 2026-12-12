module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.FrameV6
public import NativeRustcVmArm.Bus.GkrCommon
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Model

/-! The frame and the claims carried across the copies and the twelve calls. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Layout
open NativeRustcVm (Region InAny EWsAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt scratchBytes weightsOff weightsBytes wordEqOff claimBytes)
open LeanVM.Protocol.Verifier (keccakInputBase keccakInputWords)

@[expose] public section

abbrev iwAddr (m0 : MachineData) := off (scA m0) (wordEqOff + 16 * keccakInputBase)

/-- The nonvolatile inputs and both announced values. -/
structure LayerRegs (m0 m : MachineData) (inst : Array EW) (inputValue committed : EW) : Prop where
  x19 : m.regs.X19 = m0.regs.X6
  x20 : m.regs.X20 = m0.regs.X3
  x21 : m.regs.X21 = m0.regs.X2
  x22 : m.regs.X22 = m0.regs.X0
  x23 : m.regs.X23 = m0.regs.X7
  x24 : m.regs.X24 = inputValue.c0
  x25 : m.regs.X25 = inputValue.c1
  x26 : m.regs.X26 = committed.c0
  x27 : m.regs.X27.toBitVec = loc m0 936
  x28 : m.regs.X28 = committed.c1

/-- The successful first claim, still in the payload of the return slot. -/
structure BeforeCopies (a : Region) (inst : Array EW) (m0 m : MachineData) (sj : TState)
    (first : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop where
  body : Body m0 m
  regs : LayerRegs m0 m inst inputValue committed
  ts : TStateAt m.dmem (tA m0) a sj
  firstAt : ClaimAt m.dmem (loc m0 944) first
  firstWeights : WeightsAt m.dmem (scA m0) first
  inputsAt : EWsAt m.dmem (iwAddr m0) inputWeights.toList
  inputSize : inputWeights.size = keccakInputWords
  firstSize : first.point.size = inst.size - 4 + 1

/-- The first claim remains fixed as the running claim is replaced by each layer. -/
structure LayerState (a : Region) (inst : Array EW) (m0 m : MachineData) (sj : TState)
    (first claim : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop where
  body : Body m0 m
  regs : LayerRegs m0 m inst inputValue committed
  ts : TStateAt m.dmem (tA m0) a sj
  firstAt : ClaimAt m.dmem (loc m0 168) first
  claimAt : ClaimAt m.dmem (loc m0 936) claim
  firstWeights : WeightsAt m.dmem (scA m0) first
  claimWeights : WeightsAt m.dmem (off (scA m0) weightsOff) claim
  inputsAt : EWsAt m.dmem (iwAddr m0) inputWeights.toList
  inputSize : inputWeights.size = keccakInputWords
  firstSize : first.point.size = inst.size - 4 + 1
  claimSize : claim.point.size = inst.size - 4 + 1

structure AfterLayers (a : Region) (inst : Array EW) (m0 m : MachineData) (sj : TState)
    (first claim : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop
    extends LayerState a inst m0 m sj first claim inputWeights inputValue committed where
  muSize : claim.mu.size = 16

/-- The registers kept by every call and every block in this part of the proof. -/
def layerRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28]

def Keeps (S S' : SState) : Bool :=
  layerRegs.all (fun r ↦ S.reg r == some (.reg r) && S'.reg r == some (.reg r))

end

public section

variable [Labels] {m0 m m' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

omit [Labels] in
theorem LayerRegs.mono {inputValue committed : EW} (h : LayerRegs m0 m inst inputValue committed)
    (hk : ∀ r ∈ layerRegs, m'.regs.getXReg r = m.regs.getXReg r) :
    LayerRegs m0 m' inst inputValue committed :=
  ⟨(hk .X19 (by simp [layerRegs])).trans h.x19, (hk .X20 (by simp [layerRegs])).trans h.x20,
    (hk .X21 (by simp [layerRegs])).trans h.x21, (hk .X22 (by simp [layerRegs])).trans h.x22,
    (hk .X23 (by simp [layerRegs])).trans h.x23, (hk .X24 (by simp [layerRegs])).trans h.x24,
    (hk .X25 (by simp [layerRegs])).trans h.x25, (hk .X26 (by simp [layerRegs])).trans h.x26,
    (congrArg UInt64.toBitVec (hk .X27 (by simp [layerRegs]))).trans h.x27,
    (hk .X28 (by simp [layerRegs])).trans h.x28⟩

omit [Labels] in
theorem layer_callee : ∀ r ∈ layerRegs, calleeSaved r = true := by decide

theorem regs_kept {env : Env} {S S' : SState} (hm : Match env S m) (hm' : Match env S' m')
    (h : Keeps S S' = true) : ∀ r ∈ layerRegs, m'.regs.getXReg r = m.regs.getXReg r := by
  intro r hr
  have he := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true] at he
  obtain ⟨h0, h1⟩ := he
  exact Match.reg_eq hm hm' (beq_iff_eq.mp h0) (beq_iff_eq.mp h1)

theorem pre_stack (h : VerifyKeccakPre a s inst values m0) : StackOk m0 verifyKeccakStack := h.1

omit [Labels] in
theorem frame_le : 2576 ≤ verifyKeccakStack := by decide

omit [Labels] in
theorem loc_ok (hs : StackOk m0 verifyKeccakStack) (hb : Body m0 m) {o n : Nat} (hon : o + n ≤ 2576) :
    (⟨loc m0 o, n⟩ : Region).Ok m.dmem := by
  have hw : NativeRustcVm.NoWrap (base m0 2576) 2576 :=
    base_noWrap (m0 := m0) (frame_le.trans hs.2.1)
  have hm := NativeRustcVm.Mapped.sub (frame_mapped hs frame_le) hon
  exact ⟨fun i hi ↦ hb.kept _ (hm i hi), NativeRustcVm.NoWrap.sub hw hon⟩

omit [Labels] in
theorem loc_nat (hs : StackOk m0 verifyKeccakStack) {o : Nat} (ho : o ≤ 2576) :
    (loc m0 o).toNat = m0.regs.SP.toNat - 2576 + o := by
  have ht := m0.regs.SP.toNat_lt
  have ha := base_toNat (m0 := m0) (frame_le.trans hs.2.1)
  exact (NativeRustcVm.toNat_add_ofNat (by rw [ha]; omega)).trans (congrArg (· + o) ha)

omit [Labels] in
theorem loc_apart (hs : StackOk m0 verifyKeccakStack) {x : BitVec 64} {k o n : Nat}
    (hx : Apart x k (stackBelow m0 verifyKeccakStack) verifyKeccakStack) (hon : o + n ≤ 2576) :
    Apart x k (loc m0 o) n := by
  have hf := apart_frame hs.2.1 frame_le hx
  unfold Apart at hf ⊢
  rw [loc_nat hs (by omega)]
  rw [base_toNat (frame_le.trans hs.2.1)] at hf
  omega

omit [Labels] in
theorem stack_apart_loc (hs : StackOk m0 verifyKeccakStack) (hb : Body m0 m)
    {n o k : Nat} (hn : n ≤ 3648) (hok : o + k ≤ 2576) :
    Apart (stackBelow m n) n (loc m0 o) k := by
  have hN := hs.2.1
  rw [stack_eq] at hN
  rw [stackBelow_eq hb.sp (by omega)]
  unfold Apart
  rw [base_toNat (by omega), loc_nat hs (by omega)]
  omega

/-- A region from the caller is still mapped, and all its geometric facts are unchanged. -/
theorem outer_ok (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (hb : Body m0 m) {r : Region} (hr : r ∈ outputs m0 ∨ r ∈ inputs a inst values m0) : r.Ok m.dmem :=
  ⟨fun i hi ↦ hb.kept _ ((Areas.ok ha hr).1 i hi), (Areas.ok ha hr).2⟩

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
