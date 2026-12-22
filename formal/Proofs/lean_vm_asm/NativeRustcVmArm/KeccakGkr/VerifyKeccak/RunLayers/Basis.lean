module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.FrameV6
public import NativeRustcVmArm.Bus.GkrCommon
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Model

/-! The frame and the claims carried across the copies and the twelve calls. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Layout
open NativeRustcVm (Region InAny EWAt EWsAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt scratchBytes weightsOff weightsBytes wordEqOff claimBytes)
open LeanVM.Protocol.Verifier (keccakInputBase keccakInputWords)

@[expose] public section

abbrev iwAddr (m0 : MachineData) := off (scA m0) (wordEqOff + 24 * keccakInputBase)

/-- The nonvolatile inputs kept across the reductions and opening. -/
structure LayerRegs (m0 m : MachineData) : Prop where
  x19 : m.regs.X19 = m0.regs.X6
  x20 : m.regs.X20 = m0.regs.X0
  x21 : m.regs.X21 = m0.regs.X3
  x22 : m.regs.X22 = m0.regs.X2
  x25 : m.regs.X25 = m0.regs.X7

/-- The successful first claim, still in the payload of the return slot. -/
structure BeforeCopies (a : Region) (inst : Array EW) (m0 m : MachineData) (sj : TState)
    (first : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop where
  body : Body m0 m
  regs : LayerRegs m0 m
  ts : TStateAt m.dmem (tA m0) a sj
  firstAt : ClaimAt m.dmem (loc m0 1400) first
  firstWeights : WeightsAt m.dmem (scA m0) first
  inputsAt : EWsAt m.dmem (iwAddr m0) inputWeights.toList
  inputSize : inputWeights.size = keccakInputWords
  firstSize : first.point.size = inst.size - 4 + 1
  inputAt : EWAt m.dmem (loc m0 200) inputValue
  committedAt : EWAt m.dmem (loc m0 3688) committed
  returnPtr : m.regs.X23.toBitVec = loc m0 1392

/-- The first claim remains fixed as the running claim is replaced by each layer. -/
structure LayerState (a : Region) (inst : Array EW) (m0 m : MachineData) (sj : TState)
    (first claim : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop where
  body : Body m0 m
  regs : LayerRegs m0 m
  ts : TStateAt m.dmem (tA m0) a sj
  firstAt : ClaimAt m.dmem (loc m0 248) first
  claimAt : ClaimAt m.dmem (loc m0 1392) claim
  firstWeights : WeightsAt m.dmem (scA m0) first
  inputsAt : EWsAt m.dmem (iwAddr m0) inputWeights.toList
  inputSize : inputWeights.size = keccakInputWords
  firstSize : first.point.size = inst.size - 4 + 1
  claimSize : claim.point.size = inst.size - 4 + 1
  inputAt : EWAt m.dmem (loc m0 200) inputValue
  committedAt : EWAt m.dmem (loc m0 3688) committed

structure AfterLayers (a : Region) (inst : Array EW) (m0 m : MachineData) (sj : TState)
    (first claim : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop
    extends LayerState a inst m0 m sj first claim inputWeights inputValue committed where
  claimWeights : WeightsAt m.dmem (off (scA m0) weightsOff) claim
  muSize : claim.mu.size = 16

/-- The registers kept by every call and every block in this part of the proof. -/
def layerRegs : List XReg := [.X19, .X20, .X21, .X22, .X25, .X27, .X28]

def Keeps (S S' : SState) : Bool :=
  layerRegs.all (fun r ↦ S.reg r == some (.reg r) && S'.reg r == some (.reg r))

end

public section

variable [Kraken.Labels] {m0 m m' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

omit [Kraken.Labels] in
theorem LayerRegs.mono (h : LayerRegs m0 m)
    (hk : ∀ r ∈ layerRegs, m'.regs.getXReg r = m.regs.getXReg r) : LayerRegs m0 m' :=
  ⟨(hk .X19 (by simp [layerRegs])).trans h.x19, (hk .X20 (by simp [layerRegs])).trans h.x20,
    (hk .X21 (by simp [layerRegs])).trans h.x21, (hk .X22 (by simp [layerRegs])).trans h.x22,
    (hk .X25 (by simp [layerRegs])).trans h.x25⟩

omit [Kraken.Labels] in
theorem layer_callee : ∀ r ∈ layerRegs, calleeSaved r = true := by decide

theorem regs_kept {env : Env} {S S' : SState} (hm : Match env S m) (hm' : Match env S' m')
    (h : Keeps S S' = true) : ∀ r ∈ layerRegs, m'.regs.getXReg r = m.regs.getXReg r := by
  intro r hr
  have he := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true] at he
  obtain ⟨h0, h1⟩ := he
  exact Match.reg_eq hm hm' (beq_iff_eq.mp h0) (beq_iff_eq.mp h1)

omit [Kraken.Labels] in
theorem keeps_frame {S S' : SState} (h : Keeps S S' = true) :
    ∀ r ∈ keep, S'.reg r = some (.reg r) := by
  intro r hr
  have hr' : r ∈ layerRegs := by
    simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [layerRegs]
  have he := List.all_eq_true.mp h r hr'
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact he.2

omit [Kraken.Labels] in
theorem loc_apart (hs : StackOk m0 verifyKeccakStack) {x : BitVec 64} {k o n : Nat}
    (hx : Apart x k (stackBelow m0 verifyKeccakStack) verifyKeccakStack) (hon : o + n ≤ 3792) :
    Apart x k (loc m0 o) n := by
  have hf := apart_frame hs.2.1 frame_le hx
  unfold Apart at hf ⊢
  rw [loc_toNat hs (by omega)]
  rw [base_toNat (frame_le.trans hs.2.1)] at hf
  omega

omit [Kraken.Labels] in
theorem stack_apart_loc (hs : StackOk m0 verifyKeccakStack) (hb : Body m0 m)
    {n o k : Nat} (hn : 3792 + n ≤ verifyKeccakStack) (hok : o + k ≤ 3792) :
    Apart (stackBelow m n) n (loc m0 o) k := by
  have hN := hs.2.1
  have hl := hn.trans hN
  rw [stackBelow_eq hb.sp (by omega)]
  unfold Apart
  rw [base_toNat (by omega), loc_toNat hs (by omega)]
  omega

omit [Kraken.Labels] in
theorem local_same (hs : StackOk m0 verifyKeccakStack) {d d' : DataMem} {dst n o k : Nat}
    (hd : dst + n ≤ 3792) (ho : o + k ≤ 3792) (ha : dst + n ≤ o ∨ o + k ≤ dst)
    (hc : SameOutside d d' (InRange (loc m0 dst) n)) : Same d d' (loc m0 o) k := by
  refine Same.of_sameOutside hc fun j hj hq ↦ ?_
  rw [show loc m0 o + BitVec.ofNat 64 j = loc m0 (o + j) from addr_add_add _ _ _] at hq
  exact Bus.Gkr.not_loc (frame_le.trans hs.2.1) hd (by omega) (by omega) hq

/-- A region from the caller is still mapped, and all its geometric facts are unchanged. -/
theorem outer_ok (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (hb : Body m0 m) {r : Region} (hr : r ∈ outputs m0 ∨ r ∈ inputs a inst values m0) : r.Ok m.dmem :=
  ⟨fun i hi ↦ hb.kept _ ((Areas.ok ha hr).1 i hi), (Areas.ok ha hr).2⟩

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
