module

public import X86.Cfg.EndStatement
public import X86.Pilot.SdTail
public import X86.Pilot.ToBytesInsert
public import X86.Pilot.FvPDefs
public import X86.Pilot.PoolBridgeSpec
public import X86.Pilot.PoolBridgeAlloc
public import X86.Pilot.Reg0Inv

/-!
# What the end statement's assumptions give the program theorems

From `End.Assumptions`: the allocator model's top bounds (`Sd.TopOk`, `ToBytes.LiveTop`, from live blocks below
`2^47`), `0 < size`, the pool's `DispatchSpec` and `ADispatchSpec` at every `D` from `poolStackBytes`. From
`End.Args` with the assumptions: a function's stack `MallocKit.Stk K` for every frame `K` with
`K + allocStackBytes ≤ S` (`stk_of_args`), the stack window's apartness at that frame (`apart_win`), and the
registry's `Reg0` at the entry (`reg0_of_args`: no entry at a byte that is not data memory, from `Alloc.RegInv`).
-/

namespace X86.Pilot.EndAssume

open X86 X86.Alloc X86.AllocModel X86.End

@[expose] public section

section

variable [AllocModel]

/-- Live blocks below `2^47` end below `2^64`. -/
theorem topOk_of_low (hl : ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 47) : Sd.TopOk :=
  fun d p n h => by
    have h1 := hl d p n h
    have e : (2 : Nat) ^ 47 < 2 ^ 64 := by decide
    omega

theorem liveTop_of_low (hl : ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 47) : ToBytes.LiveTop :=
  fun d q n h _ => topOk_of_low hl d q n h

/-- A range apart from the entry's stack window is apart from a frame of `K` bytes and an allocator call below it. -/
theorem apart_win {S K : Nat} {m : MachineData} {x : BitVec 64} {n : Nat} (hS : S ≤ (rspOf m).toNat)
    (hK : stack + K ≤ S) (h : Apart x n (stackWin S m) (S + 8)) : Apart x n (MallocKit.W K m) (stack + K + 8) := by
  unfold Apart stackWin MallocKit.W at *
  rw [toNat_below hS] at h
  rw [toNat_below (x := rspOf m) (c := stack + K) (by omega)]
  omega

/-- The registry's `Reg0` (`SOCModel.Reg0`, the `reg0` fields) from its invariant. -/
theorem reg0_of_regInv {d : DataMem} (h : RegInv d) : ∀ q, d.get? q = none → live d q = none := h.r0

end

variable [XHost] [AllocModel]

/-- **`Sd.TopOk`**, the hypothesis of `toBytes`, `isaFrom`, `leanvmFvProveOfParts`. -/
theorem topOk (h : Assumptions) : Sd.TopOk := topOk_of_low h.liveLow

/-- **`ToBytes.LiveTop`.** -/
theorem liveTop (h : Assumptions) : ToBytes.LiveTop := liveTop_of_low h.liveLow

/-- **The program theorems' `DispatchSpec`** at every `D` from the pool's stack. -/
theorem dispatchSpec_of (h : Assumptions) {D : Nat} (hD : poolStackBytes ≤ D) : DispatchKit.DispatchSpec D :=
  PoolBridge.dispatchSpec_of_poolK h.pool hD

/-- **The program theorems' `ADispatchSpec`** at every `D` from the pool's stack. -/
theorem adispatchSpec_of (h : Assumptions) {D : Nat} (hD : poolStackBytes ≤ D) : DispatchAlloc.ADispatchSpec D :=
  PoolBridge.adispatchSpec_of_poolK h.pool hD

/-- **A function's stack from the entry's**: with `K + allocStackBytes ≤ S`, the `S` bytes of `Args` hold a frame of
`K` bytes and an allocator call below it (`MallocKit.Stk K`). -/
theorem stk_of_args {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (h : Args T S m)
    (hK : K + allocStackBytes ≤ S) : MallocKit.Stk K m := by
  have hs := ha.allocStack
  have hst := h.stack
  have hS := hst.1
  have hle : stack + K ≤ S := by omega
  obtain ⟨hsp, h8, hmap⟩ := PoolBridge.StackOk.le hst hle
  refine ⟨hsp, hmap, ?_, ?_, h.df⟩
  · unfold NoWrap MallocKit.W
    rw [toNat_below hsp]
    omega
  · have hg := h.stackG
    unfold Apart stackWin MallocKit.W at *
    rw [toNat_below hS] at hg
    rw [toNat_below hsp]
    omega

/-- **The entry's `Reg0`.** -/
theorem reg0_of_args {T : Target} {S : Nat} {m : MachineData} (h : Args T S m) :
    ∀ q, m.dmem.get? q = none → live m.dmem q = none :=
  reg0_of_regInv h.reg

/-- The image apart from a frame of `K` bytes and an allocator call below it (`FvPDefs.Pre.imgW`). -/
theorem imgW_of_args {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (h : Args T S m)
    (hT : T.image = X86.Code.image) (hK : K + allocStackBytes ≤ S) :
    FvPDefs.ImgApart (MallocKit.W K m) (stack + K + 8) := by
  have hs := ha.allocStack
  have hS := h.stack.1
  have hi := h.stackImage
  rw [hT] at hi
  exact hi.imp fun _ _ _ hx => apart_win (K := K) hS (by omega) hx

end

end X86.Pilot.EndAssume
