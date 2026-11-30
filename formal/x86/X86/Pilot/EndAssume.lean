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

From the null page (`Args.stackLo`, `Args.nullPage`, `Assumptions.baseLo`): a range `(p, k)` within the first 4096
addresses, such as an empty vector's dangling pointer (its alignment, `1` to `4095`), is apart from the registry
(`null_apart_reg`), the entry's stack window and every frame in it (`null_apart_stack`, `null_apart_win`), and
every range of data memory at the entry (`null_apart_mapped`, `null_apart_mapped0` for `k = 0`), and every block
live at any point (`null_apart_live`, `null_apart_owned`); hence
`FvPDefs.Pre.wLo` (`wLo_of_args`) and the contracts' `e8` (`e8_of`).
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

/-! ## The null page -/

/-- **The registry is apart from the null page.** -/
theorem null_apart_reg (ha : Assumptions) {p : BitVec 64} {k : Nat} (hp : p.toNat + k ≤ 4096) :
    Apart p k base size :=
  .inl (by have := ha.baseLo; omega)

/-- **Address 8 is off the registry** (the contracts' `e8`: `FvPDefs.Pre`, `StackOpenDefs.Pre`). -/
theorem e8_of (ha : Assumptions) : Apart 8#64 0 base size := null_apart_reg ha (by decide)

/-- **The entry's stack window is apart from the null page.** -/
theorem null_apart_stack {T : Target} {S : Nat} {m : MachineData} (h : Args T S m) {p : BitVec 64} {k : Nat}
    (hp : p.toNat + k ≤ 4096) : Apart p k (stackWin S m) (S + 8) :=
  .inl (by have := h.stackLo; omega)

/-- A frame of `K` bytes and an allocator call below it start at or above the entry's stack window. -/
theorem win_ge {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (h : Args T S m)
    (hK : K + allocStackBytes ≤ S) : (stackWin S m).toNat ≤ (MallocKit.W K m).toNat := by
  have hs := ha.allocStack
  have hS := h.stack.1
  unfold stackWin MallocKit.W
  rw [toNat_below hS, toNat_below (x := rspOf m) (c := stack + K) (by omega)]
  omega

/-- **A frame of `K` bytes and an allocator call below it are apart from the null page.** -/
theorem null_apart_win {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (h : Args T S m)
    (hK : K + allocStackBytes ≤ S) {p : BitVec 64} {k : Nat} (hp : p.toNat + k ≤ 4096) :
    Apart p k (MallocKit.W K m) (stack + K + 8) :=
  .inl (by have := h.stackLo; have := win_ge ha h hK; omega)

/-- **`FvPDefs.Pre.wLo`**: the frame starts above the first 16 addresses. -/
theorem wLo_of_args {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (h : Args T S m)
    (hK : K + allocStackBytes ≤ S) : 16 ≤ (MallocKit.W K m).toNat := by
  have := h.stackLo
  have := win_ge ha h hK
  omega

/-- **Data memory at the entry lies above the null page.** -/
theorem data_ge {T : Target} {S : Nat} {m : MachineData} (h : Args T S m) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome) : 4096 ≤ q.toNat :=
  Nat.le_of_not_lt fun hlt => by rw [h.nullPage q hlt] at hq; exact nomatch hq

/-- **A nonempty range of data memory at the entry is apart from the null page.** -/
theorem null_apart_mapped {T : Target} {S : Nat} {m : MachineData} (h : Args T S m) {p x : BitVec 64} {k n : Nat}
    (hp : p.toNat + k ≤ 4096) (hm : Mapped m.dmem x n) (hn : 0 < n) : Apart p k x n := by
  have h0 := hm 0 hn
  rw [BitVec.add_zero] at h0
  exact .inl (by have := data_ge h h0; omega)

/-- **A live block starts above the null page**, in any memory. -/
theorem live_ge (ha : Assumptions) {d : DataMem} {q : BitVec 64} {n : Nat} (hl : live d q = some n) :
    4096 ≤ q.toNat :=
  ha.liveHi d q n hl

/-- **A block live at any point is apart from the null page.** -/
theorem null_apart_live (ha : Assumptions) {d : DataMem} {p q : BitVec 64} {k n : Nat} (hp : p.toNat + k ≤ 4096)
    (hl : live d q = some n) : Apart p k q n :=
  .inl (by have := live_ge ha hl; omega)

/-- **A block a call owns is apart from the null page** (`Alloc.Owned`, a live block's bytes data memory). -/
theorem null_apart_owned (ha : Assumptions) {m : MachineData} {p q : BitVec 64} {k n : Nat} (hp : p.toNat + k ≤ 4096)
    (ho : Owned m q n) : Apart p k q n :=
  null_apart_live ha hp ho.1

/-- **An empty range in the null page is apart from every range of data memory at the entry.** -/
theorem null_apart_mapped0 {T : Target} {S : Nat} {m : MachineData} (h : Args T S m) {p x : BitVec 64} {n : Nat}
    (hp : p.toNat ≤ 4096) (hm : Mapped m.dmem x n) : Apart p 0 x n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold Apart
    omega
  · exact null_apart_mapped h (by omega) hm hn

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
