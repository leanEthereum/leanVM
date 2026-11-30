module

public import X86.Cfg.EndStatement
public import X86.Pilot.MallocKit
public import X86.Code.Image
public import X86.Pilot.PoolBridgeKit
public import X86.Pilot.Reg0Inv
public import X86.Pilot.PoolInlineRg

/-!
# What the end statement's assumptions give the program theorems

From `End.Assumptions`: the allocator model's top bound (`topOk`: live blocks end below `2^64`, from live blocks below
`2^47`), `0 < size`, `dispatch`'s single-thread contracts at every `D` from `poolStackBytes` (`dispatchSpec_of`,
`adispatchSpec_of`, `adispatchSpecRg_of`: `DispatchKit.DispatchSpecI` and its allocating forms, the program's own
code by `PoolInline.dispatchInline`, from `DispatchKit.Pre` or `DispatchAlloc.APre` and `PoolInline.InlineEntry`),
the single-thread ambient state `Amb` at the entry from `End.Args` and `PreS`'s thread count (`amb_of_args`, which a
contract on a path to `dispatch` carries down to the call), and `InlineEntry` at a dispatch entry from `End.Args`'
statics directly (`inlineEntry_of_args`, `inlineEntryA_of_args`). From
`End.Args` with the assumptions: a function's stack `MallocKit.Stk K` for every frame `K` with
`K + allocStackBytes ≤ S` (`stk_of_args`), the stack window's apartness at that frame (`apart_win`), and the
registry's `Reg0` at the entry (`reg0_of_args`: no entry at a byte that is not data memory, from `Alloc.RegInv`).

From the null page (`Args.stackLo`, `Args.nullPage`, `Assumptions.baseLo`): a range `(p, k)` within the first 4096
addresses, such as an empty vector's dangling pointer (its alignment, `1` to `4095`), is apart from the registry
(`null_apart_reg`), the entry's stack window and every frame in it (`null_apart_stack`, `null_apart_win`), and
every range of data memory at the entry (`null_apart_mapped`, `null_apart_mapped0` for `k = 0`), and every block
live at any point (`null_apart_live`, `null_apart_owned`); hence
a frame above the first 16 addresses (`wLo_of_args`) and the contracts' `e8` (`e8_of`).
-/

namespace X86.Pilot.EndAssume

open X86 X86.Alloc X86.AllocModel X86.End

@[expose] public section

section

variable [AllocModel]

/-- Live blocks below `2^47` end below `2^64`. -/
theorem topOk_of_low (hl : ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 47) :
    ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 64 :=
  fun d p n h => by
    have h1 := hl d p n h
    have e : (2 : Nat) ^ 47 < 2 ^ 64 := by decide
    omega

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

/-- **Live blocks end below `2^64`.** -/
theorem topOk (h : Assumptions) : ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 64 :=
  topOk_of_low h.liveLow

/-- **`dispatch`'s single-thread contract** at every `D` from the pool's stack (`PoolInline.dispatchInline`): the
program's own code, from `DispatchKit.Pre` and `PoolInline.InlineEntry` (one thread or one task, `IN_TASK` clear). -/
theorem dispatchSpec_of (h : Assumptions) (hprog : Host.prog = X86.Code.prog) {D : Nat} (hD : poolStackBytes ≤ D) :
    DispatchKit.DispatchSpecI D :=
  DispatchKit.dispatchSpecI_of hprog h.libc (Nat.le_trans (by decide) hD)

/-- **`dispatch`'s single-thread contract, tasks allocating**, at every `D` from the pool's stack
(`PoolInline.dispatchInlineA`). -/
theorem adispatchSpec_of (h : Assumptions) (hprog : Host.prog = X86.Code.prog) {D : Nat} (hD : poolStackBytes ≤ D) :
    DispatchAlloc.ADispatchSpecI D :=
  DispatchAlloc.adispatchSpecI_of hprog h.libc (Nat.le_trans (by decide) hD)

/-- **`dispatch`'s single-thread contract, tasks allocating and keeping `RegInv`**, at every `D` from the pool's
stack (`PoolInline.dispatchInlineRg`). -/
theorem adispatchSpecRg_of (h : Assumptions) (hprog : Host.prog = X86.Code.prog) {D : Nat}
    (hD : poolStackBytes ≤ D) : DispatchAllocRg.ADispatchSpecRgI D :=
  DispatchAllocRg.adispatchSpecRgI_of hprog h.libc (Nat.le_trans (by decide) hD)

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

/-- **Address 8 is off the registry** (the contracts' `e8`). -/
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

/-- The frame starts above the first 16 addresses. -/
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

/-! ## `dispatch`'s inline entry from the statics -/

/-- **`InlineEntry` at a dispatch entry `m` that the end statement's entry `m0` reaches**: from `Args`' statics and
`PreS`'s thread count, with the FS base kept (`Sym.eventually_fs`), `NUM_THREADS`' and `IN_TASK`'s bytes as at the
entry (only `dispatch` writes them, and restores `IN_TASK`), `dispatch`'s window inside the entry's stack window, and
`IN_TASK` off the family's footprint. -/
theorem inlineEntry_of_args {T : Target} {S D : Nat} {F : DispatchKit.Family} {m0 m : MachineData}
    (hA : Args T S m0) (h1 : numThreads m0 ≤ 1) (hfs : m.regs.fsBase = m0.regs.fsBase)
    (hnum : ∀ i < 8, m.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) =
      m0.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i))
    (hin : m.dmem.get? (inTaskAddr m0) = m0.dmem.get? (inTaskAddr m0))
    (hlo : (stackWin S m0).toNat ≤ (stackWin (D + F.S) m).toNat)
    (hhi : (stackWin (D + F.S) m).toNat + (D + F.S + 8) ≤ (stackWin S m0).toNat + (S + 8))
    (hro : ¬ F.ro m (inTaskAddr m0)) (hout : ¬ F.out m 0 (DispatchKit.nOf m) (inTaskAddr m0)) :
    PoolInline.InlineEntry D F m := by
  have hia : inTaskAddr m = inTaskAddr m0 := by simp only [inTaskAddr, hfs]
  obtain ⟨nM, nN, nW, -⟩ := hA.statics _ _ (.tail _ (.head _))
  obtain ⟨iM, iN, iW, -⟩ := hA.statics _ _ (.tail _ (.tail _ (.head _)))
  have hS := hA.stack
  have hw0 : (stackWin S m0).toNat = (rspOf m0).toNat - S := toNat_below hS.1
  have hwnw : (stackWin (D + F.S) m).toNat + (D + F.S + 8) ≤ 2 ^ 64 := by have := hS.1; have := hS.2.1; omega
  have hna := hA.staticsApart.2.2
  unfold Apart at nW iW hna
  unfold NoWrap at nN iN
  refine ⟨.inl (by rw [numThreads, word_congr hnum]; exact h1), by rw [hia, hin]; exact hA.inTask,
    fun i hi => by rw [hnum i hi]; exact nM i hi, nN, by unfold Apart; omega, ?_, ?_, by rw [hia]; exact hro,
    by rw [hia]; exact hout⟩
  · rw [hia, Sym.inRange_iff nN]
    omega
  · rw [hia, Sym.inRange_iff hwnw]
    omega

/-- **`InlineEntryA`** likewise, `IN_TASK` off the registry by `Args`' statics. -/
theorem inlineEntryA_of_args {T : Target} {S D : Nat} {F : DispatchKit.Family} {m0 m : MachineData}
    (hA : Args T S m0) (h1 : numThreads m0 ≤ 1) (hfs : m.regs.fsBase = m0.regs.fsBase)
    (hnum : ∀ i < 8, m.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) =
      m0.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i))
    (hin : m.dmem.get? (inTaskAddr m0) = m0.dmem.get? (inTaskAddr m0))
    (hlo : (stackWin S m0).toNat ≤ (stackWin (D + F.S) m).toNat)
    (hhi : (stackWin (D + F.S) m).toNat + (D + F.S + 8) ≤ (stackWin S m0).toNat + (S + 8))
    (hro : ¬ F.ro m (inTaskAddr m0)) (hout : ¬ F.out m 0 (DispatchKit.nOf m) (inTaskAddr m0)) :
    PoolInline.InlineEntryA D F m := by
  refine ⟨inlineEntry_of_args hA h1 hfs hnum hin hlo hhi hro hout, ?_⟩
  have hia : inTaskAddr m = inTaskAddr m0 := by simp only [inTaskAddr, hfs]
  obtain ⟨-, iN, -, iG, -⟩ := hA.statics _ _ (.tail _ (.tail _ (.head _)))
  have hb := base_nw
  unfold Apart at iG
  unfold NoWrap at iN hb
  rw [hia, Sym.inRange_iff hb]
  omega

/-- **The single-thread ambient state at the entry**, over any window `stackWin K m` within the entry's: from
`Args`' statics (`statics`, `staticsApart`, `staticsLive`, `inTask`) and `PreS`'s thread count. -/
theorem amb_of_args {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (hA : Args T S m)
    (hT : T.image = X86.Code.image) (h1 : numThreads m ≤ 1) (hK : K ≤ S) : Amb K m := by
  obtain ⟨nM, nN, nW, nG, -⟩ := hA.statics _ _ (.tail _ (.head _))
  obtain ⟨-, iN, iW, iG, -⟩ := hA.statics _ _ (.tail _ (.tail _ (.head _)))
  have hS := hA.stack
  have hS1 := hS.1
  have hS2 := hS.2.1
  have hw0 : (stackWin S m).toNat = (rspOf m).toNat - S := toNat_below hS1
  have hwK : (stackWin K m).toNat = (rspOf m).toNat - K := toNat_below (by omega)
  have hna := hA.staticsApart.2.2
  have hb := base_nw (self := ‹AllocModel›)
  have htop := topOk ha
  unfold Apart at nW iW iG hna
  unfold NoWrap at nN iN hb
  refine ⟨h1, hA.inTask, nM, nN, ?_, ?_, ?_, nG, ?_, fun q n hq i hi hr => ?_, fun q n hq hr => ?_,
    hT ▸ (hA.statics _ _ (.tail _ (.tail _ (.head _)))).2.2.2.2.2.2.2⟩
  · rw [Sym.inRange_iff nN]
    omega
  · unfold Apart
    rw [hwK]
    omega
  · rw [Sym.inRange_iff (by omega)]
    omega
  · rw [Sym.inRange_iff hb]
    omega
  · have hl := hA.staticsLive q n hq _ _ (.tail _ (.head _))
    have ht := htop _ q n hq
    unfold Apart at hl
    rw [Sym.inRange_iff (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hr
    omega
  · have hl := hA.staticsLive q n hq _ _ (.tail _ (.tail _ (.head _)))
    have ht := htop _ q n hq
    unfold Apart at hl
    rw [Sym.inRange_iff (by omega)] at hr
    omega

/-- The image apart from a frame of `K` bytes and an allocator call below it. -/
theorem imgW_of_args {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (h : Args T S m)
    (hT : T.image = X86.Code.image) (hK : K + allocStackBytes ≤ S) :
    X86.Code.image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (MallocKit.W K m) (stack + K + 8) := by
  have hs := ha.allocStack
  have hS := h.stack.1
  have hi := h.stackImage
  rw [hT] at hi
  exact hi.imp fun _ _ _ hx => apart_win (K := K) hS (by omega) hx

end

end X86.Pilot.EndAssume
