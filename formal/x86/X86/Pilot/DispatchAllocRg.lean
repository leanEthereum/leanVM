module

public import X86.Pilot.PoolBridgeAlloc
public import X86.Pilot.Reg0Inv

/-!
# `dispatch` over allocating tasks that keep the registry's invariant

`ADispatchSpec`'s join leaves the registry free at addresses that are neither data memory at the dispatch entry nor a
task's new bytes, so it cannot carry `Alloc.RegInv`. `ADispatchSpecRg`: when each range's task also keeps `RegInv`
(`TasksRg`), `dispatch` returns with `APost` and keeps `RegInv`. `adispatchSpecRg_of_poolK` derives it from the end
statement's pool contract (one run of the task over `0..n`: the registry at the return is the task's, at its entry the
dispatcher's). A caller applies it by `adispatchRg_step` and builds `TasksRg` from its task's contract by `tasksRg_of`.
-/

namespace X86.Pilot.DispatchAllocRg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.PoolBridge
open X86.End (dispatchLabel stackWin TaskEntry PoolContractK)

@[expose] public section

variable [AllocModel]

section
variable [XHost]

/-- **The task's contract on every range, keeping `RegInv`.** -/
def TasksRg (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m →
    Spec (callOf m) (TaskInA F m s e) (fun m1 m1' ↦ TaskOutA F m s e m1 m1' ∧ (RegInv m1.dmem → RegInv m1'.dmem))

/-- **At `dispatch`'s entry**: `APre` and the tasks keeping `RegInv`. -/
structure APreRg (D : Nat) (F : Family) (m : MachineData) : Prop where
  toAPre : APre D F m
  rg : TasksRg F m

/-- **`dispatch`'s contract for allocating families keeping the registry's invariant.** -/
def ADispatchSpecRg (D : Nat) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (APreRg D F)
    (fun m m' ↦ APost D F m m' ∧ (RegInv m.dmem → RegInv m'.dmem))

/-- **`TasksRg` from a task's Program theorem** at `call`. -/
theorem tasksRg_of {F : Family} {m : MachineData} {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
    (h : Spec (callOf m) TP fun m1 m1' ↦ TQ m1 m1' ∧ (RegInv m1.dmem → RegInv m1'.dmem))
    (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskInA F m s e m1 → TP m1)
    (hQ : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskInA F m s e m1 → TQ m1 m1' → TaskOutA F m s e m1 m1') :
    TasksRg F m :=
  fun s e hs he m1 hm1 ↦ Eventually.mono (h m1 (hP s e m1 hs he hm1)) fun _ ⟨h1, h2, h3, h4⟩ ↦
    ⟨h1, h2, hQ s e m1 _ hs he hm1 h3, h4⟩

/-- `TasksRg` gives `TasksA`. -/
theorem TasksRg.toA {F : Family} {m : MachineData} (h : TasksRg F m) : TasksA F m :=
  fun s e hs he m1 hm1 ↦ Eventually.mono (h s e hs he m1 hm1) fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

/-- **A call of `dispatch`** with an allocating family keeping `RegInv`: as `adispatch_step`, the continuation also
gets `RegInv` at the return from `RegInv` at the call. -/
theorem adispatchRg_step {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} (hd : ADispatchSpecRg D) (F : Family)
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : APreRg D F st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange base size (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (hM : ∀ p ∈ ws, ∀ j < 8, (st.data.dmem.get? (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      APost D F st.data st'.data → (RegInv st.data.dmem → RegInv st'.data.dmem) → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st :=
  CallFrame.step (X := AX D F st.data) hcf hpc (hd F) hP (fun _ hq ↦ ⟨hq.1.2.1, hq.1.2.2.2⟩)
    (fun p hp j hj hx ↦ by
      rcases hx with h | h | h | h
      · exact hX p hp j hj (.inl h)
      · exact hX p hp j hj (.inr (.inl h))
      · exact hX p hp j hj (.inr (.inr h))
      · have hm := hM p hp j hj
        rw [h] at hm
        exact absurd hm (by decide))
    fun st' hpc' hsp hq hcf' hcs ↦ cont st' hpc' hsp hq.1 hq.2 hcf' hcs

end

/-! ## From the pool's contract -/

section
variable [XHost] {Dp D : Nat}

/-- The task's run over `0..n` keeping `RegInv`, as `PoolContractK`'s `TQ`. -/
def RunQRg (F : Family) (m m2 : MachineData) : Prop :=
  RunQA (Dp := Dp) F m m2 ∧ (RegInv m.dmem → RegInv m2.dmem)

/-- `APreRg` gives the task's contract from every entry `PoolContractK` may use. -/
theorem taskRg_of_pre (hD : Dp ≤ D) {F : Family} {m : MachineData} (hm : APreRg D F m) (hn : reg m .rdi ≠ 0) :
    Spec (Int64.ofBitVec (reg m .rsi)) (TaskEntryK Dp m) (fun _ m2 ↦ RunQRg (Dp := Dp) F m m2) := fun m1 he ↦ by
  have hst := hm.toAPre.stack
  have hS := hst.1
  have h8 := hst.2.1
  obtain ⟨hlo, hhi⟩ := entry_bounds (by omega) hst he.toEntry
  have hin := taskIn_of_entry hD hst hm.toAPre.apart he.toEntry
  have hl : live m1.dmem = live m.dmem :=
    PoolBridge.live_eq hm.toAPre fun p hp ↦ entry_mem (by omega) hst he.toEntry (by omega)
  have hS1 : F.S ≤ (rspOf m1).toNat := by omega
  have hra : Apart (stackWin F.S m1) (F.S + 8) base size := by
    have hw := hm.toAPre.winReg
    unfold Apart stackWin at *
    rw [toNat_below hS] at hw
    rw [toNat_below hS1]
    omega
  exact Eventually.mono (hm.rg 0 (nOf m) (nOf_pos hn) (Nat.le_refl _) m1 ⟨hin, hra, fun q _ ↦ congrFun hl q⟩)
    fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ⟨m1, he, h3⟩, fun hr ↦
      h4 (Reg0Alloc.regInv_same hr (fun q ↦ congrFun hl q) he.kept)⟩

/-- **`ADispatchSpecRg` from the end statement's pool contract**, for any `D` at least the pool's stack. -/
theorem adispatchSpecRg_of_poolK (hpool : PoolContractK Dp) (hD : Dp ≤ D) : ADispatchSpecRg D := fun F ↦
  Spec.post (hpool (APreRg D F) (RunQRg (Dp := Dp) F)
    (fun _ hm ↦ ⟨StackOk.le hm.toAPre.stack (by omega), hm.toAPre.df⟩)
    fun _ hm hn ↦ taskRg_of_pre hD hm hn) fun m m' hm ⟨hq, hwk⟩ ↦ by
    have hst := hm.toAPre.stack
    have hS := hst.1
    have h8 := hst.2.1
    have hWin : ∀ p, ¬ ((rspOf m).toNat - (D + F.S) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8) →
        ¬ InRange (stackWin Dp m) Dp p := fun p hp hin ↦ by
      have := (inWin (by omega) (by omega)).mp hin
      omega
    by_cases h0 : reg m .rdi = 0
    · have hz := hq.1 h0
      have hl : live m'.dmem = live m.dmem := PoolBridge.live_eq hm.toAPre fun p hp ↦ hz p (hWin p hp)
      have hk := kept_zero hz hwk
      refine ⟨⟨AJoined.zero (nOf_zero h0), hz.mono fun p hp ↦ .inr (.inl ?_), fun q _ ↦ congrFun hl q,
        hq.2.2.1, hk, hq.2.2.2⟩, fun hr ↦ Reg0Alloc.regInv_same hr (fun q ↦ congrFun hl q) hk⟩
      have := (inWin (by omega) (by omega)).mp hp
      exact (inWin hS (by omega)).mpr ⟨by omega, by omega⟩
    · obtain ⟨m2, ⟨⟨m1, he, hpost, hw, hrk, hsv⟩, hrg⟩, hag⟩ := hq.2.1 h0
      obtain ⟨hlo, hhi⟩ := entry_bounds (by omega) hst he.toEntry
      have hS1 : F.S ≤ (rspOf m1).toNat := by omega
      have hl1 : live m1.dmem = live m.dmem :=
        PoolBridge.live_eq hm.toAPre fun p hp ↦ entry_mem (by omega) hst he.toEntry (by omega)
      have hl' : live m'.dmem = live m2.dmem := PoolBridge.live_eq hm.toAPre fun p hp ↦ hag p (hWin p hp)
      have hin := taskIn_of_entry hD hst hm.toAPre.apart he.toEntry
      have hnew : ∀ p, m1.dmem.get? p = none →
          ¬ ((rspOf m).toNat - Dp ≤ p.toNat ∧ p.toNat < (rspOf m).toNat) := fun p hp hp' ↦ by
        have hs : (m.dmem.get? p).isSome := stack_at hst (by omega) (by omega)
        have := he.kept p hs
        rw [hp] at this
        exact absurd this (by decide)
      -- data memory of the task's return is data memory at `dispatch`'s
      have hk2 : Kept m2.dmem m'.dmem := fun p hp ↦ by
        by_cases hpw : InRange (stackWin Dp m) Dp p
        · have := (inWin (by omega) (by omega)).mp hpw
          exact hwk p hpw (stack_at hst (by omega) (by omega))
        · rw [hag p hpw]; exact hp
      refine ⟨⟨?_, fun p hp ↦ ?_, fun q hq' ↦ ?_, hq.2.2.1, ?_, hq.2.2.2⟩, fun hr ↦
        Reg0Alloc.regInv_same (hrg hr) (fun q ↦ congrFun hl' q) hk2⟩
      · refine AJoined.one (nOf_pos h0) ⟨hin, ?_, fun q _ ↦ congrFun hl1 q⟩ ⟨hpost, hw, hrk, hsv⟩
          (fun p hp ↦ hag p fun hin' ↦ ?_) fun p hp ↦ ?_
        · have hw' := hm.toAPre.winReg
          unfold Apart stackWin at *
          rw [toNat_below hS] at hw'
          rw [toNat_below hS1]
          omega
        · have := (inWin (by omega) (by omega)).mp hin'
          exact hm.toAPre.apart p ((inWin hS (by omega)).mpr ⟨by omega, by omega⟩) (.inr hp)
        · have hn := hnew p hp.1
          refine ⟨hag p fun h ↦ hn ?_, ?_, congrFun hl' p⟩
          · have := (inWin (by omega) (by omega)).mp h
            omega
          · rw [← entry_mem (by omega) hst he.toEntry (by omega)]
            exact hp.1
      · have hW : ¬ ((rspOf m).toNat - (D + F.S) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat) :=
          fun h ↦ hp (.inr (.inl ((inWin hS (by omega)).mpr ⟨h.1, by omega⟩)))
        have he1 := entry_mem (by omega) hst he.toEntry (p := p) (by omega)
        rw [hag p fun h ↦ hW (by have := (inWin (by omega) (by omega)).mp h; omega), hw p fun h ↦ ?_, he1]
        rcases h with h | h | h | h
        · exact hp (.inl h)
        · exact hW (by have := (inWin hS1 (by omega)).mp h; omega)
        · exact hp (.inr (.inr (.inl h)))
        · rw [he1] at h
          exact hp (.inr (.inr (.inr h)))
      · rw [hl', hrk q (he.kept q hq'), hl1]
      · exact kept_of_run hD hst he.toEntry hsv.2.1 hag hwk

end

end

end X86.Pilot.DispatchAllocRg
