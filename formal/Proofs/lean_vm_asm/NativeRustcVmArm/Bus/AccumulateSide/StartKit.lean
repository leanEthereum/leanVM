module

public import NativeRustcVmArm.Bus.AccumulateSide.CallKit
public import NativeRustcVmArm.Bus.AccumulateSide.Facts
public import NativeRustcVm.Tables.Same

/-! Framework-to-table handoff for the pinned cubic accumulator. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym
open NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout NativeVm.Model

@[expose] public section

/-- The state at `b21`, before reading the table placement count. -/
def frameworkSlots : List (Sym × Nat) :=
  [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26),
    (.load 0 168 8, 27), (.reg .X29, 28), (.reg .X22, 29),
    (.reg .X20, 7), (.reg .X21, 6), (.reg .X24, 2), (.reg .X25, 3),
    (.reg .X27, 13), (.reg .X28, 14), (.reg .X4, 4), (.reg .X19, 12),
    (.load 0 96 8, 12), (.load 0 104 8, 2), (.load 0 112 8, 13), (.load 0 136 8, 1),
    (.load 0 144 8, 5), (.load 0 40 8, 0)]

/-- The framework's known sum and selector sum, with the original call operands. -/
def frameworkValues (SL : BusLayoutW) (m0 : MachineData) : Nat → UInt64
  | 24 => (kn SL m0 (cK SL m0)).c0
  | 25 => (kn SL m0 (cK SL m0)).c1
  | 26 => (kn SL m0 (cK SL m0)).c2
  | 27 => (onF SL m0 SL.framework.size).c0
  | 28 => (onF SL m0 SL.framework.size).c1
  | 29 => (onF SL m0 SL.framework.size).c2
  | i => sv m0 i

abbrev FrameworkReady [Kraken.Labels] (SL : BusLayoutW) (m0 m : MachineData) : Prop :=
  St m0 (frameworkValues SL m0) frameworkSlots m

/-- In the nonempty known sum, the original register arguments are spilled before the first call. -/
def knownCarry : List (Sym × Nat) :=
  [(.reg .X23, 18), (.reg .X29, 14), (.reg .X27, 8),
    (.load 0 160 8, 6), (.load 0 168 8, 7), (.load 0 128 8, 3),
    (.load 0 104 8, 2), (.load 0 96 8, 12), (.load 0 112 8, 13),
    (.load 0 136 8, 1), (.load 0 144 8, 5), (.load 0 40 8, 0), (.load 0 152 8, 4)]

def knownBeta : List (Sym × Nat) := [(.load 0 88 8, 37), (.load 0 80 8, 38), (.load 0 120 8, 39)]

def knownRegs : List (Sym × Nat) := [(.reg .X21, 40), (.reg .X19, 41), (.reg .X20, 42)]

def knownFirstSlots : List (Sym × Nat) :=
  knownCarry ++ [(.reg .X26, 17), (.reg .X22, 19)] ++ knownBeta ++ knownRegs

def knownValues (SL : BusLayoutW) (m0 : MachineData) (j : Nat) : Nat → UInt64
  | 37 => (betaA m0).c0 | 38 => (betaA m0).c1 | 39 => (betaA m0).c2
  | 40 => (kn SL m0 j).c0 | 41 => (kn SL m0 j).c1 | 42 => (kn SL m0 j).c2
  | i => frameworkValues SL m0 i

/-- The known sum and original arguments live here at `b9` and `b14`. -/
def onesSlots : List (Sym × Nat) :=
  [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26),
    (.reg .X26, 17), (.reg .X23, 18),
    (.reg .X20, 7), (.reg .X21, 6), (.reg .X24, 2), (.reg .X25, 3),
    (.reg .X27, 13), (.reg .X28, 14), (.reg .X4, 4), (.reg .X19, 12),
    (.load 0 96 8, 12), (.load 0 104 8, 2), (.load 0 112 8, 13), (.load 0 136 8, 1),
    (.load 0 144 8, 5), (.load 0 40 8, 0), (.load 0 152 8, 4)]

abbrev OnesReady [Kraken.Labels] (SL : BusLayoutW) (m0 m : MachineData) : Prop :=
  St m0 (frameworkValues SL m0) onesSlots m

/-- A framework step may change its stack, not the forms array. -/
theorem keep_forms [Kraken.Labels] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
    {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}
    (h : Pre L rows bl Fm SL m0) {d d' : DataMem}
    (hs : SameOutside d d' (InRange (stackBelow m0 N) N))
    (hG : FormsAt d m0.regs.X1.toBitVec Fm) : FormsAt d' m0.regs.X1.toBitVec Fm := by
  have ho := (h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1
  have he : Same d d' m0.regs.X1.toBitVec formsBytes :=
    Same.of_sameOutside hs fun _ hj ↦ not_inRange_of_apart ho.2 ho.1.2 (Bus.stack_noWrap h.stack) hj
  refine ⟨hG.size, hG.row_size, fun t ht s hsi ↦ ?_⟩
  have hr := hG.row_size t ht
  have ht' : t < 6 := by simpa only [hG.size, nTables_eq_six] using ht
  exact NativeRustcVm.Tables.FormBufAt.of_same (hG.forms t ht s hsi)
    (he.sub (by rw [formsBytes, nTables_eq_six, show formBufBytes = 7912 by decide]; omega))

/-- Confine framework block writes to the entry's stack. -/
theorem frameworkWrites [Kraken.Labels] {m0 m m' : MachineData} {A : Nat}
    {rs : List (BitVec 64 × Nat)} {S : SState} (hS : StackOk m0 N)
    (hm : Match (Env.ofMachine m ((base m0 F, F + A) :: rs)) S m')
    (hwf : (Env.ofMachine m ((base m0 F, F + A) :: rs)).WF) (hw : wrOk S = true) :
    SameOutside m.dmem m'.dmem (InRange (stackBelow m0 N) N) :=
  NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun q hq ↦ by
    obtain ⟨w, hw', b, sz, hb, h1, h2⟩ := hq
    have hw'' := List.all_eq_true.mp hw w hw'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw''
    have ⟨hr, hle⟩ := hw''
    rw [hr] at hb
    cases hb
    have hf : F ≤ N := by decide
    have hn : N ≤ m0.regs.SP.toNat := hS.2.1
    rw [base_toNat (show F ≤ m0.regs.SP.toNat by omega)] at h1 h2
    rw [Sym.inRange_iff (Bus.stack_noWrap hS)]
    change (base m0 N).toNat ≤ q.toNat ∧ q.toNat < (base m0 N).toNat + N
    rw [base_toNat hn]
    have : F = 368 := rfl
    omega

theorem sameLocalCall {m0 m m' : MachineData} {N' o : Nat} (hS : StackOk m0 N)
    (hsp : m.regs.SP.toBitVec = base m0 F) (hle : F + N' ≤ N) (ho : o + 24 ≤ F)
    (hw : Changes m m' N' (frameWord m0 o) 24) :
    SameOutside m.dmem m'.dmem (InRange (stackBelow m0 N) N) :=
  NativeRustcVm.SameOutside.mono hw fun _ hq ↦
    hq.elim (Bus.inRange_local hS.2.1 (by decide) ho)
      (Bus.inRange_callee hS.2.1 hsp hle)

/-- The four expressions shared by the inlined selector setup sites. -/
def selectorCount (n s : Sym) : Sym :=
  .ite (.cmp .ult .W64 n s) (.lit 0) (.bin .sub .W64 n s)

def selectorIndex (i s : Sym) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 s (.lit 63))) (.not (.cmp .eq .W64 s (.lit 63))))
    (.lit 0) (.bin .lsrv .W64 i s)

def selectorSuffix (n a s : Sym) : Sym :=
  .ite (.cmp .ult .W64 n s) (.lit 8) (.bin .add .W64 (.bin .mul .W64 s (.lit 24)) a)

structure SelectorArgs (m0 m : MachineData) (o : Nat) (p : LeanVM.Protocol.Verifier.Placement) : Prop where
  out : m.regs.X0.toBitVec = frameWord m0 o
  count : m.regs.X1.toNat = (stackArg m0 48).toNat - p.variableCount
  index : m.regs.X2.toNat = p.index >>> p.variableCount
  point : m.regs.X3.toBitVec = if (stackArg m0 48).toNat < p.variableCount then 8#64
    else (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * p.variableCount)
  length : m.regs.X4.toNat = (stackArg m0 48).toNat - p.variableCount

theorem selectorArgs [Kraken.Labels] {m0 m : MachineData} {o : Nat}
    {env : Env} {S : SState} (hm : Match env S m) {n a s i : Sym}
    {p : LeanVM.Protocol.Verifier.Placement}
    (hn : (n.eval env).toNat = (stackArg m0 48).toNat)
    (ha : a.eval env = (stackArg m0 40).toBitVec)
    (hs : (s.eval env).toNat = p.variableCount) (hi : (i.eval env).toNat = p.index)
    (h0 : m.regs.X0.toBitVec = frameWord m0 o)
    (h1 : S.reg .X1 = some (selectorCount n s))
    (h2 : S.reg .X2 = some (selectorIndex i s))
    (h3 : S.reg .X3 = some (selectorSuffix n a s))
    (h4 : S.reg .X4 = some (selectorCount n s)) :
    SelectorArgs m0 m o p := by
  have hcnt : ((selectorCount n s).eval env).toNat =
      (stackArg m0 48).toNat - p.variableCount := by
    rw [selectorCount, ev_satSub, hn, hs]
  have hidx : ((selectorIndex i s).eval env).toNat = p.index >>> p.variableCount := by
    rw [selectorIndex, ev_shr, hi, hs]
  have hptr : (selectorSuffix n a s).eval env = if (stackArg m0 48).toNat < p.variableCount then
      8#64 else (stackArg m0 40).toBitVec + BitVec.ofNat 64 (24 * p.variableCount) := by
    rw [selectorSuffix, ev_above _ n a s (.lit 8) rfl, hn, ha, hs]
  exact ⟨h0,
    (congrArg BitVec.toNat (hm.regs .X1 _ h1)).trans hcnt,
    (congrArg BitVec.toNat (hm.regs .X2 _ h2)).trans hidx,
    (hm.regs .X3 _ h3).trans hptr,
    (congrArg BitVec.toNat (hm.regs .X4 _ h4)).trans hcnt⟩

theorem slotValue [Kraken.Labels] {rs : List (BitVec 64 × Nat)} {m : MachineData} {V : Nat → UInt64}
    {D : List (Sym × Nat)} (h : Holds rs V D m) {s : Sym} {i : Nat} (hi : (s, i) ∈ D) :
    UInt64.ofBitVec (s.eval (Env.ofMachine m rs)) = V i := h _ hi

theorem slotBits [Kraken.Labels] {rs : List (BitVec 64 × Nat)} {m : MachineData} {V : Nat → UInt64}
    {D : List (Sym × Nat)} (h : Holds rs V D m) {s : Sym} {i : Nat} (hi : (s, i) ∈ D) :
    s.eval (Env.ofMachine m rs) = (V i).toBitVec := by
  have e := congrArg UInt64.toBitVec (slotValue h hi)
  rwa [UInt64.toBitVec_ofBitVec] at e

theorem narrowDesc [Kraken.Labels] {rs : List (BitVec 64 × Nat)} {m : MachineData} {V : Nat → UInt64}
    {D E : List (Sym × Nat)} (h : Holds rs V D m) (he : E.all (D.contains ·) = true) :
    Holds rs V E m :=
  fun p hp ↦ h p (List.contains_iff_mem.mp (List.all_eq_true.mp he p hp))

abbrev fwAddress (m0 : MachineData) : BitVec 64 := m0.regs.X7.toBitVec + 16#64

abbrev fwRegions (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0 F, F), (fwAddress m0, 48)]

theorem wfFramework [Kraken.Labels] {m0 m : MachineData} {L : LayoutW} {rows : Array Nat}
    {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}
    (h : Pre L rows bl Fm SL m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (fwRegions m0)).WF := by
  have hr := (h.inputOk (m0.regs.X7.toBitVec, busLayoutBytes) (by simp [inputs])).1
  have hw : busLayoutBytes = 968 := rfl
  have hn := hr.1.2
  change m0.regs.X7.toBitVec.toNat + busLayoutBytes ≤ 2 ^ 64 at hn
  rw [hw] at hn
  have ha : (fwAddress m0).toNat = m0.regs.X7.toBitVec.toNat + 16 :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  refine Bus.wf_frame2 h.stack (show F ≤ N by decide) hk ⟨?_, ?_⟩ ?_
  · intro j hj
    change (m0.dmem.get? ((m0.regs.X7.toBitVec + BitVec.ofNat 64 16) + BitVec.ofNat 64 j)).isSome
    rw [NativeRustcVm.addr_add_add]
    exact hr.1.1 _ (by change 16 + j < busLayoutBytes; rw [hw]; omega)
  · unfold NoWrap
    rw [ha]
    omega
  · have hd := hr.2
    change (m0.regs.X7.toBitVec.toNat + busLayoutBytes ≤ (stackBelow m0 N).toNat ∨
      (stackBelow m0 N).toNat + N ≤ m0.regs.X7.toBitVec.toNat) at hd
    change ((fwAddress m0).toNat + 48 ≤ (stackBelow m0 N).toNat ∨
      (stackBelow m0 N).toNat + N ≤ (fwAddress m0).toNat)
    rw [hw] at hd
    rw [ha]
    omega

theorem matchFramework [Kraken.Labels] {m0 m : MachineData} (h : StackOk m0 N)
    (hsp : m.regs.SP.toBitVec = base m0 F)
    (ha : m.regs.X23 = sv m0 18) : Match (Env.ofMachine m (fwRegions m0)) sW m := by
  have hb : (m.regs.getXReg .X23).toBitVec = fwAddress m0 := by
    change m.regs.X23.toBitVec = _
    rw [ha]
    change (m0.regs.X7 + 16).toBitVec = _
    rw [UInt64.toBitVec_add]
    rfl
  refine match_ofMachine (sregions := [(368, true), (48, false)]) (regions := fwRegions m0)
    ⟨rfl, fun _ ↦ Bus.base_aligned h (by decide) rfl, rfl, nofun, trivial⟩
    ?_ ⟨by simpa [Sym.eval, fwRegions] using hb, trivial⟩ trivial trivial trivial
  rw [hsp]
  simp [Sym.eval, fwRegions]

theorem frameworkWords [Kraken.Labels] {m0 m : MachineData} {L : LayoutW} {rows : Array Nat}
    {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}
    (h : Pre L rows bl Fm SL m0) (hf : Fr m0 F N slots keep (outs m0) m)
    {j : Nat} (hj : j < SL.framework.size) :
    ((Sym.load 1 (16 * j) 8).eval (Env.ofMachine m (fwRegions m0))).toNat =
      SL.framework[j].variableCount ∧
    ((Sym.load 1 (16 * j + 8) 8).eval (Env.ofMachine m (fwRegions m0))).toNat =
      SL.framework[j].index := by
  obtain ⟨hs, hi, hsw, hiw⟩ := fw_p h hj
  have hj' : j < 3 := Nat.lt_of_lt_of_le hj (fw_le h)
  have hp : (m0.regs.X7.toBitVec, busLayoutBytes) ∈ inputs m0 bl.length := by simp [inputs]
  have ww (o : Nat) (ho : 16 + o + 8 ≤ 968) :
      ((Sym.load 1 o 8).eval (Env.ofMachine m (fwRegions m0))).toNat =
      (NativeRustcVm.wordOf m0.dmem (m0.regs.X7.toBitVec + BitVec.ofNat 64 (16 + o))).toNat := by
    change ((Env.ofMachine m (fwRegions m0)).load 1 o 8).toNat = _
    rw [load_eq_wordOf, UInt64.toNat_toBitVec]
    change (NativeRustcVm.wordOf m.dmem ((m0.regs.X7.toBitVec + BitVec.ofNat 64 16) +
      BitVec.ofNat 64 o)).toNat = _
    rw [NativeRustcVm.addr_add_add, word_in h hf hp (by exact ho)]
  refine ⟨?_, ?_⟩
  · rw [ww _ (by omega), hsw, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hs]
  · rw [ww _ (by omega), show 16 + (16 * j + 8) = 24 + 16 * j by omega,
      hiw, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hi]

theorem callFwSelector [Host] {m0 m : MachineData} {L : LayoutW} {rows : Array Nat}
    {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}
    (h : Pre L rows bl Fm SL m0)
    (he : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {j : Nat} (hj : j < SL.framework.size) {ds : List Directive} {i : Nat}
    {S : SState} (hp : ds.IsInfixAt Host.prog i)
    (hrun : exec ds sW = some (S, .call NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel))
    (hsp : S.sp = .ptr 0 0) (hw : wrOk S = true)
    (h0 : S.reg .X0 = some (.ptr 0 224))
    (h1 : S.reg .X1 = some (selectorCount (.reg .X28) (.load 1 (16 * j) 8)))
    (h2 : S.reg .X2 = some (selectorIndex (.load 1 (16 * j + 8) 8) (.load 1 (16 * j) 8)))
    (h3 : S.reg .X3 = some (selectorSuffix (.reg .X28) (.reg .X27) (.load 1 (16 * j) 8)))
    (h4 : S.reg .X4 = some (selectorCount (.reg .X28) (.load 1 (16 * j) 8)))
    {V : Nat → UInt64} {D E : List (Sym × Nat)} (hf : St m0 V D m)
    (hD : D.all (fun loc ↦ loc0 loc.1) = true)
    (hE : E.all (fun loc ↦ loc0 loc.1) = true)
    (hv18 : V 18 = sv m0 18)
    (htrack : trackOk [368, 48] S (D ++ [(.ptr 1 0, 18)]) E = true)
    (hcall : E.all (fun loc ↦ callOk 224 24 loc.1) = true)
    (hptr : m.regs.X23 = sv m0 18) (hpn : m.regs.X28 = stackArg m0 48)
    (hpa : m.regs.X27 = stackArg m0 40)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm)
    {R : MachineState → Prop}
    (cont : ∀ st, St m0 V E st →
      NativeRustcVm.EWAt st.dmem (frameWord m0 224) (sel SL m0 j) →
      FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (i + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hwf := wfFramework h hf.fr.kept
  have hm := matchFramework h.stack hf.fr.sp hptr
  have ⟨hs, hi⟩ := frameworkWords h hf.fr hj
  have hd : Holds (fwRegions m0) V (D ++ [(.ptr 1 0, 18)]) m := by
    refine Holds.append (St.lift hf hD 0 [(fwAddress m0, 48)]) ?_
    intro p hp
    have hp' := List.mem_singleton.mp hp
    subst p
    unfold tval
    rw [hv18]
    simp only [Sym.eval, Env.base_ofMachine_eq, fwRegions, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    change UInt64.ofBitVec (m0.regs.X7.toBitVec + 16#64) = m0.regs.X7 + 16
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add]
    rfl
  refine St.run h.stack (A := 0) (rs := [(fwAddress m0, 48)]) (sz := [368, 48]) rfl
    hp hrun hf.fr hd hwf hm hsp hw (D' := E) (E := []) (by simpa only [List.append_nil] using hE)
    htrack (fun _ _ _ hp ↦ nomatch hp) fun st hm' hpc hst ↦ ?_
  have hst' : St m0 V E st.data := by simpa only [List.append_nil] using hst
  have hn : ((Sym.reg .X28).eval (Env.ofMachine m (fwRegions m0))).toNat =
      (stackArg m0 48).toNat := by change m.regs.X28.toNat = _; rw [hpn]
  have ha : (Sym.reg .X27).eval (Env.ofMachine m (fwRegions m0)) = (stackArg m0 40).toBitVec := by
    change m.regs.X27.toBitVec = _
    rw [hpa]
  have hout : st.data.regs.X0.toBitVec = frameWord m0 224 := hm'.regs .X0 _ h0
  have hargs := selectorArgs hm' hn ha hs hi hout h1 h2 h3 h4
  refine St.eqLocalFrame h he hst' (by decide) SL.framework[j] hcall hpc
    hargs.out hargs.count hargs.index hargs.point hargs.length fun m' hf' hv hc ↦ ?_
  have hfG := keep_forms h (frameworkWrites h.stack hm' hwf hw) hG
  have hG' := keep_forms h (sameLocalCall h.stack hst'.fr.sp le_ee (by decide) hc) hfG
  apply cont m' hf' _ hG'
  simpa [sel, fsel, Array.getD_eq_getD_getElem?, hj] using hv

end
end NativeRustcVmArm.Bus.AccumulateSide
