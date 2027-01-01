module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Common
public import NativeRustcVmArm.Bus.BusLayout.Model
public import NativeRustcVm.Bus.SideFits
public import Bridge.NativeRustcVmArm.Code.Vm.Kpow.Names

/-! Callee preconditions and side layouts shared across the bus-balance frame. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

/-- A side's blocks in the layout. -/
@[expose] def sideOf (L : LayoutW) (side : Nat) : Array BusBlockW :=
  if side = 0 then L.push else if side = 1 then L.pull else L.count

/-- The layout's sides are the data's blocks at its rows. -/
theorem sideOf_eq {L : LayoutW} {rows : Array Nat}
    (hb : busBlocks L.tableLogHeights rows = (L.push, L.pull, L.count)) (side : Nat) :
    ((sideBlocks side).map (blockW L.tableLogHeights rows)).toArray = sideOf L side := by
  rw [busBlocks_eq] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨h0, h1, h2⟩ := hb
  unfold sideOf sideBlocks
  split
  · exact h0
  · split
    · exact h1
    · exact h2

/-- A side's layout has a placement per block. -/
theorem tables_size {L : LayoutW} {rows : Array Nat}
    (hb : busBlocks L.tableLogHeights rows = (L.push, L.pull, L.count)) (fw : Array Nat)
    (side : Nat) : (busLayout fw (sideOf L side)).tables.size = (sideBlocks side).length := by
  rw [← sideOf_eq hb side, BusLayout.busLayout_tables]
  simp

/-- Placements over bytes that stayed the same. -/
theorem PlacementsAt.of_same {d d' : Mem 64} {a : BitVec 64} {N : Nat}
    {ps : Array LeanVM.Protocol.Verifier.Placement} (h : PlacementsAt d a N ps)
    (hs : Same d d' a (8 + NativeRustcVm.Bus.placementBytes * N)) : PlacementsAt d' a N ps := by
  obtain ⟨hle, hw, hp⟩ := h
  refine ⟨hle, WordAt.of_same hw hs (by unfold NativeRustcVm.Bus.placementBytes; omega),
    fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp i hi
  have hk : 8 + NativeRustcVm.Bus.placementBytes * i + 16 ≤
      8 + NativeRustcVm.Bus.placementBytes * N := by
    unfold NativeRustcVm.Bus.placementBytes; omega
  have hs' := hs.sub (o := 8 + NativeRustcVm.Bus.placementBytes * i) (k := 16) hk
  exact ⟨h1, h2, WordAt.of_same h3 hs' (by omega),
    WordAt.of_same h4 (hs'.sub (o := 8) (k := 8) (by omega)) le_rfl⟩

/-- **A side's layout** over bytes that stayed the same. -/
theorem BusLayoutWAt.of_same {d d' : Mem 64} {a : BitVec 64} {SL : BusLayoutW}
    (h : BusLayoutWAt d a SL) (hs : Same d d' a busLayoutBytes) : BusLayoutWAt d' a SL := by
  have hb : busLayoutBytes = lit% busLayoutBytes := rfl
  refine ⟨h.depth_lt, WordAt.of_same h.depth hs (by rw [hb]; omega), ?_, ?_⟩
  · exact PlacementsAt.of_same h.framework
      (hs.sub (by unfold NativeRustcVm.Bus.placementBytes; rw [hb]; omega))
  · exact PlacementsAt.of_same h.tables
      (hs.sub (by unfold NativeRustcVm.Bus.placementBytes maxBlocks; rw [hb]))

/-- A slice of `E` elements at their place. -/
theorem slice_of_ewsAt {m : MachineData} {p n : UInt64} {xs : Array EW}
    (h : NativeRustcVm.EWsAt m.dmem p.toBitVec xs.toList) (hn : n.toNat = xs.size) :
    slice m p n = xs := by
  unfold slice
  have := NativeRustcVm.ewsOf_of_ewsAt h
  rw [Array.length_toList] at this
  rw [hn, this]

variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

/-- **A local of the frame** for a callee using `N'` bytes. -/
theorem loc_inOk (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData}
    (hfr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m) {N' : Nat}
    (hle : 7184 + N' ≤ verifyBusBalanceStack) {o n : Nat} (hon : o + n ≤ 7184) :
    InOk m (loc m0 o) n N' :=
  Bus.local_ok (pre_stack h) hle hon hfr.kept hfr.sp

omit [Labels] in
/-- Two disjoint ranges of the frame are apart. -/
theorem loc_apart' {m0 : MachineData} (hS : StackOk m0 verifyBusBalanceStack) {o n o' n' : Nat}
    (h1 : o + n ≤ 7184) (h2 : o' + n' ≤ 7184) (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (loc m0 o) n (loc m0 o') n' := by
  have hN := hS.2.1
  have := N_ge
  unfold Apart
  rw [loc_toNat hS (by omega), loc_toNat hS (by omega)]
  omega

omit [Labels] in
/-- A block's bytes: sixteen. -/
theorem length_blocks (bl : List NativeRustcVm.Data.Block) :
    (bl.flatMap NativeRustcVm.Data.Block.bytes).length = 16 * bl.length :=
  NativeRustcVm.length_flatMap_const (fun b ↦ by
    simp [NativeRustcVm.Data.Block.bytes, NativeRustcVm.Data.natBytes,
      NativeRustcVm.length_wordBytes]) bl

/-- **The layout's bytes** as at the entry. -/
theorem lay_same (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData}
    (hfr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m) :
    Same m0.dmem m.dmem m0.regs.X1.toBitVec layoutBytes :=
  Same.of_sameOutside hfr.same fun j hj hq ↦ by
    have hnw := (pre_layOk h).1.2
    rcases hq with hq | hq | hq | hq
    · exact NativeRustcVm.Apart.not_inRange_add (pre_layOk h).2 hnw (stack_noWrap (pre_stack h))
        hj hq
    · exact NativeRustcVm.Apart.not_inRange_add (pre_layT h) hnw (pre_ts h).footprint.1.2 hj hq
    · exact NativeRustcVm.Apart.not_inRange_add (pre_busL h).symm hnw (pre_bus h).2.1 hj hq
    · exact NativeRustcVm.Apart.not_inRange_add (pre_clL h).symm hnw (pre_cl h).2.1 hj hq

/-- **A local of the frame** is apart from the read-only data. -/
theorem loc_rodataApart (h : VerifyBusBalancePre a s0 L pub m0) {o n : Nat} (hon : o + n ≤ 7184) :
    RodataApart (loc m0 o) n := fun t ↦ by
  have hS := pre_stack h
  have hap := ((pre_ro h) t).2.2
  have hN := hS.2.1
  have hstk : (stackBelow m0 verifyBusBalanceStack).toNat = m0.regs.SP.toNat - 11760 := by
    rw [Sumcheck.toNat_stackBelow hN, N_eq]
  rw [N_eq] at hap hN hstk
  have hl := m0.regs.SP.toNat_lt
  unfold NativeRustcVm.Apart at hap ⊢
  rw [loc_toNat hS (by omega)]
  omega

/-- **The read-only data's item** for a callee: readable, apart from its stack and the bus. -/
theorem ro_ok (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData}
    (hfr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m) {N' : Nat}
    (hle : 7184 + N' ≤ verifyBusBalanceStack) (it : NativeRustcVm.Data.Item) :
    NativeRustcVm.BytesAt m.dmem (NativeRustcVmArm.rodataAddr it) it.bytes ∧
      InOk m (NativeRustcVmArm.rodataAddr it) it.bytes.length N' ∧
      Apart m0.regs.X3.toBitVec busBytes (NativeRustcVmArm.rodataAddr it) it.bytes.length := by
  have hR := Fr.rodataAt hfr (pre_ro h) (pre_stack h).2.1 hle fun t i hi hq ↦ by
    rcases hq with hq | hq | hq
    · exact rodataApart_out (pre_tR h) (pre_ro h) (pre_ts h).footprint.1.2 t i hi hq
    · exact rodataApart_out (pre_busR h) (pre_ro h) (pre_bus h).2.1 t i hi hq
    · exact rodataApart_out (pre_clR h) (pre_ro h) (pre_cl h).2.1 t i hi hq
  obtain ⟨hb, hnw, hap⟩ := hR it
  exact ⟨hb, ⟨⟨hb.mapped, hnw⟩, hap⟩, pre_busR h it⟩

omit [Labels] in
/-- A word the frame holds at `o` is the stack argument `o`. -/
theorem stackArg_of {m : MachineData} (hsp : m.regs.SP.toBitVec = base m0 7184) {o : Nat}
    {v : UInt64} (hw : NativeRustcVm.WordAt m.dmem (loc m0 o) v) : stackArg m o = v := by
  unfold stackArg
  rw [hsp]
  exact NativeRustcVm.wordOf_of_wordAt hw

/-- **A word a block wrote** at the frame's byte `o`. -/
theorem frame_write {m st : MachineData} {S : SState}
    (hm : Match (Env.ofMachine m [(base m0 7184, 7184)]) S st) {o : Nat} (ho : o + 8 ≤ 7184)
    {v : Sym} (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)) :
    NativeRustcVm.WordAt st.dmem (loc m0 o)
      (UInt64.ofBitVec (v.eval (Env.ofMachine m [(base m0 7184, 7184)]))) :=
  Transcript.wordAt_write hm rfl ho hw

end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {m0 : MachineData}

/-- **`kpow(n)`** from the frame. -/
theorem kpow_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hkp : Spec (Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel ∧ retOf st.data = next)
    {n : Nat} (x0 : st.data.regs.X0.toNat = n)
    (cont : ∀ d, Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) d →
      d.regs.X0 = gpowK n →
      SameOutside st.data.dmem d.dmem (InRange (stackBelow st.data kpowStack) kpowStack) →
      Kept st.data.dmem d.dmem →
      (∀ r, calleeSaved r = true → d.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  refine Fr.callSpec fr (pre_stack h).2.1 le_kpow keep_callee slots_le (outs_not_frame h) hkp hpc
    (fr.stackOk (pre_stack h) rfl le_kpow) (fun d q ↦ ⟨fun x hx ↦ q.2.1 x (by
      intro hq; exact hx (.inl hq)), q.2.2⟩)
    fun d hf q hr ↦ ?_
  exact cont d hf (x0 ▸ q.1) q.2.1 q.2.2.2.2 hr

end

end NativeRustcVmArm.Bus.VerifyBusBalance
