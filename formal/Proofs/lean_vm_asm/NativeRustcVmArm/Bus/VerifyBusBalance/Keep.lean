module

public import NativeRustcVmArm.Bus.VerifyBusBalance.FrameKeep
public import NativeRustcVmArm.Bus.VerifyBusBalance.Acc
public import NativeRustcVmArm.Bus.VerifyBusBalance.SidesExec

/-! Confinement and preserved local bytes for the ARM side blocks. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

@[expose] public section

abbrev sideRegions (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)]
abbrev sideEnv (m0 m : MachineData) : Env := Env.ofMachine m (sideRegions m0)
abbrev StackWrite (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (stackBelow m0 verifyBusBalanceStack) verifyBusBalanceStack q
abbrev BusWrite (m0 : MachineData) (o n : Nat) (q : BitVec 64) : Prop :=
  InRange (off m0.regs.X3.toBitVec o) n q
abbrev SideWrite (m0 : MachineData) (q : BitVec 64) : Prop :=
  StackWrite m0 q ∨ BusWrite m0 0 lit% busBytecodePointOff q ∨ BusWrite m0 lit% busScratchOff lit% formBufBytes q

/-- The shared arguments and unchanged output bytes, tracked relative to the start of the sides. -/
structure SideTrack (m0 : MachineData) (d d' : Mem 64) : Prop where
  frame : KeepIv sharedIv m0 d d'
  mem : Kept d d'
  write : SameOutside d d' (SideWrite m0)

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

theorem side_wf (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData} (hf : Body m0 m) :
    (sideEnv m0 m).WF := by
  have hb := pre_bus h
  exact Bus.wf_frame2 (pre_stack h) N_ge hf.kept
    ⟨busBytes_eq ▸ hb.1, busBytes_eq ▸ hb.2.1⟩ (busBytes_eq ▸ hb.2.2.2.2.1)

/-- Where a side block can write: below the saved registers, or inside a certified bus interval. -/
theorem side_block (h : VerifyBusBalancePre a s0 L pub m0) {m m' : MachineData} (hf : Body m0 m)
    {S S' : SState} (hm : Match (sideEnv m0 m) S m) (hm' : Match (sideEnv m0 m) S' m')
    (hsp : S'.sp = S.sp) {hi lo localMax : Nat} (hhi : hi ≤ lit% busBytes)
    (hwrite : FitsWrites S' localMax hi lo = true) (hle : localMax ≤ 7088 := by decide) : Body m0 m' ∧
      SameOutside m.dmem m'.dmem (fun q ↦ StackWrite m0 q ∨ BusWrite m0 lo (hi-lo) q) := by
  have hS := pre_stack h
  have hwf := side_wf h hf
  have hn := hS.2.1
  have hN := N_ge
  have hnw : m0.regs.X3.toBitVec.toNat + lit% busBytes ≤ 2 ^ 64 := busBytes_eq ▸ (pre_bus h).2.1
  have hw : ∀ w ∈ S'.mem, (w.r = 0 ∧ w.off + w.n ≤ 7088) ∨
      (w.r = 1 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) := by
    intro w hw
    have H := List.all_eq_true.mp hwrite w hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    exact H.imp (fun ⟨hr, hn⟩ ↦ ⟨hr, hn.trans hle⟩) fun ⟨⟨a,b⟩,c⟩ ↦ ⟨a,b,c⟩
  refine ⟨Fr.ofBlockW hf hm hm' hwf rfl hsp nofun rfl hN hn slots_le ?_, ?_⟩
  · intro w hw'
    rcases hw w hw' with ⟨hr, hend⟩ | ⟨hr, _, hend⟩
    · exact .inl ⟨hr, by omega, fun p hp ↦ .inl (by have := (slots_ge p hp).1; omega)⟩
    · refine .inr ⟨by rw [hr]; decide, ?_⟩
      intro b sz hb
      rw [hr] at hb
      change some (m0.regs.X3.toBitVec, lit% busBytes) = some (b,sz) at hb
      cases hb
      exact ⟨by omega, fun i hi' ↦ .inr (.inl (by
        rw [busBytes_eq]; exact NativeRustcVm.inRange_add hi' (by decide)))⟩
  · intro q hq
    apply hm'.sameOutside hwf q
    intro hq'
    apply hq
    obtain ⟨w, hw', b, sz, hb, h1, h2⟩ := hq'
    rcases hw w hw' with ⟨hr, hend⟩ | ⟨hr, hlo, hend⟩
    · rw [hr] at hb
      change some (base m0 7184, 7184) = some (b,sz) at hb
      cases hb
      exact .inl (Bus.frame_inRange hn hN ((Sym.inRange_iff (base_noWrap (by omega))).mpr
        ⟨by omega, by omega⟩))
    · rw [hr] at hb
      change some (m0.regs.X3.toBitVec, lit% busBytes) = some (b,sz) at hb
      cases hb
      have he : (off m0.regs.X3.toBitVec lo).toNat = m0.regs.X3.toBitVec.toNat + lo :=
        NativeRustcVm.toNat_add_ofNat (by omega)
      apply Or.inr
      change InRange (off m0.regs.X3.toBitVec lo) (hi-lo) q
      rw [Sym.inRange_iff (by rw [he]; omega), he]
      omega

/-- A bus window misses another bus window by its offsets. -/
theorem bus_windows_apart (h : VerifyBusBalancePre a s0 L pub m0) {o n o' n' : Nat}
    (h1 : o < busBytes) (h2 : o' < busBytes) (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (off m0.regs.X3.toBitVec o) n (off m0.regs.X3.toBitVec o') n' := by
  have hn : m0.regs.X3.toBitVec.toNat + busBytes ≤ 2 ^ 64 := (pre_bus h).2.1
  unfold Apart
  rw [show (off m0.regs.X3.toBitVec o).toNat = _ from NativeRustcVm.toNat_add_ofNat (by omega),
    show (off m0.regs.X3.toBitVec o').toNat = _ from NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

theorem bus_window_same (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64} {R : BitVec 64 → Prop}
    (hs : SameOutside d d' (fun q ↦ StackWrite m0 q ∨ R q)) {o n : Nat} (ho : o + n ≤ busBytes)
    (hR : ∀ q, R q → ¬BusWrite m0 o n q) : Same d d' (off m0.regs.X3.toBitVec o) n := by
  have hb := pre_bus h
  refine Same.of_sameOutside hs fun i hi hq ↦ ?_
  have hnw := NativeRustcVm.NoWrap.sub hb.2.1 ho
  have hq' := NativeRustcVm.inRange_add (a := off m0.regs.X3.toBitVec o) hi (by unfold NativeRustcVm.NoWrap at hnw; omega)
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange hb.2.2.2.2.1 hb.2.1 (Bus.stack_noWrap (pre_stack h))
      (bus_sub hb.2.1 ho hq') hq
  · exact hR _ hq hq'

theorem bus_window_keep (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64} {o n lo hi : Nat}
    (hs : SameOutside d d' (fun q ↦ StackWrite m0 q ∨ BusWrite m0 lo (hi-lo) q))
    (ho : o < busBytes) (hon : o+n ≤ busBytes) (hh : hi ≤ busBytes) (hlo : lo < busBytes)
    (ha : o+n ≤ lo ∨ hi ≤ o) : Same d d' (off m0.regs.X3.toBitVec o) n := by
  refine bus_window_same h hs hon fun q hq ↦ ?_
  have hb := (pre_bus h).2.1
  rcases Nat.eq_zero_or_pos (hi-lo) with hzero | hpos
  · exact False.elim (Bus.not_inRange_zero _ _ (hzero ▸ hq))
  exact NativeRustcVm.Apart.not_inRange (bus_windows_apart h hlo ho (by omega))
    (NativeRustcVm.NoWrap.sub hb (by omega)) (NativeRustcVm.NoWrap.sub hb hon) hq

/-- A block's narrower bus writes are within the bus output prefix. -/
theorem block_side_write (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64} {lo hi : Nat}
    (hs : SameOutside d d' (fun q ↦ StackWrite m0 q ∨ BusWrite m0 lo (hi-lo) q))
    (hh : hi ≤ lit% busBytecodePointOff) : SameOutside d d' (SideWrite m0) := by
  refine NativeRustcVm.SameOutside.mono hs fun q hq ↦ hq.elim .inl fun hq ↦ .inr (.inl ?_)
  have hb : m0.regs.X3.toBitVec.toNat + lit% busBytes ≤ 2 ^ 64 := busBytes_eq ▸ (pre_bus h).2.1
  rcases Nat.eq_zero_or_pos (hi-lo) with hz | hz
  · rw [hz] at hq; exact False.elim (Bus.not_inRange_zero _ _ hq)
  have e : (off m0.regs.X3.toBitVec lo).toNat = m0.regs.X3.toBitVec.toNat + lo :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  change InRange (off m0.regs.X3.toBitVec lo) (hi-lo) q at hq
  rw [Sym.inRange_iff (by rw [e]; omega), e] at hq
  change InRange (m0.regs.X3.toBitVec + 0#64) lit% busBytecodePointOff q
  rw [BitVec.add_zero, Sym.inRange_iff (by omega)]
  omega

theorem side_callee (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData} (hf : Body m0 m)
    {Nc : Nat} (hh : 7184 + Nc ≤ verifyBusBalanceStack) {q : BitVec 64}
    (hq : InRange (stackBelow m Nc) Nc q) : StackWrite m0 q := by
  have hN := (pre_stack h).2.1
  have hm : Nc ≤ m.regs.SP.toNat := (hf.stackOk (pre_stack h) rfl hh).2.1
  have hspf : m.regs.SP.toNat = m0.regs.SP.toNat - 7184 := by
    rw [← UInt64.toNat_toBitVec, hf.sp, base_toNat (by omega)]
  change InRange (base m Nc) Nc q at hq
  change InRange (base m0 verifyBusBalanceStack) verifyBusBalanceStack q
  rw [Sym.inRange_iff (base_noWrap hm)] at hq
  rw [Sym.inRange_iff (base_noWrap hN)]
  rw [base_toNat hm] at hq
  rw [base_toNat hN]
  omega

omit [Labels] in
theorem SideTrack.rfl' (m0 : MachineData) (d : Mem 64) : SideTrack m0 d d :=
  ⟨KeepIv.rfl' rfl, fun _ hx ↦ hx, fun _ _ ↦ rfl⟩

omit [Labels] in
theorem SideTrack.step {d d' d'' : Mem 64} (h : SideTrack m0 d d') (hf : KeepIv sharedIv m0 d' d'')
    (hk : Kept d' d'') (hs : SameOutside d' d'' (SideWrite m0)) : SideTrack m0 d d'' :=
  ⟨h.frame.trans hf, fun q hq ↦ hk q (h.mem q hq), fun q hq ↦ (hs q hq).trans (h.write q hq)⟩

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

theorem SideTrack.block {m m' : MachineData} {S : SState} {start : Mem 64}
    (h : VerifyBusBalancePre a s0 L pub m0) (T : SideTrack m0 start m.dmem) (hf : Body m0 m)
    (hm : Match (sideEnv m0 m) S m') (hk : MissFrame S sharedIv = true) {lo hi : Nat}
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ StackWrite m0 q ∨ BusWrite m0 lo (hi-lo) q))
    (hh : hi ≤ lit% busBytecodePointOff) : SideTrack m0 start m'.dmem :=
  T.step (keepIv_block hm (side_wf h hf) rfl (by decide) hk)
    (hm.kept (side_wf h hf)) (block_side_write h hs hh)

theorem SideTrack.keepClaims {d d' : Mem 64} {s : TState} {cs : Array ColumnClaimW}
    (h : VerifyBusBalancePre a s0 L pub m0) (T : SideTrack m0 d d')
    (ht : TStateAt d m0.regs.X0.toBitVec a s) (hc : ClaimsWAt d m0.regs.X4.toBitVec cs) :
    TStateAt d' m0.regs.X0.toBitVec a s ∧ ClaimsWAt d' m0.regs.X4.toBitVec cs := by
  have hb := pre_bus h
  have hS := pre_stack h
  have htok := pre_tok h
  have fp := (pre_ts h).footprint
  have hcover : ∀ q, SideWrite m0 q → StackWrite m0 q ∨ InRange m0.regs.X3.toBitVec busBytes q := by
    intro q hq
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (bus_sub hb.2.1 (by rw [busBytes_eq]; decide) hq)
    · exact .inr (bus_sub (o := lit% busScratchOff) (n := lit% formBufBytes) hb.2.1 (by rw [busBytes_eq]) hq)
  refine ⟨ht.frame T.mem (fun q hq ↦ ?_) T.write,
    NativeRustcVm.Tables.ClaimsWAt.of_same hc (Same.of_sameOutside T.write fun j hj hq ↦ ?_)⟩
  · rcases hcover q hq with hq | hq
    · exact ⟨NativeRustcVm.Apart.not_inRange htok.1.symm (Bus.stack_noWrap hS) fp.1.2 hq,
        NativeRustcVm.Apart.not_inRange htok.2.1.symm (Bus.stack_noWrap hS) fp.2.1.2 hq⟩
    · exact bus_not_tsw h hq
  · have hn := (pre_cl h).2.1
    have hin := NativeRustcVm.inRange_add (a := m0.regs.X4.toBitVec) hj (by decide)
    rcases hcover _ hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange (pre_cl h).2.2.2.2.1.symm (Bus.stack_noWrap hS) hn hq hin
    · exact bus_not_cl h hq hin

theorem SideTrack.keepBytecode {d d' : Mem 64} (h : VerifyBusBalancePre a s0 L pub m0)
    (T : SideTrack m0 d d') : Same d d' (off m0.regs.X3.toBitVec lit% busBytecodePointOff) 1640 := by
  have hb := (pre_bus h).2.1
  refine bus_window_same h T.write (by rw [busBytes_eq]; decide) fun q hq ↦ ?_
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange (bus_windows_apart h
      (by rw [busBytes_eq]; decide) (by rw [busBytes_eq]; decide) (.inl (by decide)))
      (NativeRustcVm.NoWrap.sub hb (by rw [busBytes_eq]; decide))
      (NativeRustcVm.NoWrap.sub hb (by rw [busBytes_eq]; decide)) hq
  · have H := bus_windows_apart h (o := lit% busScratchOff) (o' := lit% busBytecodePointOff) (n := lit% formBufBytes) (n' := 1640)
      (by rw [busBytes_eq]; decide +kernel) (by rw [busBytes_eq]; decide +kernel) (.inr (by decide))
    exact NativeRustcVm.Apart.not_inRange H
      (NativeRustcVm.NoWrap.sub hb (by rw [busBytes_eq]))
      (NativeRustcVm.NoWrap.sub hb (by rw [busBytes_eq]; decide +kernel)) hq

/-- Intervals disjoint from the accumulator's result keep their contents. -/
theorem acc_keep (h : VerifyBusBalancePre a s0 L pub m0) {m m' : MachineData} (hf : Body m0 m)
    {o : Nat} (ho : o+32 ≤ 7184) {ivs : List (Nat × Nat)}
    (hb : ivs.all (fun p ↦ decide (p.2 ≤ 7184)) = true)
    (hm : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o+32 ≤ p.1)) = true)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m accumulateSideStack)
      accumulateSideStack q ∨ AccWritten m0 o q)) : KeepIv ivs m0 m.dmem m'.dmem := by
  refine keepIv_call (pre_stack h) hf.sp le_acc hs hb ?_
  intro j hj hq
  have hi := inIv_lt hb hj
  rcases hq with hq | hq | hq
  · exact not_iv (pre_stack h) ho hb hm j hj hq
  · exact outs_not_frame h _ (.inr (.inl (forms_sub (pre_bus h).2.1 hq))) (loc_in j hi)
  · exact outs_not_frame h _ (.inr (.inl (bus_sub (pre_bus h).2.1 (by rfl) hq))) (loc_in j hi)

theorem acc_track (h : VerifyBusBalancePre a s0 L pub m0) {start : Mem 64} {m m' : MachineData}
    (hf : Body m0 m) (T : SideTrack m0 start m.dmem) {o : Nat} (ho : o + 32 ≤ 7184)
    (hm : sharedIv.all (fun p ↦ decide (p.2 ≤ o) || decide (o+32 ≤ p.1)) = true)
    (sv : Saved m m') (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m accumulateSideStack)
      accumulateSideStack q ∨ AccWritten m0 o q)) : SideTrack m0 start m'.dmem := by
  refine T.step (acc_keep h hf ho (by decide) hm hs) sv.2.2 ?_
  refine NativeRustcVm.SameOutside.mono hs fun q hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · exact .inl (side_callee h hf le_acc hq)
  · exact .inl (Bus.frame_inRange (pre_stack h).2.1 N_ge (loc_frame (pre_stack h) ho hq))
  · refine .inr (.inl ?_)
    change InRange (m0.regs.X3.toBitVec + 0#64) lit% busBytecodePointOff q
    rw [BitVec.add_zero]
    have hb : m0.regs.X3.toBitVec.toNat + lit% busBytes ≤ 2 ^ 64 := busBytes_eq ▸ (pre_bus h).2.1
    have he : formsBytes = lit% busPointOff := busPointOff_eq
    rw [he] at hq
    rw [Sym.inRange_iff (by omega)] at hq ⊢
    omega
  · exact .inr (.inr (by simpa only [scratch, busScratchOff_eq, formBufBytes_eq] using hq))

end

end NativeRustcVmArm.Bus.VerifyBusBalance
