module

public import NativeRustcVmX64.Bus.VerifyBusBalance.PushPre

/-! Commit the GKR point and the three cubic totals to the caller's bus. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr NativeRustcVmX64.Bus
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt BufEWAt)

public section

/-- The state after the three accumulation calls and the count option check. -/
structure AtTail [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (pub : Vector UInt64 4) (m0 : MachineData)
    (res : BusResultW) (s : TState) (t0 t1 t2 : EW) (d : MachineData) : Prop where
  fr : St m0 88 d
  run : (verifyBusBalance L pub).run s0 = some (res, s)
  outputs : SideOutputs a s m0 res d.dmem
  forms : FormsAt d.dmem (reg m0 .rcx) res.forms
  shape : res.totals = #[t0, t1, t2]
  pointSize : res.point.size ≤ 63
  point : EWsAt d.dmem (loc m0 2368) res.point.toList
  pointPtr : WordAt d.dmem (loc m0 96) (UInt64.ofBitVec (loc m0 2368))
  busPtr : WordAt d.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rcx))
  pointLen : WordAt d.dmem (loc m0 88) res.point.size.toUInt64
  total0 : EWAt d.dmem (loc m0 240) t0
  total1 : EWAt d.dmem (loc m0 264) t1
  total2 : EWAt d.dmem (loc m0 424) t2

section
variable [Labels] {m0 : MachineData} {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4}

private theorem bus_same (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64} {o n j l : Nat}
    (ho : o + n ≤ busBytes) (hj : j + l ≤ busBytes) (hd : o + n ≤ j ∨ j + l ≤ o)
    (hs : NativeRustcVm.SameOutside d d' (fun q ↦ NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨
      NativeRustcVm.InRange (off (reg m0 .rcx) o) n q)) : Same d d' (off (reg m0 .rcx) j) l := by
  have hb := pre_bus h
  have hs' (k : Nat) (hk : k < l) : ¬NativeRustcVm.InRange (stackBelow m0 NN) NN
      (off (reg m0 .rcx) j + BitVec.ofNat 64 k) := by
    rw [off_add]
    exact fun hq ↦ NativeRustcVm.Apart.not_inRange_add hb.2.2.2.2.1 hb.2.1
      (noWrap_stackBelow (pre_stack h)) (show j + k < busBytes by omega) (inRange_mono hq (by omega))
  have hap := NativeRustcVm.apart_of_le hb.2.1 (o := o) (o' := j) ho hj hd
  exact Same.of_sameOutside hs fun k hk hq ↦ hq.elim (hs' k hk) fun hq ↦
    NativeRustcVm.Apart.not_inRange_add hap.symm (NativeRustcVm.NoWrap.sub hb.2.1 hj)
      (NativeRustcVm.NoWrap.sub hb.2.1 ho) hk hq

private theorem prefix_write (h : VerifyBusBalancePre a s0 L pub m0) {o n : Nat} (hon : o + n ≤ busBytecodePointOff)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (off (reg m0 .rcx) o) n q) :
    NativeRustcVm.InRange (reg m0 .rcx) busBytecodePointOff q :=
  inRange_of_off (NativeRustcVm.NoWrap.mono (pre_bus h).2.1 (by rw [busBytecodePointOff_eq, busBytes_eq]; decide)) hon hq

end

section
variable [Host] {m0 : MachineData} {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {k : Nat}

private theorem totals_finish (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    {m : MachineData} {res : BusResultW} {s : TState} {x y z : EW}
    (fr : St m0 88 m) (hr : (verifyBusBalance L pub).run s0 = some (res, s))
    (ho : SideOutputs a s m0 res m.dmem) (hF : FormsAt m.dmem (reg m0 .rcx) res.forms)
    (hpnt : BufEWAt m.dmem (off (reg m0 .rcx) busPointOff) busPointCap res.point.toList)
    (h104 : WordAt m.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rcx)))
    (ht : res.totals = #[x, y, z]) (hx : EWAt m.dmem (loc m0 240) x)
    (hy : EWAt m.dmem (loc m0 264) y) (hz : EWAt m.dmem (loc m0 288) z) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m, Host.addrOf (k + b61Offset)⟩ := by
  have hS := pre_stack h
  have hb := pre_bus h
  have hwf := wfBus h fr.frame.kept (vars := fun _ ↦ 0) (ret := 0)
  refine exec_then (infix_of b61_in_code (by simp [b61]) hp) exit_b61 hwf nofun
    (match_sideBus fr h104) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hwr⟩ := ok_b61
  have hf : St m0 88 st.data := fr.blk hS hwf hm hmid
    (fun q hq ↦ wr1 hS hW (by decide) (by rw [busBytes_eq]; decide) hb.2.1 (fun _ hz ↦ .inr (.inl hz)) hq)
  have hBW : lit% busBytecodePointOff ≤ busBytes := by rw [busBytes_eq]; decide
  have hs : NativeRustcVm.SameOutside m.dmem st.data.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨ NativeRustcVm.InRange (off (reg m0 .rcx) lit% busTotalsOff) 72
        q) :=
    fun _ hq ↦ hm.get?_mem0 hwf (fun hw ↦ hq (side_bus_written h hW (by decide) hBW hw))
  have hfor := FormsAt.of_same hF (by
    rw [← off_zero (reg m0 .rcx)]
    exact bus_same h hBW (by change 0 + busPointOff ≤ busBytes; rw [busPointOff_eq, busBytes_eq]; decide)
      (.inr (by change 0 + busPointOff ≤ lit% busTotalsOff; rw [busPointOff_eq]; decide)) hs)
  have hbuf := BufEWAt.of_same hpnt (n := 1520)
    (bus_same h hBW (by rw [busPointOff_eq, busBytes_eq]; decide)
      (.inr (by rw [busPointOff_eq])) hs) (by decide)
  have jout : SideOutputs a s m0 res st.data.dmem := ho.keep h (hm.kept hwf) hs fun _ hq ↦
    hq.elim .inl fun hb ↦ .inr (.inl (prefix_write h (by rw [busBytecodePointOff_eq]) hb))
  have wc (o i : Nat) {v : EW} (hon : o + 24 ≤ lit% busBytecodePointOff)
      (hw : ∀ p ∈ totalCopy o i, p ∈ totalsWords) (hV : EWAt m.dmem (loc m0 i) v) :
      EWAt st.data.dmem (off (reg m0 .rcx) o) v :=
    copy_ew hm rfl (le_trans hon hBW) (fun p hp ↦ hwr p (hw p hp)) hV
  have tx := wc lit% busTotalsOff 240 (by decide) (fun _ hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) hx
  have ty := wc lit% (busTotalsOff + 24) 264 (by decide)
    (fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) hy
  have tz := wc lit% (busTotalsOff + 48) 288 (by decide) (fun _ hp ↦ List.mem_append_right _ hp) hz
  have htot : EWsAt st.data.dmem (off (reg m0 .rcx) busTotalsOff) res.totals.toList := by
    rw [ht, busTotalsOff_eq]
    change EWsAt _ _ [x, y, z]
    rw [NativeRustcVm.ewsAt_cons_iff, NativeRustcVm.ewsAt_cons_iff, NativeRustcVm.ewsAt_cons_iff]
    refine ⟨tx, ?_, ?_, NativeRustcVm.ewsAt_nil _ _⟩
    · rw [off_add (i := 24)]
      exact ty
    · rw [off_add (i := 24), off_off]
      exact tz
  have hal : OkAl st.data ((verifyBusBalance L pub).run s0).isSome := by
    rw [hr]
    unfold OkAl boolRet
    rw [show reg st.data .rax =
      (Sym.bin .merge .W8 (.load 0 304 8) (.lit 1)).eval
        (frameEnv m0 m 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0) 0) from hm.regs .rax _ rfl]
    simp only [Sym.eval]
    rw [merge8_toNat]
    rfl
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (l26_eq hp)) (exit_spec hp h hf hal fun r s' h' ↦ ?_)
  rw [hr] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
  exact ⟨jout.ts, BusWAt.of_formsAt hfor hbuf (by rw [ht]; rfl) htot jout.bytecode.point jout.bytecode.value,
    jout.claims⟩

/-- Extend the empty bus point with the entire GKR point, then store the three totals. -/
theorem tail_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {m : MachineData} {res : BusResultW} {s : TState} {x y z : EW} (hi : AtTail a s0 L pub m0 res s x y z m) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m, Host.addrOf (k + b59Offset)⟩ := by
  have hS := pre_stack h
  have hb := pre_bus h
  have hBn : (reg m0 .rcx).toNat + lit% busBytes ≤ 2 ^ 64 := by rw [← busBytes_eq]; exact hb.2.1
  have hwf := wfBus h hi.fr.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b59Offset + b59.length)).toBitVec)
  refine exec_then (infix_of b59_in_code (by simp [b59]) hp) exit_b59 hwf (fun _ _ ↦ rfl)
    (match_sideBus hi.fr hi.busPtr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hMiss, hcp, hzero⟩ := ok_b59
  have hb0 : lit% (busPointOff + 8) ≤ busBytes := by rw [busBytes_eq]; decide
  have hf : St m0 80 st.data := hi.fr.blk hS hwf hm hmid
    (fun q hq ↦ wr1 hS hW (by decide) hb0 hb.2.1 (fun _ hz ↦ .inr (.inl hz)) hq)
  have hKeep := keepIv_block' hwf hm (writesIn_of_mid hmid) (by decide) hMiss
  let tgt := off (reg m0 .rcx) busPointOff
  have hptPtr : reg st.data .rsi = loc m0 2368 := by
    rw [show reg st.data .rsi = _ from hm.regs .rsi _ rfl]
    change (frameEnv m0 m 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0)
      (Host.addrOf (k + b59Offset + b59.length)).toBitVec).load 0 96 8 = _
    rw [load_loc hi.pointPtr, UInt64.toBitVec_ofBitVec]
  have hLen : (reg st.data .rdx).toNat = res.point.size := by
    rw [show reg st.data .rdx = _ from hm.regs .rdx _ rfl]
    have he := load_loc (rest := [(reg m0 .rcx, busBytes)])
      (ret := (Host.addrOf (k + b59Offset + b59.length)).toBitVec) hi.pointLen
    change ((frameEnv m0 m 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0)
      (Host.addrOf (k + b59Offset + b59.length)).toBitVec).load 0 88 8).toNat = _
    rw [he]
    have := hi.pointSize
    rw [UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have ho : reg st.data .rdi = tgt := by
    rw [show reg st.data .rdi =
      (Sym.bin .add .W64 (.load 0 104 8) (.lit lit% busPointOff)).eval
        (frameEnv m0 m 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0)
          (Host.addrOf (k + b59Offset + b59.length)).toBitVec) from hm.regs .rdi _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, load_loc hi.busPtr]
    exact congrArg (off (reg m0 .rcx)) busPointOff_eq.symm
  have hz : WordAt st.data.dmem tgt 0 := by
    rw [show tgt = off (reg m0 .rcx) lit% busPointOff from congrArg (off (reg m0 .rcx)) busPointOff_eq]
    exact wordAt_write_eq hm rfl hb0 _ (hzero.find (List.mem_cons_self ..)) rfl
  have hpt : EWsAt st.data.dmem (loc m0 2368) res.point.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hi.point
      (hKeep.sameIn (n := 24 * res.point.size) (by decide : (2288, 3880) ∈ sideIv ++ [(240, 288)]) (by decide)
        (by have := hi.pointSize; omega)) (by rw [Array.length_toList])
  have ht0 : EWAt st.data.dmem (loc m0 240) x := EWAt.of_same hi.total0
    (hKeep.sameIn (by decide : (240, 288) ∈ sideIv ++ [(240, 288)]) (by decide) (by decide)) le_rfl
  have ht1 : EWAt st.data.dmem (loc m0 264) y := EWAt.of_same hi.total1
    (hKeep.sameIn (by decide : (240, 288) ∈ sideIv ++ [(240, 288)]) (by decide) (by decide)) le_rfl
  have ht2 : EWAt st.data.dmem (loc m0 288) z := copy_ew hm rfl (by decide) hcp hi.total2
  have h104 : WordAt st.data.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rcx)) := WordAt.of_same hi.busPtr
    (hKeep.sameIn (by decide : (88, 112) ∈ sideIv ++ [(240, 288)]) (by decide) (by decide)) le_rfl
  have hs : NativeRustcVm.SameOutside m.dmem st.data.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨ NativeRustcVm.InRange tgt 8 q) :=
    fun _ hq ↦ hm.get?_mem0 hwf fun hw ↦ hq (by
      have := side_bus_written h hW (by decide) hb0 hw
      rwa [show lit% (busPointOff + 8) - lit% busPointOff = 8 by decide, ← busPointOff_eq] at this)
  have hF := FormsAt.of_same hi.forms (by
    rw [← off_zero (reg m0 .rcx)]
    exact bus_same h (by rw [busPointOff_eq, busBytes_eq]; decide)
      (by change 0 + busPointOff ≤ busBytes; rw [busPointOff_eq, busBytes_eq]; decide)
      (.inr (by change 0 + busPointOff ≤ busPointOff; simp)) hs)
  have hout := hi.outputs.keep h (hm.kept hwf) hs fun q hq ↦ hq.elim .inl fun hb ↦
    .inr (.inl (prefix_write h (by rw [busPointOff_eq, busBytecodePointOff_eq]; decide) hb))
  have hle : 6976 - 80 + bufEWExtendStack ≤ NN := le_ext
  have hCap : busPointOff + 1520 ≤ busBytes := by rw [busPointOff_eq, busBytes_eq]; decide
  have tNat : tgt.toNat = (reg m0 .rcx).toNat + busPointOff := by
    apply toNat_off
    rw [busPointOff_eq]
    omega
  have hSub {a n} (ha : Apart (reg m0 .rcx) busBytes a n) : Apart tgt 1520 a n :=
    NativeRustcVm.Apart.mono ha (by rw [tNat]; omega) (by rw [tNat]; omega) (Nat.le_refl _) (Nat.le_refl _)
  have hbus := bus_inOk h hf (by decide) hle (le_refl busBytes)
  have hiP := cal_localIn h hf (by decide) hle (j := 2368) (n := 24 * res.point.size)
    (by decide) (by have := hi.pointSize; omega)
  have hpre : BufEWExtendPre 63 st.data := by
    unfold BufEWExtendPre
    rw [ho, hptPtr, hLen, NativeRustcVm.wordOf_of_wordAt hz]
    exact ⟨cal_stack h hf (by decide) hle, by decide, ⟨NativeRustcVm.Mapped.sub hbus.1.1 hCap,
      NativeRustcVm.NoWrap.sub hbus.1.2 hCap⟩, hiP.1,
      hSub (bus_loc h (le_refl _) (by have := hi.pointSize; omega)), hSub hbus.2, hiP.2⟩
  let W := NativeRustcVm.InRange tgt 1520
  have hpc' : st.pc = Labels.label NativeRustcVmX64.Vm.BufEW63Extend.entryLabel ∧
      retOf st.data = Host.addrOf (k + b60Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b59Offset + b59.length) at hpc
    rwa [Nat.add_assoc, show b59Offset + b59.length = b60Offset by decide +kernel] at hpc
  refine callF h (c := 80) (Nc := bufEWExtendStack) (lo := 0) (len := 0) (X := W)
    (by decide) hle (by decide)
    (fun _ hq ↦ .inl (.inr (.inl (inRange_of_off hb.2.1 hCap hq)))) hext hf hpc' hpre ?_
    fun d hf' hq hsame _ ↦ ?_
  · intro m' hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ hq.elim (fun hq ↦ .inr (by rwa [ho] at hq)) .inl,
      hq.2.2⟩
  · have hresult := hq.1
    rw [ho, hLen, NativeRustcVm.wordOf_of_wordAt hz] at hresult
    simp only [UInt64.toNat_zero, Nat.zero_add, hi.pointSize, ↓reduceIte] at hresult
    have hb0 : NativeRustcVm.bufEWOf st.data.dmem tgt = [] := by
      unfold NativeRustcVm.bufEWOf
      rw [NativeRustcVm.wordOf_of_wordAt hz]
      rfl
    have ps : slice st.data (reg st.data .rsi) (reg st.data .rdx) = res.point := by
      rw [hptPtr]
      exact slice_at hLen hpt
    rw [hb0, ps, List.nil_append] at hresult
    have hu : NativeRustcVm.SameOutside st.data.dmem d.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨ W q) :=
      NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ hh.imp (callee_stack hS hf.frame.sp (by decide) hle) id
    have hout' := hout.keep h hq.2.2.2 hu fun q hq ↦ hq.elim .inl fun hb ↦
      .inr (.inl (prefix_write h (by rw [busPointOff_eq, busBytecodePointOff_eq]; decide) hb))
    have hF' := FormsAt.of_same hF (by
      rw [← off_zero (reg m0 .rcx)]
      exact bus_same h hCap (by change 0 + busPointOff ≤ busBytes; rw [busPointOff_eq, busBytes_eq]; decide)
        (.inr (by change 0 + busPointOff ≤ busPointOff; simp)) hu)
    have hi' : KeepIv [(104, 112), (240, 312)] m0 st.data.dmem d.dmem := by
      refine keepIv_call hS hf.frame.sp (by decide) hle hsame (by decide) (by decide) fun j hj hq ↦ ?_
      have hj' : j + 1 ≤ 6976 := by have := inIv_lt (B := 6976) (by decide) hj; omega
      exact bus_notLoc h (by rw [← busBytes_eq]; exact hCap) hj' hq
        (loc_inR hS (Nat.le_refl _) (by omega) (by omega))
    have h0 := EWAt.of_same ht0 (hi'.sameIn (by decide : (240, 312) ∈ [(104, 112), (240, 312)])
      (by decide) (by decide)) (le_refl 24)
    have h1 := EWAt.of_same ht1 (hi'.sameIn (by decide : (240, 312) ∈ [(104, 112), (240, 312)])
      (by decide) (by decide)) (le_refl 24)
    have h2 := EWAt.of_same ht2 (hi'.sameIn (by decide : (240, 312) ∈ [(104, 112), (240, 312)])
      (by decide) (by decide)) (le_refl 24)
    have hbptr := WordAt.of_same h104 (hi'.sameIn (by decide : (104, 112) ∈ [(104, 112), (240, 312)])
      (by decide) (by decide)) (le_refl 8)
    refine test_spec hp h (infix_of b60_in_code (by simp [b60]) hp) rfl exit_b60 ok_b60 hf'
      (fun he ↦ by rw [alZ_false hresult.1] at he; cases he) fun m' hf'' hd _ _ ↦ ?_
    have hnext : k + b60Offset + b60.length = k + b61Offset := by rw [Nat.add_assoc]; rfl
    rw [hnext]
    have ht0' : EWAt m'.dmem (loc m0 240) x := hd.symm ▸ h0
    have ht1' : EWAt m'.dmem (loc m0 264) y := hd.symm ▸ h1
    have ht2' : EWAt m'.dmem (loc m0 288) z := hd.symm ▸ h2
    exact totals_finish hp h hf'' hi.run (by rwa [hd]) (by rwa [hd]) (by rw [hd]; exact hresult.2)
      (hd.symm ▸ hbptr) hi.shape ht0' ht1' ht2'

end

end

end NativeRustcVmX64.Bus.VerifyBusBalance
