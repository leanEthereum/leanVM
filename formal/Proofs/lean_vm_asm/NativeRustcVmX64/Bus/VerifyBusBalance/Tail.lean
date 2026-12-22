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
structure AtTail [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (res : BusResultW) (s : TState) (t0 t1 t2 : EW) (d : MachineData) : Prop where
  fr : St m0 88 d
  run : (verifyBusBalance L).run s0 = some (res, s)
  outputs : SideOutputs a s m0 res d.dmem
  forms : FormsAt d.dmem (reg m0 .rdx) res.forms
  shape : res.totals = #[t0, t1, t2]
  pointSize : res.point.size ≤ 63
  point : EWsAt d.dmem (loc m0 2168) res.point.toList
  pointPtr : WordAt d.dmem (loc m0 120) (UInt64.ofBitVec (loc m0 2168))
  busPtr : WordAt d.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rdx))
  pointLen : WordAt d.dmem (loc m0 112) res.point.size.toUInt64
  total0 : EWAt d.dmem (loc m0 240) t0
  total1 : EWAt d.dmem (loc m0 264) t1
  total2 : EWAt d.dmem (loc m0 416) t2

section
variable [Labels] {m0 : MachineData} {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW}

private theorem bus_same (h : VerifyBusBalancePre a s0 L m0) {d d' : Mem 64} {o n j l : Nat}
    (ho : o + n ≤ busBytes) (hj : j + l ≤ busBytes) (hd : o + n ≤ j ∨ j + l ≤ o)
    (hs : NativeRustcVm.SameOutside d d' (fun q ↦ NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨
      NativeRustcVm.InRange (off (reg m0 .rdx) o) n q)) : Same d d' (off (reg m0 .rdx) j) l := by
  have hb := pre_bus h
  have hs' (k : Nat) (hk : k < l) : ¬NativeRustcVm.InRange (stackBelow m0 NN) NN
      (off (reg m0 .rdx) j + BitVec.ofNat 64 k) := by
    rw [off_add]
    exact fun hq ↦ NativeRustcVm.Apart.not_inRange_add hb.2.2.2.2.1 hb.2.1
      (noWrap_stackBelow (pre_stack h)) (show j + k < busBytes by omega) (inRange_mono hq (by omega))
  have hap := NativeRustcVm.apart_of_le hb.2.1 (o := o) (o' := j) ho hj hd
  exact Same.of_sameOutside hs fun k hk hq ↦ hq.elim (hs' k hk) fun hq ↦
    NativeRustcVm.Apart.not_inRange_add hap.symm (NativeRustcVm.NoWrap.sub hb.2.1 hj)
      (NativeRustcVm.NoWrap.sub hb.2.1 ho) hk hq

private theorem prefix_write (h : VerifyBusBalancePre a s0 L m0) {o n : Nat} (hon : o + n ≤ busBytecodePointOff)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (off (reg m0 .rdx) o) n q) :
    NativeRustcVm.InRange (reg m0 .rdx) busBytecodePointOff q :=
  inRange_of_off (NativeRustcVm.NoWrap.mono (pre_bus h).2.1 (by rw [busBytecodePointOff_eq, busBytes_eq]; native_decide)) hon hq

end

section
variable [Host] {m0 : MachineData} {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {k : Nat}

private theorem totals_finish (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    {m : MachineData} {res : BusResultW} {s : TState} {x y z : EW}
    (fr : St m0 88 m) (hr : (verifyBusBalance L).run s0 = some (res, s))
    (ho : SideOutputs a s m0 res m.dmem) (hF : FormsAt m.dmem (reg m0 .rdx) res.forms)
    (hpnt : BufEWAt m.dmem (off (reg m0 .rdx) busPointOff) busPointCap res.point.toList)
    (h104 : WordAt m.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rdx)))
    (ht : res.totals = #[x, y, z]) (hx : EWAt m.dmem (loc m0 240) x)
    (hy : EWAt m.dmem (loc m0 264) y) (hz : EWAt m.dmem (loc m0 288) z) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + b55Offset)⟩ := by
  have hS := pre_stack h
  have hb := pre_bus h
  have hwf := wfBus h fr.frame.kept (vars := fun _ ↦ 0) (ret := 0)
  refine exec_then (infix_of b55_in_code (by simp [b55]) hp) exit_b55 hwf nofun
    (match_sideBus fr h104) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hwr⟩ := ok_b55
  have hf : St m0 88 st.data := fr.blk hS hwf hm hmid
    (fun q hq ↦ wr1 hS hW (by native_decide) (by rw [busBytes_eq]; native_decide) hb.2.1 (fun _ hz ↦ .inr (.inl hz)) hq)
  have hBW : 144008 ≤ busBytes := by rw [busBytes_eq]; native_decide
  have hs : NativeRustcVm.SameOutside m.dmem st.data.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨ NativeRustcVm.InRange (off (reg m0 .rdx) 143936) 72 q) :=
    fun _ hq ↦ hm.get?_mem0 hwf (fun hw ↦ hq (side_bus_written h hW (by native_decide) hBW hw))
  have hfor := FormsAt.of_same hF (by
    rw [← off_zero (reg m0 .rdx)]
    exact bus_same h hBW (by change 0 + busPointOff ≤ busBytes; rw [busPointOff_eq, busBytes_eq]; native_decide)
      (.inr (by change 0 + busPointOff ≤ 143936; rw [busPointOff_eq]; native_decide)) hs)
  have hbuf := BufEWAt.of_same hpnt (n := 1520)
    (bus_same h hBW (by rw [busPointOff_eq, busBytes_eq]; native_decide)
      (.inr (by rw [busPointOff_eq])) hs) (by native_decide)
  have jout : SideOutputs a s m0 res st.data.dmem := ho.keep h (hm.kept hwf) hs fun _ hq ↦
    hq.elim .inl fun hb ↦ .inr (.inl (prefix_write h (by rw [busBytecodePointOff_eq]) hb))
  have wc (o i : Nat) {v : EW} (hon : o + 24 ≤ 144008)
      (hw : ∀ p ∈ totalCopy o i, p ∈ totalsWords) (hV : EWAt m.dmem (loc m0 i) v) :
      EWAt st.data.dmem (off (reg m0 .rdx) o) v :=
    copy_ew hm rfl (le_trans hon hBW) (fun p hp ↦ hwr p (hw p hp)) hV
  have tx := wc 143936 240 (by native_decide) (fun _ hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) hx
  have ty := wc 143960 264 (by native_decide) (fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) hy
  have tz := wc 143984 288 (by native_decide) (fun _ hp ↦ List.mem_append_right _ hp) hz
  have htot : EWsAt st.data.dmem (off (reg m0 .rdx) busTotalsOff) res.totals.toList := by
    rw [ht, busTotalsOff_eq]
    change EWsAt _ _ [x, y, z]
    rw [NativeRustcVm.ewsAt_cons_iff, NativeRustcVm.ewsAt_cons_iff, NativeRustcVm.ewsAt_cons_iff]
    refine ⟨tx, ?_, ?_, NativeRustcVm.ewsAt_nil _ _⟩
    · rw [off_add (i := 24)]
      exact ty
    · rw [off_add (i := 24), off_off]
      exact tz
  have hal : OkAl st.data ((verifyBusBalance L).run s0).isSome := by
    rw [hr]
    unfold OkAl boolRet
    rw [show reg st.data .rax =
      (Sym.bin .merge .W8 (.load 0 304 8) (.lit 1)).eval
        (frameEnv m0 m 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) 0) from hm.regs .rax _ rfl]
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
theorem tail_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {m : MachineData} {res : BusResultW} {s : TState} {x y z : EW} (hi : AtTail a s0 L m0 res s x y z m) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + b53Offset)⟩ := by
  have hS := pre_stack h
  have hb := pre_bus h
  have hBn : (reg m0 .rdx).toNat + 153560 ≤ 2 ^ 64 := by rw [← busBytes_eq]; exact hb.2.1
  have hwf := wfBus h hi.fr.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b53Offset + b53.length)).toBitVec)
  refine exec_then (infix_of b53_in_code (by simp [b53]) hp) exit_b53 hwf (fun _ _ ↦ rfl)
    (match_sideBus hi.fr hi.busPtr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hMiss, hcp, hzero⟩ := ok_b53
  have hb0 : 142424 ≤ busBytes := by rw [busBytes_eq]; native_decide
  have hf : St m0 80 st.data := hi.fr.blk hS hwf hm hmid
    (fun q hq ↦ wr1 hS hW (by native_decide) hb0 hb.2.1 (fun _ hz ↦ .inr (.inl hz)) hq)
  have hKeep := keepIv_block' hwf hm (writesIn_of_mid hmid) (by native_decide) hMiss
  let tgt := off (reg m0 .rdx) busPointOff
  have hptPtr : reg st.data .rsi = loc m0 2168 := by
    rw [show reg st.data .rsi = _ from hm.regs .rsi _ rfl]
    change (frameEnv m0 m 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0)
      (Host.addrOf (k + b53Offset + b53.length)).toBitVec).load 0 120 8 = _
    rw [load_loc hi.pointPtr, UInt64.toBitVec_ofBitVec]
  have hLen : (reg st.data .rdx).toNat = res.point.size := by
    rw [show reg st.data .rdx = _ from hm.regs .rdx _ rfl]
    have he := load_loc (rest := [(reg m0 .rdx, busBytes)])
      (ret := (Host.addrOf (k + b53Offset + b53.length)).toBitVec) hi.pointLen
    change ((frameEnv m0 m 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0)
      (Host.addrOf (k + b53Offset + b53.length)).toBitVec).load 0 112 8).toNat = _
    rw [he]
    have := hi.pointSize
    rw [UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have ho : reg st.data .rdi = tgt := by
    rw [show reg st.data .rdi =
      (Sym.bin .add .W64 (.load 0 104 8) (.lit 142416)).eval
        (frameEnv m0 m 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0)
          (Host.addrOf (k + b53Offset + b53.length)).toBitVec) from hm.regs .rdi _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, load_loc hi.busPtr]
    exact congrArg (off (reg m0 .rdx)) busPointOff_eq.symm
  have hz : WordAt st.data.dmem tgt 0 := by
    rw [show tgt = off (reg m0 .rdx) 142416 from congrArg (off (reg m0 .rdx)) busPointOff_eq]
    exact wordAt_write_eq hm rfl hb0 _ (hzero.find (List.mem_cons_self ..)) rfl
  have hpt : EWsAt st.data.dmem (loc m0 2168) res.point.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hi.point
      (hKeep.sameIn (n := 24 * res.point.size) (by decide : (2016, 3680) ∈ sideIv ++ [(240, 288)]) (by native_decide)
        (by have := hi.pointSize; omega)) (by rw [Array.length_toList])
  have ht0 : EWAt st.data.dmem (loc m0 240) x := EWAt.of_same hi.total0
    (hKeep.sameIn (by decide : (240, 288) ∈ sideIv ++ [(240, 288)]) (by native_decide) (by native_decide)) le_rfl
  have ht1 : EWAt st.data.dmem (loc m0 264) y := EWAt.of_same hi.total1
    (hKeep.sameIn (by decide : (240, 288) ∈ sideIv ++ [(240, 288)]) (by native_decide) (by native_decide)) le_rfl
  have ht2 : EWAt st.data.dmem (loc m0 288) z := copy_ew hm rfl (by native_decide) hcp hi.total2
  have h104 : WordAt st.data.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rdx)) := WordAt.of_same hi.busPtr
    (hKeep.sameIn (by decide : (104, 128) ∈ sideIv ++ [(240, 288)]) (by native_decide) (by native_decide)) le_rfl
  have hs : NativeRustcVm.SameOutside m.dmem st.data.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨ NativeRustcVm.InRange tgt 8 q) :=
    fun _ hq ↦ hm.get?_mem0 hwf fun hw ↦ hq (by
      have := side_bus_written h hW (by native_decide) hb0 hw
      rwa [show 142424 - 142416 = 8 by native_decide, ← busPointOff_eq] at this)
  have hF := FormsAt.of_same hi.forms (by
    rw [← off_zero (reg m0 .rdx)]
    exact bus_same h (by rw [busPointOff_eq, busBytes_eq]; native_decide)
      (by change 0 + busPointOff ≤ busBytes; rw [busPointOff_eq, busBytes_eq]; native_decide)
      (.inr (by change 0 + busPointOff ≤ busPointOff; simp)) hs)
  have hout := hi.outputs.keep h (hm.kept hwf) hs fun q hq ↦ hq.elim .inl fun hb ↦
    .inr (.inl (prefix_write h (by rw [busPointOff_eq, busBytecodePointOff_eq]; native_decide) hb))
  have hle : 7088 - 80 + bufEWExtendStack ≤ NN := le_ext
  have hCap : busPointOff + 1520 ≤ busBytes := by rw [busPointOff_eq, busBytes_eq]; native_decide
  have tNat : tgt.toNat = (reg m0 .rdx).toNat + busPointOff := by
    apply toNat_off
    rw [busPointOff_eq]
    omega
  have hSub {a n} (ha : Apart (reg m0 .rdx) busBytes a n) : Apart tgt 1520 a n :=
    NativeRustcVm.Apart.mono ha (by rw [tNat]; omega) (by rw [tNat]; omega) (Nat.le_refl _) (Nat.le_refl _)
  have hbus := bus_inOk h hf (by native_decide) hle (le_refl busBytes)
  have hiP := cal_localIn h hf (by native_decide) hle (j := 2168) (n := 24 * res.point.size)
    (by native_decide) (by have := hi.pointSize; omega)
  have hpre : BufEWExtendPre 63 st.data := by
    unfold BufEWExtendPre
    rw [ho, hptPtr, hLen, NativeRustcVm.wordOf_of_wordAt hz]
    exact ⟨cal_stack h hf (by native_decide) hle, by native_decide, ⟨NativeRustcVm.Mapped.sub hbus.1.1 hCap,
      NativeRustcVm.NoWrap.sub hbus.1.2 hCap⟩, hiP.1,
      hSub (bus_loc h (le_refl _) (by have := hi.pointSize; omega)), hSub hbus.2, hiP.2⟩
  let W := NativeRustcVm.InRange tgt 1520
  have hpc' : st.pc = Labels.label NativeRustcVmX64.Vm.BufEW63Extend.entryLabel ∧
      retOf st.data = Host.addrOf (k + b54Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b53Offset + b53.length) at hpc
    rwa [Nat.add_assoc, show b53Offset + b53.length = b54Offset by native_decide] at hpc
  refine callF h (c := 80) (Nc := bufEWExtendStack) (lo := 0) (len := 0) (X := W)
    (by native_decide) hle (by native_decide)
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
      NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ hh.imp (callee_stack hS hf.frame.sp (by native_decide) hle) id
    have hout' := hout.keep h hq.2.2.2 hu fun q hq ↦ hq.elim .inl fun hb ↦
      .inr (.inl (prefix_write h (by rw [busPointOff_eq, busBytecodePointOff_eq]; native_decide) hb))
    have hF' := FormsAt.of_same hF (by
      rw [← off_zero (reg m0 .rdx)]
      exact bus_same h hCap (by change 0 + busPointOff ≤ busBytes; rw [busPointOff_eq, busBytes_eq]; native_decide)
        (.inr (by change 0 + busPointOff ≤ busPointOff; simp)) hu)
    have hi' : KeepIv [(104, 112), (240, 312)] m0 st.data.dmem d.dmem := by
      refine keepIv_call hS hf.frame.sp (by native_decide) hle hsame (by native_decide) (by native_decide) fun j hj hq ↦ ?_
      have hj' : j + 1 ≤ 7088 := by have := inIv_lt (B := 7088) (by native_decide) hj; omega
      exact bus_notLoc h (by rw [← busBytes_eq]; exact hCap) hj' hq
        (loc_inR hS (Nat.le_refl _) (by omega) (by omega))
    have h0 := EWAt.of_same ht0 (hi'.sameIn (by decide : (240, 312) ∈ [(104, 112), (240, 312)])
      (by native_decide) (by native_decide)) (le_refl 24)
    have h1 := EWAt.of_same ht1 (hi'.sameIn (by decide : (240, 312) ∈ [(104, 112), (240, 312)])
      (by native_decide) (by native_decide)) (le_refl 24)
    have h2 := EWAt.of_same ht2 (hi'.sameIn (by decide : (240, 312) ∈ [(104, 112), (240, 312)])
      (by native_decide) (by native_decide)) (le_refl 24)
    have hbptr := WordAt.of_same h104 (hi'.sameIn (by decide : (104, 112) ∈ [(104, 112), (240, 312)])
      (by native_decide) (by native_decide)) (le_refl 8)
    refine test_spec hp h (infix_of b54_in_code (by simp [b54]) hp) rfl exit_b54 ok_b54 hf'
      (fun he ↦ by rw [alZ_false hresult.1] at he; cases he) fun m' hf'' hd _ _ ↦ ?_
    have hnext : k + b54Offset + b54.length = k + b55Offset := by rw [Nat.add_assoc]; rfl
    rw [hnext]
    have ht0' : EWAt m'.dmem (loc m0 240) x := hd.symm ▸ h0
    have ht1' : EWAt m'.dmem (loc m0 264) y := hd.symm ▸ h1
    have ht2' : EWAt m'.dmem (loc m0 288) z := hd.symm ▸ h2
    exact totals_finish hp h hf'' hi.run (by rwa [hd]) (by rwa [hd]) (by rw [hd]; exact hresult.2)
      (hd.symm ▸ hbptr) hi.shape ht0' ht1' ht2'

end

end

end NativeRustcVmX64.Bus.VerifyBusBalance
