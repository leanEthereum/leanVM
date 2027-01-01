module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Acc
public import NativeRustcVmX64.Bus.VerifyBusBalance.FpExec
public import NativeRustcVmX64.Bus.VerifyBusBalance.FpState
public import NativeRustcVmX64.Bus.VerifyBusBalance.Keep
public import NativeRustcVmX64.Bus.VerifyBusBalance.Share
public import NativeRustcVmX64.Bus.VerifyBusBalance.PushPre

/-! # The bytecode value, the public input's limbs and the indices in `verify_bus_balance`

`b42` writes the bytecode value to `BusW`; `b43` or `b44` leaves the point's first coordinate (zero
for an empty point) at frame offset `416`, where `input_limbs` reads it (`b45`). Each index
evaluation (`b46` to `b48`) takes a fresh generator-power slot at `416` and returns its cubic value
elsewhere; `b49` computes the final PC.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (BufEWAt EWAt EWsAt WordAt ewOf)
open NativeRustcVmX64.Arrays (ewAt_of_writes ewOf_loads eval_load)
open NativeRustcVmX64.Bus

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

/-- The three index calls use the same generator slot but different result slots. -/
theorem indexCall (h : VerifyBusBalancePre a s0 L pub m0)
    (himf : Spec (Labels.label NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (fr : St m0 80 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.IndexMleFrom.entryLabel ∧ retOf st.data = next)
    {o j : Nat} (ho : 440 ≤ o) (ho' : o + 24 ≤ 2368) {pt : Array EW} (hp : pt.size ≤ 63)
    (hPt : EWsAt st.data.dmem (loc m0 2368) pt.toList)
    (hgen : EWAt st.data.dmem (loc m0 416) (EW.ofK 2))
    (x0 : reg st.data .rdi = loc m0 o) (x1 : reg st.data .rsi = loc m0 416)
    (x2 : reg st.data .rdx = loc m0 2368) (x3 : reg st.data .rcx = (min j pt.size).toUInt64.toBitVec)
    (cont : ∀ m2, St m0 88 m2 →
      EWAt m2.dmem (loc m0 o) (indexMleFrom (EW.ofK 2) (pt.extract 0 j)) →
      NativeRustcVm.SameOutside st.data.dmem m2.dmem (fun q ↦ NativeRustcVm.InRange (stackBelow st.data indexMleFromStack) indexMleFromStack q ∨
        NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 416) 24 q) →
      Kept st.data.dmem m2.dmem →
      (∀ r, calleeSaved r = true → m2.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hle : 6976 - 80 + indexMleFromStack ≤ NN := le_index
  have hn : (min j pt.size).toUInt64.toBitVec.toNat = min j pt.size := toNat_u64 (by omega)
  have iO := cal_localIn h fr (j := o) (n := 24) (by decide) hle (by omega) (by omega)
  have iG := cal_localIn h fr (j := 416) (n := 24) (by decide) hle (by decide) (by decide)
  have iP := cal_localIn h fr (j := 2368) (n := 24 * min j pt.size) (by decide) hle
    (by decide) (by omega)
  refine callF h (c := 80) (Nc := indexMleFromStack) (lo := 0) (len := o + 24)
    (X := fun q ↦ NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 416) 24 q)
    (by decide) hle (by omega) ?_ himf fr hpc ?_ ?_ ?_
  · intro q hq
    have hwrap := NativeRustcVm.NoWrap.mono (frame_noWrap hS N_ge) (show o + 24 ≤ 6984 by omega)
    rcases hq with hq | hq
    · exact .inr (by simpa only [loc, off_zero] using inRange_of_off hwrap (o := o) (l := 24) (by omega) hq)
    · exact .inr (by simpa only [loc, off_zero] using inRange_of_off hwrap (o := 416) (l := 24) (by omega) hq)
  · unfold IndexMleFromPre SliceOk EWResultOk EWResultApart
    rw [x0, x1, x2, x3, hn]
    exact ⟨cal_stack h fr (by decide) hle, iP, iO,
      loc_apart hS (by omega) (by omega) (.inl ho'), iG.1, iG.2,
      loc_apart hS (by omega) (by decide) (.inr ho), loc_apart hS (by decide) (by omega) (.inl (by decide))⟩
  · intro d hd
    refine ⟨NativeRustcVm.SameOutside.mono hd.2.1 (fun _ hq ↦ ?_), hd.2.2⟩
    rcases hq with hq | hq | hq
    · exact .inr (.inl (x0 ▸ hq))
    · exact .inr (.inr (x1 ▸ hq))
    · exact .inl hq
  · intro d fr' hpost hw hsv
    have hv := hpost.1
    rw [x0, x1, x2, x3, NativeRustcVm.ewOf_of_ewAt hgen, localSlice hPt hp] at hv
    exact cont d fr' hv hw hpost.2.2.2 hsv

/- The immutable data and lengths needed throughout the blocks, then the values each call adds. -/
private abbrev fpIv : List (Nat × Nat) := [(88, 112), (128, 152), (184, 240), (312, 384), (2096, 2120), (2288, 6928)]
private abbrev fpIvL : List (Nat × Nat) := fpIv ++ [(2120, 2192)]
private abbrev fpIvI : List (Nat × Nat) := fpIvL ++ [(2024, 2048)]
private abbrev fpIvM : List (Nat × Nat) := fpIvI ++ [(2048, 2072)]
private abbrev fpIvB : List (Nat × Nat) := fpIvM ++ [(2072, 2096)]

omit [Host] in
private theorem fpMemKeep {w pt tv mem : Array EW} {beta mf bf value : EW} {d d' : Mem 64}
    (hm : FpMem m0 L w pt tv mem beta mf bf value d) (hk : KeepIv fpIv m0 d d') :
    FpMem m0 L w pt tv mem beta mf bf value d' := by
  have spill {o n : Nat} (h1 : 88 ≤ o) (h2 : o + n ≤ 112) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (88, 112) ∈ fpIv) h1 h2
  have counters {o n : Nat} (h1 : 184 ≤ o) (h2 : o + n ≤ 240) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (184, 240) ∈ fpIv) h1 h2
  have shared {o n : Nat} (h1 : 2288 ≤ o) (h2 : o + n ≤ 6928) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (2288, 6928) ∈ fpIv) h1 h2
  have hp : BufEWAt d' (off (loc m0 2288) 72) busPointCap pt.toList := by
    rw [off_off]
    exact NativeRustcVm.Layout.BufEWAt.of_same (by simpa only [off_off] using hm.gkr.point)
      (shared (o := 2360) (n := 1520) (by decide) (by decide)) (by decide)
  exact ⟨WordAt.of_same hm.wordBus (spill (by decide) (by decide)) le_rfl,
    WordAt.of_same hm.wordPub (counters (by decide) (by decide)) le_rfl,
    WordAt.of_same hm.pointLen (spill (by decide) (by decide)) le_rfl,
    WordAt.of_same hm.pointPtr (spill (by decide) (by decide)) le_rfl,
    EWAt.of_same hm.valueAt
      (hk.sameIn (by decide : (128, 152) ∈ fpIv) (o := 128) (n := 24) (by decide) (by decide)) le_rfl,
    EWAt.of_same hm.mfAt (counters (by decide) (by decide)) le_rfl,
    EWAt.of_same hm.bfAt (counters (by decide) (by decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same hm.memory
      (hk.sameIn (by decide : (312, 384) ∈ fpIv) (o := 312) (n := 72) (by decide) (by decide))
      (by rw [Array.length_toList, hm.msz]), hm.msz,
    EWAt.of_same hm.betaAt
      (hk.sameIn (by decide : (2096, 2120) ∈ fpIv) (o := 2096) (n := 24) (by decide) (by decide)) le_rfl,
    ⟨hm.gkr.values_size, NativeRustcVm.Tables.EWsAt.of_same hm.gkr.values
      (shared (n := 72) (by decide) (by decide)) (by rw [Array.length_toList, hm.gkr.values_size]), hp⟩,
    NativeRustcVm.Tables.EWsAt.of_same hm.weights
      (shared (n := 384) (by decide) (by decide)) (by rw [Array.length_toList, hm.wsz]), hm.wsz,
    BusLayoutWAt.of_same hm.push (shared (by decide) (by decide)),
    BusLayoutWAt.of_same hm.pull (shared (by decide) (by decide)),
    BusLayoutWAt.of_same hm.count (shared (by decide) (by decide))⟩

omit [Host] in
private theorem fpIvPrefix {d d' : Mem 64} {xs ys : List (Nat × Nat)} (h : KeepIv (xs ++ ys) m0 d d') :
    KeepIv xs m0 d d' :=
  fun j ⟨p, hp, hj⟩ ↦ h j ⟨p, List.mem_append_left _ hp, hj⟩

private theorem seedWritten {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (hm : Match (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) S d')
    (hw : Wrote 0 seedWords S) : EWAt d'.dmem (loc m0 416) (EW.ofK 2) :=
  ewAt_of_writes hm (r := 0) (o := 416) (sz := 6984) (b := fb m0) (u := .lit 2) (v := .lit 0) (w := .lit 0) rfl (by decide)
    (hw.find (by decide)) (hw.find (by decide)) (hw.find (by decide))

omit [Host] in
private theorem keepIndex {st d' : MachineData} {o : Nat} {ivs : List (Nat × Nat)}
    (hS : StackOk m0 NN) (hsp : rspOf st = loc m0 80) (ho : o + 24 ≤ 6976)
    (hs : NativeRustcVm.SameOutside st.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (stackBelow st indexMleFromStack) indexMleFromStack q ∨
      NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 416) 24 q))
    (hhi : ivs.all (fun p ↦ decide (p.2 ≤ 6976)) = true)
    (hlo : ivs.all (fun p ↦ decide (80 ≤ p.1)) = true)
    (hR : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + 24 ≤ p.1)) = true)
    (hG : ivs.all (fun p ↦ decide (p.2 ≤ 416) || decide (416 + 24 ≤ p.1)) = true) :
    KeepIv ivs m0 st.dmem d'.dmem := by
  refine keepIv_call hS hsp (by decide) le_index hs hhi hlo fun j hj hq ↦ ?_
  have hn := inIv_lt hhi hj
  rcases hq with hq | hq
  · have hh := inR_loc hS (by omega) hq
    rw [loc_toNat hS (by omega)] at hh
    rcases inIv_apart hR hj <;> omega
  · have hh := inR_loc hS (by decide) hq
    rw [loc_toNat hS (by omega)] at hh
    rcases inIv_apart hG hj <;> omega

private theorem outputsAfterIndex {s : TState} {res : BusResultW} {st d' : MachineData} {o : Nat}
    (h : VerifyBusBalancePre a s0 L pub m0) (A : SideOutputs a s m0 res st.dmem)
    (hsp : rspOf st = loc m0 80) (ho : o + 24 ≤ 6976) (hk : Kept st.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside st.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (stackBelow st indexMleFromStack) indexMleFromStack q ∨
      NativeRustcVm.InRange (loc m0 o) 24 q ∨ NativeRustcVm.InRange (loc m0 416) 24 q)) : SideOutputs a s m0 res d'.dmem :=
  A.keep h hk hs fun _ hq ↦ .inl (hq.elim
    (callee_stack (pre_stack h) hsp (by decide) le_index)
    (fun hq ↦ hq.elim (loc_stack (pre_stack h) ho) (loc_stack (pre_stack h) (by decide))))

private theorem keepBytecodePoint {d d' : Mem 64} {bp : Array EW}
    (h : VerifyBusBalancePre a s0 L pub m0)
    (hb : NativeRustcVm.BufEWAt d (off (reg m0 .rcx) busBytecodePointOff) bytecodePointCap bp.toList)
    (hs : NativeRustcVm.SameOutside d d' (fun q ↦ NativeRustcVm.InRange (fb m0) 6976 q ∨
      NativeRustcVm.InRange (off (reg m0 .rcx) lit% busBytecodeValueOff) 24 q)) :
    NativeRustcVm.BufEWAt d' (off (reg m0 .rcx) busBytecodePointOff) bytecodePointCap bp.toList := by
  have hbus := pre_bus h
  have hbn : (reg m0 .rcx).toNat + lit% busBytes ≤ 2 ^ 64 := by rw [← busBytes_eq]; exact hbus.2.1
  have hV : (off (reg m0 .rcx) lit% busBytecodeValueOff).toNat = (reg m0 .rcx).toNat + lit% busBytecodeValueOff :=
    toNat_off (by omega)
  have hVn : NativeRustcVm.NoWrap (off (reg m0 .rcx) lit% busBytecodeValueOff) 24 := by
    unfold NativeRustcVm.NoWrap
    rw [hV]
    omega
  apply NativeRustcVm.Layout.BufEWAt.of_same hb (n := 1616) ?_ (by decide)
  rw [busBytecodePointOff_eq]
  refine Same.of_sameOutside hs fun j hj hq ↦ ?_
  rw [off_add] at hq
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange_add hbus.2.2.2.2.1 hbus.2.1
      (noWrap_stackBelow (pre_stack h)) (i := lit% busBytecodePointOff + j) (by rw [busBytes_eq]; omega)
      (inRange_mono (frame_stack (pre_stack h) hq) (by omega))
  · rw [inRange_toNat hVn, hV, toNat_off (by omega)] at hq
    omega

private theorem copyBytecodeValue {d d' : MachineData} {ret : BitVec 64} {v : EW}
    (hm : Match (frameEnv m0 d 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0) ret)
      (after b42 sideBusS) d') (hv : EWAt d.dmem (loc m0 128) v)
    (hw : Wrote 1 [(lit% busBytecodeValueOff, .load 0 128 8), (lit% (busBytecodeValueOff + 8), .load 0 136 8),
      (lit% (busBytecodeValueOff + 16), .load 0 144 8)]
      (after b42 sideBusS)) : EWAt d'.dmem (off (reg m0 .rcx) busBytecodeValueOff) v := by
  rw [busBytecodeValueOff_eq]
  have hW := ewAt_of_writes hm (r := 1) (o := lit% busBytecodeValueOff) (sz := busBytes)
    (u := .load 0 128 8) (v := .load 0 136 8) (w := .load 0 144 8) rfl
    (by rw [busBytes_eq]; decide)
    (hw.find (by decide)) (hw.find (by decide)) (hw.find (by decide))
  have he := ewOf_loads (frameEnv m0 d 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0) ret) 0 128
  change ewOf d.dmem (loc m0 128) = _ at he
  simp only [eval_load] at hW
  rw [← he, NativeRustcVm.ewOf_of_ewAt hv] at hW
  exact hW

/-- `setne` on the point's length is the length of its one-coordinate prefix. -/
private theorem lenOne_eval {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {n : Nat} (hn : n ≤ 63) (hw : WordAt d.dmem (loc m0 88) n.toUInt64) :
    lenOne.eval (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) = (min 1 n).toUInt64.toBitVec := by
  have hl : (Sym.load 0 88 8).eval (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) =
      n.toUInt64.toBitVec := by rw [eval_load, load_loc hw]
  change BinOp.apply .merge .W8 0#64 (if !CmpOp.apply .eq .W64
    ((Sym.load 0 88 8).eval (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret)) 0#64 then 1#64 else 0#64) = _
  rw [hl]
  have h64 : ∀ n < 64, BinOp.apply .merge .W8 0#64
      (if !CmpOp.apply .eq .W64 n.toUInt64.toBitVec 0#64 then 1#64 else 0#64) =
        (min 1 n).toUInt64.toBitVec := by decide +kernel
  exact h64 n (by omega)

/-- From `b45`, the point's first coordinate at `416`: the public input's limbs, the three indices
and the final PC. -/
private theorem limbs_spec {k : Nat} (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hil : Spec (Labels.label NativeRustcVmX64.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub))
    (himf : Spec (Labels.label NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Labels.label NativeRustcVmX64.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {w pt tv mem : Array EW} {beta mf bf value : EW} {bp : Array EW} {s : TState} {d : MachineData}
    (fr : St m0 88 d) (A : FpMem m0 L w pt tv mem beta mf bf value d.dmem)
    (hout : SideOutputs a s m0 (resultOf L pub w beta pt tv mem mf bf value bp) d.dmem)
    (hrun : (verifyBusBalance L pub).run s0 = some (resultOf L pub w beta pt tv mem mf bf value bp, s))
    (hz : EWAt d.dmem (loc m0 416) (pt.getD 0 0))
    (r13 : reg d .r13 = (min L.logBytecode pt.size).toUInt64.toBitVec)
    (r14 : reg d .r14 = reg m0 .rsi)
    (r15 : reg d .r15 = (min L.logMemory pt.size).toUInt64.toBitVec)
    (rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec)
    (cont : ∀ d', AtPush a s0 L pub m0 w beta pt tv mem mf bf value bp s d' →
      Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d', Host.addrOf (k + b50Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + b45Offset)⟩ := by
  have hS := pre_stack h
  -- `b45`: `input_limbs`.
  obtain ⟨hm, hw, hdi, hsi, hdx, hbx, hk⟩ := fpOk45
  refine claimBlock h (infix_of b45_in_code (by simp [b45]) hp) fpExit45 hm hw (by decide) fr
    fun t fr' hmt hs hpc ↦ ?_
  have wf := wf0 h fr.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b45Offset + b45.length)).toBitVec)
  have keep45 := keepIv_block' (ivs := fpIv) wf hmt (writesIn_of_mid hm) (by decide) (by decide +kernel)
  have mem45 := fpMemKeep A keep45
  have hz' : EWAt t.data.dmem (loc m0 416) (pt.getD 0 0) := EWAt.of_same hz
    ((keepIv_block' (ivs := [(416, 440)]) wf hmt (writesIn_of_mid hm) (by decide)
      (by decide +kernel)).sameIn (by simp : (416, 440) ∈ [(416, 440)]) (by decide) (by decide))
    le_rfl
  have out45 := hout.keep h (hmt.kept wf) hs (fun _ hq ↦ .inl (frame_stack hS hq))
  have x0 : reg t.data .rdi = loc m0 2120 := (hmt.regs .rdi _ hdi).trans (eval_loc _)
  have x1 : reg t.data .rsi = reg m0 .rdx := by
    refine (hmt.regs .rsi _ hsi).trans ?_
    rw [eval_load, load_loc A.wordPub, UInt64.toBitVec_ofBitVec]
  have x2 : reg t.data .rdx = loc m0 416 := (hmt.regs .rdx _ hdx).trans (eval_loc _)
  have xb : reg t.data .rbx = (min 1 pt.size).toUInt64.toBitVec :=
    (hmt.regs .rbx _ hbx).trans (lenOne_eval A.psz A.pointLen)
  have rk : ∀ r ∈ [.rbp, .r12, .r13, .r14, .r15], reg t.data r = reg d r := fun r hr ↦ hk.reg hmt hr
  have pc45 : t.pc = Labels.label NativeRustcVmX64.Vm.InputLimbs.entryLabel ∧
      retOf t.data = Host.addrOf (k + b46Offset) := by
    simpa only [PcOk, Nat.add_assoc, b45_next] using hpc
  have hle : 6976 - 80 + inputLimbsStack ≤ NN := le_il
  refine callF h (c := 80) (Nc := inputLimbsStack) (lo := 2120) (len := 72)
    (X := NativeRustcVm.InRange (loc m0 2120) 72) (by decide) hle (by decide) (fun _ hq ↦ .inr hq)
    (hil) fr' pc45 ?_ (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [x0] at hq'; exact hq'.elim .inr .inl, hq.2.2⟩)
    fun m2 fr2 hq2 hs2 hcs2 ↦ ?_
  · unfold InputLimbsPre
    rw [x0, x1, x2]
    have ho := cal_localIn h fr' (by decide) hle (j := 2120) (n := 72) (by decide) (by decide)
    have hzz := cal_localIn h fr' (by decide) hle (j := 416) (n := 24) (by decide) (by decide)
    have hw := cal_in h fr' (by decide) hle (pre_pubOk h)
    exact ⟨cal_stack h fr' (by decide) hle, ho, hw.1, hw.2, pub_at h fr',
      ⟨hzz.1.1, hzz.1.2, hzz.2⟩, loc_apart hS (by decide) (by decide) (by decide)⟩
  have hin : EWsAt m2.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList := by
    have := hq2.1
    rwa [x0, x2, NativeRustcVm.ewOf_of_ewAt hz'] at this
  have keepIl : KeepIv fpIv m0 t.data.dmem m2.dmem := keepIv_call hS fr'.frame.sp (by decide) hle hs2
    (by decide) (by decide) fun j hj hq ↦
      loc_notIn hS (by have := inIv_lt (B := 6976) (by decide) hj; omega) (by decide)
        (inIv_apart (o := 2120) (n := 72) (by decide) hj) hq
  have mem2 := fpMemKeep mem45 keepIl
  have out2 := out45.keep h hq2.2.2.2 hs2 fun _ hq ↦ .inl (hq.elim
    (callee_stack hS fr'.frame.sp (by decide) hle) (loc_stack hS (by decide)))
  have rk2 : ∀ r ∈ [.rbp, .r12, .r13, .r14, .r15], reg m2 r = reg d r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hcs2 r hc).trans (rk r hr)
  have xb2 : reg m2 .rbx = (min 1 pt.size).toUInt64.toBitVec := (hcs2 .rbx rfl).trans xb
  -- `b46`: the public input reads' index.
  obtain ⟨hm, hw, hg, hdi, hsi, hdx, hcx, h12, hk⟩ := fpOk46
  refine claimBlock h (infix_of b46_in_code (by simp [b46]) hp) fpExit46 hm hw (by decide) fr2
    fun t6 fr6 hm6 hs6 hpc6 ↦ ?_
  have wf6 := wf0 h fr2.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b46Offset + b46.length)).toBitVec)
  have keep6 := keepIv_block' (ivs := fpIvL) wf6 hm6 (writesIn_of_mid hm) (by decide) (by decide +kernel)
  have mem6 := fpMemKeep mem2 (fpIvPrefix keep6)
  have in6 : EWsAt t6.data.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList :=
    NativeRustcVm.Tables.EWsAt.of_same hin
      (keep6.sameIn (by decide : (2120, 2192) ∈ fpIvL) (o := 2120) (n := 72) (by decide) (by decide))
      (Nat.le_refl 72)
  have out6 := out2.keep h (hm6.kept wf6) hs6 (fun _ hq ↦ .inl (frame_stack hS hq))
  have pt6 : reg t6.data .rdx = loc m0 2368 := by
    refine (hm6.regs .rdx _ hdx).trans ?_
    rw [eval_load, load_loc mem2.pointPtr, UInt64.toBitVec_ofBitVec]
  have r12' : reg t6.data .r12 = loc m0 2368 := by
    refine (hm6.regs .r12 _ h12).trans ?_
    rw [eval_load, load_loc mem2.pointPtr, UInt64.toBitVec_ofBitVec]
  have rk6 : ∀ r ∈ [.rbp, .r13, .r14, .r15], reg t6.data r = reg d r := fun r hr ↦ by
    refine (hk.reg hm6 (r := r) ?_).trans (rk2 r ?_) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢ <;>
      rcases hr with rfl | rfl | rfl | rfl <;> simp
  have pc6 : t6.pc = Labels.label NativeRustcVmX64.Vm.IndexMleFrom.entryLabel ∧
      retOf t6.data = Host.addrOf (k + b47Offset) := by
    simpa only [PcOk, Nat.add_assoc, b46_next] using hpc6
  refine indexCall h himf fr6 pc6 (o := 2024) (j := 1) (by decide) (by decide)
    mem6.psz mem6.ptAt (seedWritten hm6 hg) ((hm6.regs .rdi _ hdi).trans (eval_loc _))
    ((hm6.regs .rsi _ hsi).trans (eval_loc _)) pt6 ((hm6.regs .rcx _ hcx).trans xb2)
    fun d7 fr7 il hch7 hk7 hsv7 ↦ ?_
  have keep7 := keepIndex (ivs := fpIvL) hS fr6.frame.sp (by decide) hch7 (by decide) (by decide)
    (by decide) (by decide)
  have mem7 := fpMemKeep mem6 (fpIvPrefix keep7)
  have in7 : EWsAt d7.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList :=
    NativeRustcVm.Tables.EWsAt.of_same in6
      (keep7.sameIn (by decide : (2120, 2192) ∈ fpIvL) (o := 2120) (n := 72) (by decide) (by decide))
      (Nat.le_refl 72)
  have out7 := outputsAfterIndex h out6 fr6.frame.sp (by decide) hk7 hch7
  have r127 : reg d7 .r12 = loc m0 2368 := (hsv7 .r12 rfl).trans r12'
  have rk7 : ∀ r ∈ [.rbp, .r13, .r14, .r15], reg d7 r = reg d r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl
    exact (hsv7 r hc).trans (rk6 r hr)
  -- `b47`: the memory's index.
  obtain ⟨hm, hw, hg, hdi, hsi, hdx, hcx, hk⟩ := fpOk47
  refine claimBlock h (infix_of b47_in_code (by simp [b47]) hp) fpExit47 hm hw (by decide) fr7
    fun t8 fr8 hm8 hs8 hpc8 ↦ ?_
  have wf8 := wf0 h fr7.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b47Offset + b47.length)).toBitVec)
  have keep8 := keepIv_block' (ivs := fpIvI) wf8 hm8 (writesIn_of_mid hm) (by decide) (by decide +kernel)
  have mem8 := fpMemKeep mem7 (fpIvPrefix (fpIvPrefix keep8))
  have in8 : EWsAt t8.data.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList :=
    NativeRustcVm.Tables.EWsAt.of_same in7
      (keep8.sameIn (by decide : (2120, 2192) ∈ fpIvI) (o := 2120) (n := 72) (by decide) (by decide))
      (Nat.le_refl 72)
  have il8 := EWAt.of_same il
    (keep8.sameIn (by decide : (2024, 2048) ∈ fpIvI) (o := 2024) (n := 24) (by decide) (by decide)) le_rfl
  have out8 := out7.keep h (hm8.kept wf8) hs8 (fun _ hq ↦ .inl (frame_stack hS hq))
  have rk8 : ∀ r ∈ cs, reg t8.data r = reg d7 r := fun r hr ↦ hk.reg hm8 hr
  have pc8 : t8.pc = Labels.label NativeRustcVmX64.Vm.IndexMleFrom.entryLabel ∧
      retOf t8.data = Host.addrOf (k + b48Offset) := by
    simpa only [PcOk, Nat.add_assoc, b47_next] using hpc8
  refine indexCall h himf fr8 pc8 (o := 2048) (j := L.logMemory) (by decide) (by decide)
    mem8.psz mem8.ptAt (seedWritten hm8 hg) ((hm8.regs .rdi _ hdi).trans (eval_loc _))
    ((hm8.regs .rsi _ hsi).trans (eval_loc _)) ((hm8.regs .rdx _ hdx).trans r127)
    ((hm8.regs .rcx _ hcx).trans ((rk7 .r15 (by simp)).trans r15))
    fun d9 fr9 ml hch9 hk9 hsv9 ↦ ?_
  have keep9 := keepIndex (ivs := fpIvI) hS fr8.frame.sp (by decide) hch9 (by decide) (by decide)
    (by decide) (by decide)
  have mem9 := fpMemKeep mem8 (fpIvPrefix (fpIvPrefix keep9))
  have in9 : EWsAt d9.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList :=
    NativeRustcVm.Tables.EWsAt.of_same in8
      (keep9.sameIn (by decide : (2120, 2192) ∈ fpIvI) (o := 2120) (n := 72) (by decide) (by decide))
      (Nat.le_refl 72)
  have il9 := EWAt.of_same il8
    (keep9.sameIn (by decide : (2024, 2048) ∈ fpIvI) (o := 2024) (n := 24) (by decide) (by decide)) le_rfl
  have out9 := outputsAfterIndex h out8 fr8.frame.sp (by decide) hk9 hch9
  have r129 : reg d9 .r12 = loc m0 2368 := (hsv9 .r12 rfl).trans ((rk8 .r12 (by simp [cs])).trans r127)
  have rk9 : ∀ r ∈ [.rbp, .r13, .r14, .r15], reg d9 r = reg d r := fun r hr ↦ by
    have hc : calleeSaved r = true ∧ r ∈ cs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [cs]⟩
    exact (hsv9 r hc.1).trans ((rk8 r hc.2).trans (rk7 r hr))
  -- `b48`: the bytecode's index.
  obtain ⟨hm, hw, hg, hdi, hsi, hdx, hcx, hk⟩ := fpOk48
  refine claimBlock h (infix_of b48_in_code (by simp [b48]) hp) fpExit48 hm hw (by decide) fr9
    fun t10 fr10 hm10 hs10 hpc10 ↦ ?_
  have wf10 := wf0 h fr9.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b48Offset + b48.length)).toBitVec)
  have keep10 := keepIv_block' (ivs := fpIvM) wf10 hm10 (writesIn_of_mid hm) (by decide) (by decide +kernel)
  have mem10 := fpMemKeep mem9 (fpIvPrefix (fpIvPrefix (fpIvPrefix keep10)))
  have in10 : EWsAt t10.data.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList :=
    NativeRustcVm.Tables.EWsAt.of_same in9
      (keep10.sameIn (by decide : (2120, 2192) ∈ fpIvM) (o := 2120) (n := 72) (by decide) (by decide))
      (Nat.le_refl 72)
  have il10 := EWAt.of_same il9
    (keep10.sameIn (by decide : (2024, 2048) ∈ fpIvM) (o := 2024) (n := 24) (by decide) (by decide)) le_rfl
  have ml10 := EWAt.of_same ml
    (keep10.sameIn (by decide : (2048, 2072) ∈ fpIvM) (o := 2048) (n := 24) (by decide) (by decide)) le_rfl
  have out10 := out9.keep h (hm10.kept wf10) hs10 (fun _ hq ↦ .inl (frame_stack hS hq))
  have rk10 : ∀ r ∈ cs, reg t10.data r = reg d9 r := fun r hr ↦ hk.reg hm10 hr
  have pc10 : t10.pc = Labels.label NativeRustcVmX64.Vm.IndexMleFrom.entryLabel ∧
      retOf t10.data = Host.addrOf (k + b49Offset) := by
    simpa only [PcOk, Nat.add_assoc, b48_next] using hpc10
  refine indexCall h himf fr10 pc10 (o := 2072) (j := L.logBytecode) (by decide) (by decide)
    mem10.psz mem10.ptAt (seedWritten hm10 hg) ((hm10.regs .rdi _ hdi).trans (eval_loc _))
    ((hm10.regs .rsi _ hsi).trans (eval_loc _)) ((hm10.regs .rdx _ hdx).trans r129)
    ((hm10.regs .rcx _ hcx).trans ((rk9 .r13 (by simp)).trans r13))
    fun d11 fr11 bl hch11 hk11 hsv11 ↦ ?_
  have keep11 := keepIndex (ivs := fpIvM) hS fr10.frame.sp (by decide) hch11 (by decide) (by decide)
    (by decide) (by decide)
  have mem11 := fpMemKeep mem10 (fpIvPrefix (fpIvPrefix (fpIvPrefix keep11)))
  have in11 : EWsAt d11.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList :=
    NativeRustcVm.Tables.EWsAt.of_same in10
      (keep11.sameIn (by decide : (2120, 2192) ∈ fpIvM) (o := 2120) (n := 72) (by decide) (by decide))
      (Nat.le_refl 72)
  have il11 := EWAt.of_same il10
    (keep11.sameIn (by decide : (2024, 2048) ∈ fpIvM) (o := 2024) (n := 24) (by decide) (by decide)) le_rfl
  have ml11 := EWAt.of_same ml10
    (keep11.sameIn (by decide : (2048, 2072) ∈ fpIvM) (o := 2048) (n := 24) (by decide) (by decide)) le_rfl
  have out11 := outputsAfterIndex h out10 fr10.frame.sp (by decide) hk11 hch11
  have r1211 : reg d11 .r12 = loc m0 2368 :=
    (hsv11 .r12 rfl).trans ((rk10 .r12 (by simp [cs])).trans r129)
  have rk11 : ∀ r ∈ [.rbp, .r14], reg d11 r = reg d r := fun r hr ↦ by
    have hc : calleeSaved r = true ∧ r ∈ cs ∧ r ∈ [.rbp, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨rfl, by simp [cs], by simp⟩
    exact (hsv11 r hc.1).trans ((rk10 r hc.2.1).trans (rk9 r hc.2.2))
  -- `b49`: the PC of the last bytecode row.
  obtain ⟨hm, hw, hdi, hk⟩ := fpOk49
  refine claimBlock h (infix_of b49_in_code (by simp [b49]) hp) fpExit49 hm hw (by decide) fr11
    fun t12 fr12 hm12 hs12 hpc12 ↦ ?_
  have wf12 := wf0 h fr11.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b49Offset + b49.length)).toBitVec)
  have keep12 := keepIv_block (ivs := fpIvB) wf12 hm12 (writesIn_of_mid hm) (W0.reg0 hw)
    (by decide) (by decide)
  have out12 := out11.keep h (hm12.kept wf12) hs12 (fun _ hq ↦ .inl (frame_stack hS hq))
  have pc12 : t12.pc = Labels.label NativeRustcVmX64.Vm.Kpow.entryLabel ∧
      retOf t12.data = Host.addrOf (k + b50Offset) := by
    simpa only [PcOk, Nat.add_assoc, b49_next] using hpc12
  have exp12 : (reg t12.data .rdi).toNat = 2 ^ L.logBytecode - 1 := by
    have hlog := (pre_lay h).log_bytecode_le
    have hbp : reg d11 .rbp = L.logBytecode.toUInt64.toBitVec := (rk11 .rbp (by simp)).trans rbp
    have hnat : (reg d11 .rbp).toNat = L.logBytecode := by rw [hbp, toNat_u64 (by omega)]
    change (t12.data.regs.get64 .rdi).toNat = _
    rw [hm12.regs .rdi _ hdi]
    change (UnOp.apply .not .W64 (BinOp.apply .shl .W64 18446744073709551615#64
      (UnOp.apply .trunc .W32 (reg d11 .rbp)))).toNat = _
    rw [mask_toNat (by rw [hnat]; omega), hnat]
  have rk12 : ∀ r ∈ cs, reg t12.data r = reg d11 r := fun r hr ↦ hk.reg hm12 hr
  refine callF h (c := 80) (Nc := kpowStack) (lo := 0) (len := 0) (X := fun _ ↦ False)
    (by decide) le_kpow (by decide) (fun _ hq ↦ hq.elim) hkp fr12 pc12
    (cal_stack h fr12 (by decide) le_kpow)
    (fun d hd ↦ ⟨NativeRustcVm.SameOutside.mono hd.2.1 (fun _ hq ↦ .inl hq), hd.2.2⟩) ?_
  intro d13 fr13 hpow hs13 hsv13
  have keep13 : KeepIv fpIvB m0 t12.data.dmem d13.dmem :=
    keepIv_call hS fr12.frame.sp (by decide) le_kpow hs13 (by decide) (by decide) (fun _ _ hq ↦ hq)
  have keepAll := keep12.trans keep13
  have m13 := fpMemKeep mem11 (fpIvPrefix (fpIvPrefix (fpIvPrefix (fpIvPrefix keepAll))))
  have kM : KeepIv fpIvM m0 d11.dmem d13.dmem := fpIvPrefix keepAll
  have in13 : EWsAt d13.dmem (loc m0 2120) (inputLimbs pub (pt.getD 0 0)).toList :=
    NativeRustcVm.Tables.EWsAt.of_same in11
      (kM.sameIn (by decide : (2120, 2192) ∈ fpIvM) (o := 2120) (n := 72) (by decide) (by decide))
      (Nat.le_refl 72)
  have il13 := EWAt.of_same il11
    (kM.sameIn (by decide : (2024, 2048) ∈ fpIvM) (o := 2024) (n := 24) (by decide) (by decide)) le_rfl
  have ml13 := EWAt.of_same ml11
    (kM.sameIn (by decide : (2048, 2072) ∈ fpIvM) (o := 2048) (n := 24) (by decide) (by decide)) le_rfl
  have bl13 := EWAt.of_same bl
    (keepAll.sameIn (by decide : (2072, 2096) ∈ fpIvB) (o := 2072) (n := 24) (by decide) (by decide))
    le_rfl
  have out13 := out12.keep h hpow.2.2.2 hs13 (fun _ hq ↦ .inl (hq.elim
    (callee_stack hS fr12.frame.sp (by decide) le_kpow) False.elim))
  apply cont d13
  have r1213 : reg d13 .r12 = loc m0 2368 :=
    (hsv13 .r12 rfl).trans ((rk12 .r12 (by simp [cs])).trans r1211)
  have r1413 : reg d13 .r14 = reg m0 .rsi :=
    (hsv13 .r14 rfl).trans ((rk12 .r14 (by simp [cs])).trans ((rk11 .r14 (by simp)).trans r14))
  refine ⟨fr13, ⟨m13.pointPtr, m13.wordBus, m13.pointLen, m13.psz, m13.ptAt, m13.push, m13.pull, m13.count,
    m13.weights, m13.wsz, m13.memory, m13.msz, m13.gkr.values, m13.gkr.values_size, m13.betaAt,
    m13.mfAt, m13.bfAt, m13.valueAt, ml13, bl13, in13, il13⟩, out13, hrun, ⟨r1213, r1413⟩, ?_⟩
  rw [hpow.1, exp12]
  rfl

/-- Store the bytecode value, evaluate the public input's limbs and the indices, and compute the
final PC. -/
theorem fp_spec {k : Nat} (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hil : Spec (Labels.label NativeRustcVmX64.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub))
    (himf : Spec (Labels.label NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Labels.label NativeRustcVmX64.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {w pt tv mem : Array EW} {beta mf bf value : EW} {bp : Array EW} {s : TState} {d : MachineData}
    (A : AtFp a s0 L pub m0 w pt tv mem beta mf bf value bp s d)
    (cont : ∀ d', AtPush a s0 L pub m0 w beta pt tv mem mf bf value bp s d' →
      Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d', Host.addrOf (k + b50Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + b42Offset)⟩ := by
  have hS := pre_stack h
  have hbn := (pre_bus h).2.1
  have hbcap : lit% busScratchOff ≤ busBytes := by rw [busBytes_eq]; decide
  have hwf := wfBus h A.fr.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b42Offset + b42.length)).toBitVec)
  refine exec_then (infix_of b42_in_code (by simp [b42]) hp) fpExit42 hwf (fun _ _ ↦ rfl)
    (match_sideBus A.fr A.memAt.wordBus) fun t ht hpc ↦ ?_
  obtain ⟨hm, hw, hb, hk⟩ := fpOk42
  have wp (q) (hq : Written
      (frameEnv m0 d 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0)
        (Host.addrOf (k + b42Offset + b42.length)).toBitVec) (after b42 sideBusS) q) :
      NativeRustcVm.InRange (fb m0) 6976 q ∨ NativeRustcVm.InRange (off (reg m0 .rcx) lit% busBytecodeValueOff) 24 q :=
    written_fb1_iv hS N_ge
      (fun z hz ↦ (hw z hz).elim (fun hz ↦ .inl ⟨hz.1, by have := hz.2.2; omega⟩) .inr) hbcap hbn hq
  have frt := A.fr.blk hS hwf ht hm fun q hq ↦ (wp q hq).elim .inl
    (fun hq ↦ .inr (.inr (.inl (inRange_of_off hbn hbcap hq))))
  have hst : NativeRustcVm.SameOutside d.dmem t.data.dmem
      (fun q ↦ NativeRustcVm.InRange (fb m0) 6976 q ∨
        NativeRustcVm.InRange (off (reg m0 .rcx) lit% busBytecodeValueOff) 24 q) :=
    fun q hq ↦ ht.get?_mem0 hwf (fun hwq ↦ hq (wp q hwq))
  have htc := tc_keep h (ht.kept hwf) hst (fun _ hq ↦ hq.elim
    (fun hq ↦ .inl (frame_stack hS hq))
    (fun hq ↦ .inr (inRange_of_off hbn hbcap hq))) A.ts A.cl
  have outs : SideOutputs a s m0 (resultOf L pub w beta pt tv mem mf bf value bp) t.data.dmem :=
    ⟨htc.1, htc.2, ⟨keepBytecodePoint h A.bpAt hst, copyBytecodeValue ht A.memAt.valueAt hb⟩⟩
  have memt := fpMemKeep A.memAt
    (keepIv_block' hwf ht (writesIn_of_mid hm) (by decide) (by decide +kernel))
  have rk : ∀ r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15], reg t.data r = reg d r :=
    fun r hr ↦ hk.reg ht hr
  have r13 := (rk .r13 (by simp)).trans A.r13
  have r14 := (rk .r14 (by simp)).trans A.r14
  have r15 := (rk .r15 (by simp)).trans A.r15
  have rbp := (rk .rbp (by simp)).trans A.rbp
  have hlen : (wordZ 88).eval (frameEnv m0 d 6976 [(reg m0 .rcx, busBytes)] (fun _ ↦ 0)
      (Host.addrOf (k + b42Offset + b42.length)).toBitVec) = (pt.size.toUInt64.toBitVec == 0#64) := by
    change CmpOp.apply .eq .W64 ((Sym.load 0 88 8).eval _) 0#64 = _
    rw [eval_load, load_loc A.memAt.pointLen]
    apply Bool.eq_iff_iff.mpr
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
  have psz := memt.psz
  simp only [PcOk, hlen] at hpc
  by_cases hsz : pt.size = 0
  · have hc : (pt.size.toUInt64.toBitVec == 0#64) = true := by rw [hsz]; rfl
    rw [hc] at hpc
    have hpc' : t.pc = Host.addrOf (k + b44Offset) := by
      rw [hpc]; exact hp.label (label_of_infix b44_in_code rfl)
    refine at_pc hpc' ?_
    obtain ⟨hm, hw, hz, hk⟩ := fpOk44
    refine claimBlock h (infix_of b44_in_code (by simp [b44]) hp) fpExit44 hm hw (by decide) frt
      fun u fru hu hsu hpcu ↦ ?_
    have wfu := wf0 h frt.frame.kept (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + b44Offset + b44.length)).toBitVec)
    have memu := fpMemKeep memt
      (keepIv_block' wfu hu (writesIn_of_mid hm) (by decide) (by decide +kernel))
    have outu := outs.keep h (hu.kept wfu) hsu (fun _ hq ↦ .inl (frame_stack hS hq))
    have zero {o : Nat} (hI : (o, Sym.lit 0) ∈ [(416, Sym.lit 0), (424, .lit 0), (432, .lit 0)])
        (hl : o + 8 ≤ 6984) : WordAt u.data.dmem (loc m0 o) 0 :=
      wordAt_write_eq hu rfl hl _ (hz.find hI) rfl
    have z0 : EWAt u.data.dmem (loc m0 416) (pt.getD 0 0) := by
      rw [show pt.getD 0 0 = 0 by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]]
      refine NativeRustcVm.ewAt_iff.mpr ⟨zero (by simp) (by decide), ?_, ?_⟩
      · rw [off_add (i := 8)]; exact zero (by simp) (by decide)
      · rw [off_add (i := 16)]; exact zero (by simp) (by decide)
    have ru : ∀ r ∈ cs, reg u.data r = reg t.data r := fun r hr ↦ hk.reg hu hr
    have hpcu' : u.pc = Host.addrOf (k + b45Offset) := by
      change u.pc = _ at hpcu
      rw [hpcu, Nat.add_assoc, b44_next]
    refine at_pc hpcu' (limbs_spec hp h hil himf hkp fru memu outu A.run z0
      ((ru .r13 (by simp [cs])).trans r13)
      ((ru .r14 (by simp [cs])).trans r14) ((ru .r15 (by simp [cs])).trans r15)
      ((ru .rbp (by simp [cs])).trans rbp) cont)
  · have hc : (pt.size.toUInt64.toBitVec == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun he ↦ hsz ?_
      have := congrArg BitVec.toNat he
      rwa [toNat_u64 (by omega)] at this
    rw [hc] at hpc
    have hpc' : t.pc = Host.addrOf (k + b43Offset) := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b42_next] using hpc
    refine at_pc hpc' ?_
    have hwfu := wf0 h frt.frame.kept (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + b43Offset + b43.length)).toBitVec)
    have hmatch : Match (frameEnv m0 t.data 6976 [] (fun _ ↦ 0)
        (Host.addrOf (k + b43Offset + b43.length)).toBitVec) fpPointS t.data := by
      refine match_ofMachine (regions := [(fb m0, 6984)]) (known := [(.rsp, .ptr 0 88)])
        (aliases := [(.load 0 96 8, 0, 2368)])
        ⟨rfl, trivial⟩ ⟨frt.frame.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
      show (frameEnv m0 t.data 6976 [] (fun _ ↦ 0)
        (Host.addrOf (k + b43Offset + b43.length)).toBitVec).load 0 96 8 =
          fb m0 + BitVec.ofInt 64 2368
      rw [load_loc memt.pointPtr, UInt64.toBitVec_ofBitVec]
      rfl
    refine exec_then (infix_of b43_in_code (by simp [b43]) hp) fpExit43 hwfu nofun hmatch
      fun u hu hpcu ↦ ?_
    obtain ⟨hm, hw, hz, hk⟩ := fpOk43
    have fru := (frt.blk (pre_stack h) hwfu hu hm (fun _ ↦ wr0 hS hw (by decide)))
    have hsu := blk_same hS hwfu hu hw (by decide)
    have memu := fpMemKeep memt
      (keepIv_block' hwfu hu (writesIn_of_mid hm) (by decide) (by decide +kernel))
    have outu := outs.keep h (hu.kept hwfu) hsu (fun _ hq ↦ .inl (frame_stack hS hq))
    have hfirst : EWAt t.data.dmem (loc m0 2368) (pt.getD 0 0) := by
      have := NativeRustcVm.ewsAt_getElem memt.ptAt (i := 0) (by rw [Array.length_toList]; omega)
      rw [show pt.toList[0]'(by rw [Array.length_toList]; omega) = pt.getD 0 0 by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < pt.size)],
        Nat.mul_zero] at this
      simpa only [off, BitVec.add_zero] using this
    have z0 := clCopyEW hu (src := 2368) (dst := 416) (by decide) hfirst (by decide) (by decide)
      (by decide)
    have ru : ∀ r ∈ [.rbp, .r12, .r13, .r14, .r15], reg u.data r = reg t.data r :=
      fun r hr ↦ hk.reg hu hr
    have hpcu' : u.pc = Host.addrOf (k + b45Offset) := by
      change u.pc = _ at hpcu
      rw [hpcu]; exact hp.label (label_of_infix b45_in_code rfl)
    refine at_pc hpcu' (limbs_spec hp h hil himf hkp fru memu outu A.run z0
      ((ru .r13 (by simp)).trans r13)
      ((ru .r14 (by simp)).trans r14) ((ru .r15 (by simp)).trans r15)
      ((ru .rbp (by simp)).trans rbp) cont)

end

end NativeRustcVmX64.Bus.VerifyBusBalance
