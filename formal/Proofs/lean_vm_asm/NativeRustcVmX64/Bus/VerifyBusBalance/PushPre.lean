module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Acc
public import NativeRustcVmX64.Bus.VerifyBusBalance.Keep
public import NativeRustcVmX64.Bus.VerifyBusBalance.SideExec

/-! Persistent inputs to the three sides of the bus, after the bytecode outputs. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVmX64.Bus
open NativeRustcVm (EWAt EWsAt WordAt)

public section

/-- The immutable local inputs while fingerprints and totals are computed. -/
structure SideMem (m0 : MachineData) (L : LayoutW) (w pt tv mem : Array EW)
    (beta mf bf value : EW) (d : Mem 64) : Prop where
  pointPtr : WordAt d (loc m0 120) (UInt64.ofBitVec (loc m0 2168))
  busPtr : WordAt d (loc m0 104) (UInt64.ofBitVec (reg m0 .rdx))
  pointLen : WordAt d (loc m0 112) pt.size.toUInt64
  pointSize : pt.size ≤ 63
  point : EWsAt d (loc m0 2168) pt.toList
  pushLayout : BusLayoutWAt d (loc m0 4136) (pushL L)
  pullLayout : BusLayoutWAt d (loc m0 5104) (pullL L)
  countLayout : BusLayoutWAt d (loc m0 6072) (countL L)
  weights : EWsAt d (loc m0 3752) w.toList
  weightsSize : w.size = 16
  memory : EWsAt d (loc m0 336) mem.toList
  memorySize : mem.size = 3
  trees : EWsAt d (loc m0 2088) tv.toList
  treesSize : tv.size = 3
  betaAt : EWAt d (loc m0 2064) beta
  memoryCount : EWAt d (loc m0 192) mf
  bytecodeCount : EWAt d (loc m0 216) bf
  valueAt : EWAt d (loc m0 136) value
  memoryIndex : EWAt d (loc m0 2016) (indexMle (pt.extract 0 L.logMemory))
  bytecodeIndex : EWAt d (loc m0 2040) (indexMle (pt.extract 0 L.logBytecode))

theorem SideMem.of_keep {m0 : MachineData} {L : LayoutW} {w pt tv mem : Array EW}
    {beta mf bf value : EW} {d d' : Mem 64} (h : SideMem m0 L w pt tv mem beta mf bf value d)
    (hk : KeepIv sideIv m0 d d') : SideMem m0 L w pt tv mem beta mf bf value d' := by
  have w0 {o : Nat} {x : UInt64} (ho : 104 ≤ o) (hi : o + 8 ≤ 128) (hx : WordAt d (loc m0 o) x) :
      WordAt d' (loc m0 o) x := WordAt.of_same hx (hk.sameIn (by decide : (104, 128) ∈ sideIv) ho hi) le_rfl
  have ew0 {o : Nat} {x : EW} (ho : 192 ≤ o) (hi : o + 24 ≤ 240) (hx : EWAt d (loc m0 o) x) :
      EWAt d' (loc m0 o) x := EWAt.of_same hx (hk.sameIn (by decide : (192, 240) ∈ sideIv) ho hi) le_rfl
  have s {o n : Nat} (ho : 3752 ≤ o) (hi : o + n ≤ 7040) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (3752, 7040) ∈ sideIv) ho hi
  have se {o n : Nat} (ho : 2016 ≤ o) (hi : o + n ≤ 3680) : Same d d' (loc m0 o) n :=
    hk.sameIn (by decide : (2016, 3680) ∈ sideIv) ho hi
  have ew {o : Nat} {x : EW} (ho : 2016 ≤ o) (hi : o + 24 ≤ 3680) (hx : EWAt d (loc m0 o) x) :
      EWAt d' (loc m0 o) x := EWAt.of_same hx (se ho hi : Same d d' (loc m0 o) 24) le_rfl
  have es {o : Nat} {xs : Array EW} (ho : 2016 ≤ o) (hi : o + 24 * xs.size ≤ 3680)
      (hx : EWsAt d (loc m0 o) xs.toList) : EWsAt d' (loc m0 o) xs.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hx (se ho hi) (by rw [Array.length_toList])
  have ls {o : Nat} {B : BusLayoutW} (ho : 3752 ≤ o) (hi : o + busLayoutBytes ≤ 7040)
      (hx : BusLayoutWAt d (loc m0 o) B) := BusLayoutWAt.of_same hx (s ho hi)
  exact ⟨w0 (by native_decide) (by native_decide) h.pointPtr, w0 (by native_decide) (by native_decide) h.busPtr,
    w0 (by native_decide) (by native_decide) h.pointLen, h.pointSize,
    es (by native_decide) (by have := h.pointSize; omega) h.point,
    ls (by native_decide) (by native_decide) h.pushLayout, ls (by native_decide) (by native_decide) h.pullLayout,
    ls (by native_decide) (by native_decide) h.countLayout,
    NativeRustcVm.Tables.EWsAt.of_same h.weights (s (n := 384) (by native_decide) (by native_decide))
      (by rw [Array.length_toList, h.weightsSize]), h.weightsSize,
    NativeRustcVm.Tables.EWsAt.of_same h.memory
      (hk.sameIn (by decide : (336, 408) ∈ sideIv) (o := 336) (n := 72) (by native_decide) (by native_decide))
      (by rw [Array.length_toList, h.memorySize]), h.memorySize,
    es (by native_decide) (by rw [h.treesSize]; native_decide) h.trees, h.treesSize,
    ew (by native_decide) (by native_decide) h.betaAt, ew0 (by native_decide) (by native_decide) h.memoryCount,
    ew0 (by native_decide) (by native_decide) h.bytecodeCount,
    EWAt.of_same h.valueAt (hk.sameIn (by decide : (136, 160) ∈ sideIv) (o := 136) (n := 24)
      (by native_decide) (by native_decide)) le_rfl,
    ew (by native_decide) (by native_decide) h.memoryIndex, ew (by native_decide) (by native_decide) h.bytecodeIndex⟩

/-- The pieces of the result already produced before the side calculations. -/
structure SideOutputs (a : NativeRustcVm.Region) (s : TState) (m0 : MachineData) (res : BusResultW)
    (d : Mem 64) : Prop where
  ts : TStateAt d (reg m0 .rdi) a s
  claims : ClaimsWAt d (reg m0 .rcx) res.claims
  bytecode : BcAt m0 res.bytecodePoint res.bytecodeValue d

theorem SideOutputs.keep [Labels] {a : NativeRustcVm.Region} {s0 s : TState} {L : LayoutW}
    {m0 : MachineData} {res : BusResultW} {d d' : Mem 64} (h : VerifyBusBalancePre a s0 L m0)
    (hO : SideOutputs a s m0 res d) {X : BitVec 64 → Prop} (hk : Kept d d')
    (hs : NativeRustcVm.SameOutside d d' X)
    (hX : ∀ q, X q → NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨
      NativeRustcVm.InRange (reg m0 .rdx) busBytecodePointOff q ∨
      NativeRustcVm.InRange (off (reg m0 .rdx) busScratchOff) formBufBytes q) :
    SideOutputs a s m0 res d' := by
  have htc := tc_keep h hk hs (fun q hq ↦ (hX q hq).elim .inl fun hb ↦ .inr (hb.elim
    (fun hb ↦ inRange_mono hb (by rw [busBytecodePointOff_eq, busBytes_eq]; native_decide))
    (inRange_of_off (pre_bus h).2.1 (by rw [busScratchOff_eq, busBytes_eq]; native_decide)))) hO.ts hO.claims
  exact ⟨htc.1, htc.2, hO.bytecode.keep h hs hX⟩

/-- Registers retaining the point and layout pointers across the side calls. -/
structure SideRegs (m0 d : MachineData) : Prop where
  point : reg d .r12 = loc m0 2168
  layout : reg d .r14 = reg m0 .rsi

theorem SideRegs.keep {m0 d d' : MachineData} (h : SideRegs m0 d)
    (he : ∀ r ∈ [Reg64.r12, .r14], reg d' r = reg d r) : SideRegs m0 d' :=
  ⟨(he .r12 (by simp)).trans h.point, (he .r14 (by simp)).trans h.layout⟩

theorem SideRegs.call {m0 d d' : MachineData} (h : SideRegs m0 d)
    (he : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r) : SideRegs m0 d' :=
  ⟨(he .r12 rfl).trans h.point, (he .r14 rfl).trans h.layout⟩

/-- The state before `b45`: the bus holds the bytecode outputs, R13 the bus, RAX the base-field PC. -/
structure AtPush [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w : Array EW) (beta : EW) (pt tv mem : Array EW) (mf bf value : EW) (bp : Array EW)
    (s : TState) (d : MachineData) : Prop where
  fr : St m0 88 d
  locals : SideMem m0 L w pt tv mem beta mf bf value d.dmem
  outputs : SideOutputs a s m0 (resultOf L w beta pt tv mem mf bf value bp) d.dmem
  run : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf value bp, s)
  regs : SideRegs m0 d
  bus : reg d .r13 = reg m0 .rdx
  pc : reg d .rax = (gpow (2 ^ L.logBytecode - 1)).c0.toBitVec

private theorem slot_forms0 (t s : Nat) : (forms0.getD t #[]).getD s #[] = #[] := by
  simp only [forms0, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases tablesW[t]? with
  | none => rfl
  | some _ => rcases s with _ | _ | _ | s <;> rfl

/-- Initialization stores just the zero lengths of the eighteen initially empty forms. -/
theorem forms0_at {d : Mem 64} {p : BitVec 64} (hz : ∀ j < 18, WordAt d (off p (formBufBytes * j)) 0) :
    FormsAt d p forms0 := by
  have hn : nTables = 6 := by native_decide
  have hs : forms0.size = nTables := by
    rw [hn]
    simp only [forms0, Array.size_map]
    native_decide
  have hr : ∀ t (ht : t < forms0.size), forms0[t] = #[#[], #[], #[]] := fun t ht ↦ by simp [forms0]
  refine ⟨hs, fun t ht ↦ by rw [hr t ht]; rfl, fun t ht r hr' ↦ ?_⟩
  have h3 : r < 3 := by rw [hr t ht] at hr'; exact hr'
  have ht6 : t < 6 := by rwa [hs, hn] at ht
  have hh : forms0[t][r] = #[] := by
    have e := slot_forms0 t r
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht,
      Option.getD_some, Array.getElem?_eq_getElem hr', Option.getD_some] at e
    exact e
  rw [hh]
  exact ⟨by simp, hz (3 * t + r) (by omega), fun i hi ↦ by simp at hi⟩

/-- No form has any terms before the first side. -/
theorem fits_forms0 : FitsUpTo forms0 0 := by
  have ht : tablesW.size = nTables := by native_decide
  refine ⟨⟨by simp [forms0, ht], fun row hr ↦ ?_⟩, fun t _ s _ ↦
    ⟨fun h ↦ False.elim (Nat.not_lt_zero s h), fun _ ↦ ?_⟩⟩
  · simp only [forms0, Array.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · unfold slot
    rw [slot_forms0]
    rfl

section
variable [Labels] {m0 d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}

/-- The symbolic address of a local is its frame address. -/
theorem eval_loc (o : Nat) :
    (Sym.ptr 0 o).eval (frameEnv m0 d 7088 rest (fun _ ↦ 0) ret) = loc m0 o := by
  simp [Sym.eval, frameEnv, BitVec.ofInt_natCast]

/-- The symbolic address of a bus slot is interpreted in the caller's output region. -/
theorem eval_bus (o : Nat) :
    (Sym.ptr 1 o).eval (frameEnv m0 d 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) ret) =
      off (reg m0 .rdx) o := by
  simp [Sym.eval, frameEnv, off, BitVec.ofInt_natCast]

theorem write_loc (hm : Match (frameEnv m0 d 7088 rest (fun _ ↦ 0) ret) S d')
    {o : Nat} {v : Sym} {w : UInt64} (ho : o + 8 ≤ 7096)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i))
    (hv : v.eval (frameEnv m0 d 7088 rest (fun _ ↦ 0) ret) = w.toBitVec) :
    WordAt d'.dmem (loc m0 o) w :=
  wordAt_write_eq hm rfl ho v hw hv

/-- The block copies a cubic value from its local words, either to a local or to the bus. -/
theorem copy_ew (hm : Match (frameEnv m0 d 7088 rest (fun _ ↦ 0) ret) S d')
    {r dst src : Nat} {b : BitVec 64} {n : Nat}
    (hb : (frameEnv m0 d 7088 rest (fun _ ↦ 0) ret).regions[r]? = some (b, n))
    (hN : dst + 24 ≤ n) (hw : Wrote r (totalCopy dst src) S) {x : EW}
    (hx : EWAt d.dmem (loc m0 src) x) : EWAt d'.dmem (off b dst) x := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hx
  have hl {i : Nat} {v : UInt64} (hi : i + 8 ≤ 24)
      (hmw : (dst + i, .load 0 (src + i) 8) ∈ totalCopy dst src)
      (h : WordAt d.dmem (loc m0 (src + i)) v) : WordAt d'.dmem (off (off b dst) i) v := by
    change WordAt d'.dmem (off b dst + BitVec.ofNat 64 i) v
    rw [off_add]
    exact wordAt_write_eq hm hb (by omega) _ (hw.find hmw) (load_loc h)
  rw [NativeRustcVm.ewAt_iff]
  exact ⟨by simpa only [off_zero, Nat.add_zero] using hl (i := 0) (by native_decide) (by simp [totalCopy]) (by rwa [Nat.add_zero]),
    hl (i := 8) (by native_decide) (by simp [totalCopy]) (by
      rwa [show loc m0 src + 8#64 = loc m0 (src + 8) from off_add _ _ _] at h1),
    hl (i := 16) (by native_decide) (by simp [totalCopy]) (by
      rwa [show loc m0 src + 16#64 = loc m0 (src + 16) from off_add _ _ _] at h2)⟩

/-- A pointer saved in the bus-address local opens the second symbolic region. -/
theorem match_sideBus {m : MachineData} (fr : St m0 88 m)
    (h104 : WordAt m.dmem (loc m0 104) (UInt64.ofBitVec (reg m0 .rdx))) :
    Match (frameEnv m0 m 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) ret) sideBusS m := by
  rw [busBytes_eq]
  refine match_ofMachine (regions := [(fb m0, 7096), (reg m0 .rdx, 153560)])
    (known := [(.rsp, .ptr 0 88)]) (aliases := [(.load 0 104 8, 1, 0)])
    ⟨rfl, rfl, trivial⟩ ⟨fr.frame.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
  show (frameEnv m0 m 7088 [(reg m0 .rdx, 153560)] (fun _ ↦ 0) ret).load 0 104 8 =
    reg m0 .rdx + BitVec.ofInt 64 0
  rw [load_loc h104, UInt64.toBitVec_ofBitVec, ofInt_zero64, BitVec.add_zero]

omit [Labels] in
theorem slice_at {m : MachineData} {p n : BitVec 64} {xs : Array EW} (hn : n.toNat = xs.size)
    (hx : EWsAt m.dmem p xs.toList) : slice m p n = xs := by
  have he := NativeRustcVm.ewsOf_of_ewsAt hx
  rw [Array.length_toList] at he
  rw [slice, hn, he]

end

section
variable [Labels] {m0 : MachineData} {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW}

/-- Writes before the bytecode outputs or inside the scratch never change the bytecode outputs. -/
theorem side_bus_written {d : MachineData} {ret : BitVec 64} {S : SState}
    (h : VerifyBusBalancePre a s0 L m0) {lo hi lo' hi' : Nat} (hW : W01 lo hi lo' hi' S)
    (hh : hi ≤ 7088) (hb : hi' ≤ busBytes) {q : BitVec 64}
    (hw : Written (frameEnv m0 d 7088 [(reg m0 .rdx, busBytes)] (fun _ ↦ 0) ret) S q) :
    NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨
      NativeRustcVm.InRange (off (reg m0 .rdx) lo') (hi' - lo') q :=
  (written_fb1_iv (pre_stack h) N_ge (fun w hw ↦ (hW w hw).imp
    (fun h ↦ ⟨h.1, le_trans h.2.2 hh⟩) id) hb (pre_bus h).2.1 hw).imp
    (frame_stack (pre_stack h)) id

/-- A member of the watched frame intervals survives a call writing a disjoint local. -/
theorem keep_local_call (h : VerifyBusBalancePre a s0 L m0) {d d' : MachineData}
    {c N o n : Nat} {ivs : List (Nat × Nat)} (hsp : rspOf d = loc m0 c) (hc : c ≤ 7088)
    (hle : 7088 - c + N ≤ NN) (ho : o + n ≤ 7088)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow d N) N q ∨ NativeRustcVm.InRange (loc m0 o) n q))
    (hhi : ivs.all (fun p ↦ decide (p.2 ≤ 7088)) = true)
    (hlo : ivs.all (fun p ↦ decide (c ≤ p.1)) = true)
    (hd : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + n ≤ p.1)) = true) :
    KeepIv ivs m0 d.dmem d'.dmem :=
  keepIv_call (pre_stack h) hsp hc hle hs hhi hlo fun _ hj ↦
    loc_notIn (pre_stack h) (by have := inIv_lt hhi hj; omega) (by omega) (inIv_apart hd hj)

/-- Accumulation leaves the side arguments and any already saved totals outside its result slot. -/
theorem keep_acc_call (h : VerifyBusBalancePre a s0 L m0) {d d' : MachineData}
    {o : Nat} {ivs : List (Nat × Nat)} (hsp : rspOf d = loc m0 0) (ho : o + 32 ≤ 7088)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow d accumulateSideStack) accumulateSideStack q ∨ AccWrites m0 o q))
    (hhi : ivs.all (fun p ↦ decide (p.2 ≤ 7088)) = true)
    (hlo : ivs.all (fun p ↦ decide (0 ≤ p.1)) = true)
    (hd : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + 32 ≤ p.1)) = true) :
    KeepIv ivs m0 d.dmem d'.dmem := by
  refine keepIv_call (pre_stack h) hsp (by native_decide) le_acc hs hhi hlo fun j hj hz ↦ ?_
  have hj' : j + 1 ≤ 7088 := by have := inIv_lt hhi hj; omega
  have hb (x n : Nat) (hx : x + n ≤ 153560)
      (hr : NativeRustcVm.InRange (off (reg m0 .rdx) x) n (loc m0 j)) : False :=
    bus_notLoc h hx hj' hr (loc_inR (pre_stack h) (Nat.le_refl _) (by omega) (by omega))
  rcases hz with hz | hz | hz
  · exact loc_notIn (pre_stack h) (by omega) (by omega) (inIv_apart hd hj) hz
  · exact hb 0 formsBytes (by change 0 + busPointOff ≤ 153560; rw [busPointOff_eq]; native_decide) (by rwa [off_zero])
  · exact hb busScratchOff formBufBytes (by rw [busScratchOff_eq]; native_decide) hz

theorem acc_outputs (h : VerifyBusBalancePre a s0 L m0) {d d' : MachineData} {o : Nat}
    (hsp : rspOf d = loc m0 0) (ho : o + 32 ≤ 7088)
    {s : TState} {res : BusResultW} (hout : SideOutputs a s m0 res d.dmem) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow d accumulateSideStack) accumulateSideStack q ∨ AccWrites m0 o q)) :
    SideOutputs a s m0 res d'.dmem :=
  hout.keep h hk hs fun _ hq ↦ hq.elim
    (fun hs ↦ .inl (callee_stack (pre_stack h) hsp (by native_decide) le_acc hs))
    fun hq ↦ hq.elim (fun hs ↦ .inl (loc_stack (pre_stack h) ho hs)) fun hq ↦ hq.elim
      (fun hf ↦ .inr (.inl (inRange_mono hf (by
        change busPointOff ≤ busBytecodePointOff; rw [busPointOff_eq, busBytecodePointOff_eq]; native_decide))))
      (.inr ∘ .inr)

end

section
variable [Host] {m0 : MachineData} {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {k : Nat}

/-- Restore the body RSP after an accumulation; acceptance follows from its `Some` option. -/
theorem side_test (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0) {b : List Directive}
    {j next : Nat} (hin : b.IsInfixAt code j) (hne : b ≠ []) (hnext : j + b.length = next)
    {c : SBool} (hx : exec b (fS 8) = some (after b (fS 8), .cond c lF))
    (hok : TestOk (after b (fS 8))) {m : MachineData} (fr : St m0 8 m)
    (hc : c.eval (frameEnv m0 m 7088 [] (fun _ ↦ 0) 0) = false)
    (cont : ∀ m', St m0 88 m' → m'.dmem = m.dmem → (∀ r ∈ nsp, reg m' r = reg m r) →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m', Host.addrOf (k + next)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + j)⟩ := by
  have hwf := wf0 h fr.frame.kept (vars := fun _ ↦ 0) (ret := 0)
  refine exec_then (infix_of hin hne hp) hx hwf nofun (match_fS fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hmem, hregs⟩ := hok
  have hf := (fr.block0 (pre_stack h) N_ge hwf hm hmid slots_le (by simp [hmem])).1
  have hpc' : st.pc = Host.addrOf (k + next) := by
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, hnext] at hpc
    exact hpc
  exact at_pc hpc' (cont st.data hf (hm.dmem_eq hwf hmem) (fun r hr ↦ hregs.reg hm hr))

end

theorem keep_side_append {m0 : MachineData} {d d' : Mem 64} {xs : List (Nat × Nat)}
    (hk : KeepIv (sideIv ++ xs) m0 d d') : KeepIv sideIv m0 d d' :=
  fun j ⟨p, hp, hlo, hhi⟩ ↦ hk j ⟨p, List.mem_append_left _ hp, hlo, hhi⟩

theorem stack_outputs [Labels] {a : NativeRustcVm.Region} {s0 s : TState} {L : LayoutW}
    {m0 : MachineData} {res : BusResultW} {d d' : Mem 64} (h : VerifyBusBalancePre a s0 L m0)
    (ho : SideOutputs a s m0 res d) (hk : Kept d d')
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (stackBelow m0 NN) NN)) :
    SideOutputs a s m0 res d' :=
  ho.keep h hk hs (fun _ ↦ .inl)

theorem forms_stack [Labels] {m0 : MachineData} {a : NativeRustcVm.Region} {s0 : TState}
    {L : LayoutW} {d d' : Mem 64} {F : Array (Array FormW)}
    (h : VerifyBusBalancePre a s0 L m0) (hF : FormsAt d (reg m0 .rdx) F)
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (stackBelow m0 NN) NN)) :
    FormsAt d' (reg m0 .rdx) F :=
  FormsAt.of_same hF (Same.of_sameOutside hs fun i hi hq ↦
    NativeRustcVm.Apart.not_inRange_add (pre_bus h).2.2.2.2.1 (pre_bus h).2.1
      (noWrap_stackBelow (pre_stack h)) (lt_of_lt_of_le hi formsBytes_le) (inRange_mono hq (by omega)))

theorem local_call_stack [Labels] {m0 d d' : MachineData} {a : NativeRustcVm.Region} {s0 : TState}
    {L : LayoutW} (h : VerifyBusBalancePre a s0 L m0) {c N o n : Nat}
    (hsp : rspOf d = loc m0 c) (hc : c ≤ 7088) (hle : 7088 - c + N ≤ NN) (ho : o + n ≤ 7088)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow d N) N q ∨ NativeRustcVm.InRange (loc m0 o) n q)) :
    NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow m0 NN) NN) :=
  NativeRustcVm.SameOutside.mono hs fun _ hhq ↦
    hhq.elim (callee_stack (pre_stack h) hsp hc hle) (loc_stack (pre_stack h) ho)

theorem point_len_nat {pt : Array EW} (h : pt.size ≤ 63) :
    pt.size.toUInt64.toBitVec.toNat = pt.size := by
  rw [UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- Read the tree total at its cubic stride. -/
theorem side_tree {m0 : MachineData} {L : LayoutW} {w pt tv mem : Array EW}
    {beta mf bf value : EW} {d : Mem 64} (h : SideMem m0 L w pt tv mem beta mf bf value d)
    {i : Nat} (hi : i < 3) : EWAt d (loc m0 (2088 + 24 * i)) (tv.getD i 0) := by
  have hit : i < tv.size := by rwa [h.treesSize]
  have hh := NativeRustcVm.Transcript.ewsAt_iff.mp h.trees i (by rwa [Array.length_toList])
  rw [off_off, Array.getElem_toList] at hh
  simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hit, Option.getD_some] using hh

/-- The fingerprint spec reads only the first six sampled weights. -/
theorem fp_model {m0 d d' : MachineData} {L : LayoutW} {w pt tv mem : Array EW}
    {beta mf bf value p x y : EW} (hs : SideMem m0 L w pt tv mem beta mf bf value d.dmem)
    (ha : FpArgs m0 d) (hf : FingerprintsPost d d')
    (hp : EWAt d.dmem (loc m0 408) p) (hx : EWAt d.dmem (loc m0 432) x)
    (hy : EWAt d.dmem (loc m0 456) y) :
    EWsAt d'.dmem (loc m0 3680)
      (fingerprints w mem (pt.extract 0 L.logMemory) (pt.extract 0 L.logBytecode) value p x y).toList := by
  have hsplit : (w.extract 0 6).toList ++ (w.extract 6 w.size).toList = w.toList := by
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (l := w.toList.drop 6)
      (by rw [List.length_drop, Array.length_toList]), List.take_append_drop]
  have hW := hs.weights
  rw [← hsplit] at hW
  have h6 := NativeRustcVm.ewsOf_of_ewsAt (NativeRustcVm.ewsAt_append_iff.mp hW).1
  have hsz : (w.extract 0 6).toList.length = 6 := by simp [hs.weightsSize]
  rw [hsz] at h6
  have hmem := NativeRustcVm.ewsOf_of_ewsAt hs.memory
  rw [Array.length_toList, hs.memorySize] at hmem
  have he := hf.1
  dsimp only at he
  rw [ha.out, ha.weights, ha.memory, ha.memoryIndex, ha.bytecodeIndex, ha.value, ha.pc, ha.memoryCount,
    ha.bytecodeCount, h6, hmem, Array.toArray_toList, Array.toArray_toList,
    NativeRustcVm.ewOf_of_ewAt hs.memoryIndex, NativeRustcVm.ewOf_of_ewAt hs.bytecodeIndex,
    NativeRustcVm.ewOf_of_ewAt hs.valueAt, NativeRustcVm.ewOf_of_ewAt hp,
    NativeRustcVm.ewOf_of_ewAt hx, NativeRustcVm.ewOf_of_ewAt hy] at he
  simpa only [fingerprints, fingerprintsAtIndices, Array.extract_extract, Nat.zero_add,
    Nat.min_eq_left (by decide : 3 ≤ 6), Nat.min_self] using he
end

end NativeRustcVmX64.Bus.VerifyBusBalance
