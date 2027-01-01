module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Keep
public import NativeRustcVmArm.Bus.VerifyBusBalance.ValuePre

/-! Read back the preserved input regions and use the exact symbolic register and word values. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

@[expose] public section

structure SideRegs (m0 m : MachineData) (pt : Array EW) : Prop where
  bus : m.regs.getXReg .X19 = m0.regs.X3
  layout : m.regs.getXReg .X20 = m0.regs.X1
  count : (m.regs.getXReg .X22).toNat = pt.size
  point : (m.regs.getXReg .X23).toBitVec = loc m0 3456
  buf : (m.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

theorem match_side (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData} (hf : Body m0 m)
    {known : List (XReg × Sym)} {aliases : List (Sym × Nat × Int)}
    (hr : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (sideEnv m0 m)) known)
    (ha : AllOf (fun p ↦ p.1.eval (sideEnv m0 m) =
      (sideEnv m0 m).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases := by exact trivial) :
    Match (sideEnv m0 m) (init [(7088,true),(lit% busBytes,false)] (.ptr 0 0) known [] [] aliases) m :=
  match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned (pre_stack h) N_ge rfl, rfl, nofun, trivial⟩
    (by change m.regs.SP.toBitVec = base m0 7088 + 0#64; rw [BitVec.add_zero]; exact hf.sp)
    hr trivial trivial ha

omit [Labels] in
theorem SideRegs.keep {m m' : MachineData} {pt : Array EW}
    (h : SideRegs m0 m pt) (hr : RegsEq sideRegs m m') : SideRegs m0 m' pt := by
  exact ⟨(hr .X19 (by simp [sideRegs])).trans h.bus, (hr .X20 (by simp [sideRegs])).trans h.layout,
    (congrArg UInt64.toNat (hr .X22 (by simp [sideRegs]))).trans h.count,
    (congrArg UInt64.toBitVec (hr .X23 (by simp [sideRegs]))).trans h.point,
    (congrArg UInt64.toBitVec (hr .X24 (by simp [sideRegs]))).trans h.buf⟩

omit [Labels] in
theorem regs_saved {m m' : MachineData} (h : Saved m m') : RegsEq sideRegs m m' :=
  regsEq_call h.1 (by decide)

theorem read_word {m : MachineData} {o : Nat} {v : UInt64}
    (hw : NativeRustcVm.WordAt m.dmem (loc m0 o) v) :
    (Sym.load 0 o 8).eval (sideEnv m0 m) = v.toBitVec :=
  Transcript.load_ofMachine (b := base m0 7088) (n := 7088) rfl hw

theorem read_ptr {m : MachineData} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (sideEnv m0 m) = (UInt64.ofBitVec (loc m0 o)).toBitVec :=
  ptr_eval o

theorem write_ew {m m' : MachineData} {S : SState} {r : Nat} {b : BitVec 64} {size o : Nat}
    (hm : Match (sideEnv m0 m) S m') (hb : (sideRegions m0)[r]? = some (b,size))
    (ho : o + 24 ≤ size) {x : EW} {v0 v1 v2 : Sym}
    (hw : WordValues S r (triple o v0 v1 v2))
    (e0 : v0.eval (sideEnv m0 m) = x.c0.toBitVec)
    (e1 : v1.eval (sideEnv m0 m) = x.c1.toBitVec)
    (e2 : v2.eval (sideEnv m0 m) = x.c2.toBitVec) :
    NativeRustcVm.EWAt m'.dmem (off b o) x := by
  have h0 := Transcript.wordAt_write hm hb (o := o) (v := v0) (by omega) (hw.get (by simp [triple]))
  have h1 := Transcript.wordAt_write hm hb (o := o+8) (v := v1) (by omega) (hw.get (by simp [triple]))
  have h2 := Transcript.wordAt_write hm hb (o := o+16) (v := v2) (by omega) (hw.get (by simp [triple]))
  rw [e0, UInt64.ofBitVec_toBitVec] at h0
  rw [e1, UInt64.ofBitVec_toBitVec] at h1
  rw [e2, UInt64.ofBitVec_toBitVec] at h2
  simpa only [NativeRustcVm.ewAt_iff, off, NativeRustcVm.addr_add_add] using And.intro h0 (And.intro h1 h2)

omit [Labels] in
theorem WordValues.sub {S : SState} {r : Nat} {xs ys : List (Nat × Sym)} (h : WordValues S r xs)
    (hy : ∀ p ∈ ys, p ∈ xs) : WordValues S r ys :=
  List.all_eq_true.mpr fun p hp ↦ List.all_eq_true.mp h p (hy p hp)

omit [Labels] in
theorem RegValues.sub {S : SState} {xs ys : List (XReg × Sym)} (h : RegValues S xs)
    (hy : ∀ p ∈ ys, p ∈ xs) : RegValues S ys :=
  List.all_eq_true.mpr fun p hp ↦ List.all_eq_true.mp h p (hy p hp)

theorem copy_ew {m m' : MachineData} {S : SState} {r : Nat} {b : BitVec 64} {size dst src : Nat}
    (hm : Match (sideEnv m0 m) S m') (hb : (sideRegions m0)[r]? = some (b,size))
    (hd : dst + 24 ≤ size) (hw : WordValues S r (copyWords dst src)) {x : EW}
    (hx : NativeRustcVm.EWAt m.dmem (loc m0 src) x) : NativeRustcVm.EWAt m'.dmem (off b dst) x := by
  obtain ⟨h0,h1,h2⟩ := NativeRustcVm.ewAt_iff.mp hx
  simp only [NativeRustcVm.addr_add_add] at h1 h2
  exact write_ew hm hb hd hw (read_word h0) (read_word h1) (read_word h2)

theorem write_arg {m m' : MachineData} {S : SState} {xs : List (Nat × Sym)}
    (hm : Match (sideEnv m0 m) S m') (hf : Body m0 m') (hw : WordValues S 0 xs)
    {o : Nat} {v : Sym} (hv : (o,v) ∈ xs) (ho : o+8 ≤ 7088) :
    stackArg m' o = UInt64.ofBitVec (v.eval (sideEnv m0 m)) :=
  stackArg_of hf.sp (Transcript.wordAt_write hm (r := 0) rfl ho (hw.get hv))

theorem acc_ready {m m' : MachineData} {S : SState} {pt : Array EW}
    (hm : Match (sideEnv m0 m) S m') (K : SideRegs m0 m pt)
    {side o ol nb : Nat} {it : NativeRustcVm.Data.Item} (hr : RegValues S (accRegs side o ol it nb))
    (hs : side < 3) (hn : nb = (sideBlocks side).length) (hn' : nb < 64) : AccReady m0 m' side o ol it := by
  refine ⟨reg_ptr (x := .X0) o hm (hr.get (by simp [accRegs])),
    (reg_of hm (r := .X1) (r' := .X19) (hr.get (by simp [accRegs]))).trans K.bus, ?_, ?_,
    hm.regs .X4 (.label (itemLabel it)) (hr.get (by simp [accRegs])), ?_,
    (reg_of hm (r := .X6) (r' := .X20) (hr.get (by simp [accRegs]))).trans K.layout,
    reg_ptr (x := .X7) ol hm (hr.get (by simp [accRegs]))⟩
  · change (m'.regs.getXReg .X2).toBitVec = _
    rw [hm.regs .X2 (.bin .add .W64 (.reg .X19) (.lit lit% busScratchOff)) (hr.get (by simp [accRegs]))]
    change BinOp.apply .add .W64 (m.regs.getXReg .X19).toBitVec (BitVec.ofNat 64 lit% busScratchOff) = _
    rw [K.bus]
    simp only [BinOp.apply, low_W64, ext_W64, scratch, busScratchOff_eq, off]
  · change (m'.regs.getXReg .X3).toNat = _
    rw [← UInt64.toNat_toBitVec, reg_lit hm (r := .X3) (n := side) (hr.get (by simp [accRegs]))]
    exact NativeRustcVm.toNat_ofNat_of_lt (by omega)
  · change (m'.regs.getXReg .X5).toNat = _
    rw [← UInt64.toNat_toBitVec, reg_lit hm (r := .X5) (n := nb) (hr.get (by simp [accRegs])), ← hn]
    exact NativeRustcVm.toNat_ofNat_of_lt (by omega)

omit [Labels] in
/-- Read the values used by the side calls from their untouched intervals. -/
theorem ClaimInputs.sideKeep {d d' : Mem 64} {sp w pt tv : Array EW} {beta : EW}
    (h : ClaimInputs m0 L sp w pt tv beta d) (hk : KeepIv sharedIv m0 d d') :
    ClaimInputs m0 L sp w pt tv beta d' := by
  have hp := h.pt_size
  refine ⟨BusLayoutWAt.of_same h.push (hk.sameIn (lo := 232) (hi := 2992) (by decide) (by decide) (by decide)),
    BusLayoutWAt.of_same h.pull (hk.sameIn (lo := 232) (hi := 2992) (by decide) (by decide) (by decide)),
    BusLayoutWAt.of_same h.count (hk.sameIn (lo := 232) (hi := 2992) (by decide) (by decide) (by decide)),
    ?_, h.sp_size, ?_, h.w_size, ?_, ?_, h.tv_size, ?_, hp⟩
  · exact NativeRustcVm.Tables.EWsAt.of_same h.slotAt
      (hk.sameIn (lo := 232) (hi := 2992) (n := 96) (by decide) (by decide) (by decide))
      (by rw [Array.length_toList, h.sp_size])
  · exact NativeRustcVm.Tables.EWsAt.of_same h.weights
      (hk.sameIn (lo := 2992) (hi := 4968) (n := 384) (by decide) (by decide) (by decide))
      (by rw [Array.length_toList, h.w_size])
  · exact NativeRustcVm.Layout.EWAt.of_same h.betaAt
      (hk.sameIn (lo := 6920) (hi := 6992) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  · exact NativeRustcVm.Tables.EWsAt.of_same h.tvAt
      (hk.sameIn (lo := 2992) (hi := 4968) (n := 72) (by decide) (by decide) (by decide))
      (by rw [Array.length_toList, h.tv_size])
  · exact NativeRustcVm.Tables.EWsAt.of_same h.pointAt
      (hk.sameIn (lo := 2992) (hi := 4968) (n := 1512) (by decide) (by decide) (by decide))
      (by rw [Array.length_toList]; omega)

omit [Labels] in
theorem ClaimScalars.sideKeep {d d' : Mem 64} {mem : Array EW} {mf bf : EW}
    (h : ClaimScalars m0 mem mf bf d) (hk : KeepIv sharedIv m0 d d') : ClaimScalars m0 mem mf bf d' := by
  refine ⟨NativeRustcVm.Tables.EWsAt.of_same h.memAt
    (hk.sameIn (lo := 6480) (hi := 6720) (n := 72) (by decide) (by decide) (by decide))
    (by rw [Array.length_toList, h.mem_size]), h.mem_size, ?_, ?_⟩
  · exact NativeRustcVm.Layout.EWAt.of_same h.mfAt
      (hk.sameIn (lo := 6920) (hi := 6992) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  · exact NativeRustcVm.Layout.EWAt.of_same h.bfAt
      (hk.sameIn (lo := 6920) (hi := 6992) (n := 24) (by decide) (by decide) (by decide)) le_rfl

omit [Labels] in
theorem tv_at {m : MachineData} {sp w pt tv : Array EW} {beta : EW}
    (I : ClaimInputs m0 L sp w pt tv beta m.dmem) {i : Nat} (hi : i < 3) :
    NativeRustcVm.EWAt m.dmem (loc m0 (3376+24*i)) (tv.getD i 0) := by
  have hi' : i < tv.size := I.tv_size ▸ hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  have e := NativeRustcVm.ewsAt_iff.mp I.tvAt i (by simp [hi'])
  simpa only [Array.getElem_toList, NativeRustcVm.addr_add_add] using e

end

end NativeRustcVmArm.Bus.VerifyBusBalance
