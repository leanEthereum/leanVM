module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Frame

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region EWAt EWsAt)
open NativeRustcVm.KeccakGkr (off)
open NativeVm.Math.Keccak (windowPrefix_size windowPrefix_getD ofK_shift_eq_ofNat)
open LeanVM.Protocol.Verifier (Window)
open NativeRustcVmArm.Vm.KeccakOpen

@[expose] public section

/-- The compiler emits the same two-block bit loop twice, with a different register allocation. -/
inductive Side where
  | first | second

def Side.ptr : Side → XReg | .first => .X25 | .second => .X21
def Side.stop : Side → XReg | .first => .X27 | .second => .X29
def Side.count : Side → XReg | .first => .X21 | .second => .X28
def Side.factor0 : Side → XReg | .first => .X28 | .second => .X25
def Side.factor1 : Side → XReg | .first => .X29 | .second => .X27
def Side.readOff : Side → Nat
  | .first => NativeRustcVmArm.Vm.KeccakOpen.b28Offset
  | .second => NativeRustcVmArm.Vm.KeccakOpen.b33Offset
def Side.doneOff : Side → Nat
  | .first => NativeRustcVmArm.Vm.KeccakOpen.b30Offset
  | .second => NativeRustcVmArm.Vm.KeccakOpen.b35Offset

structure BitsAt (side : Side) (m : MachineData) (win : Window) (factor : EW)
    (row : Array EW) (j : Nat) (st : MachineData) : Prop where
  body : Body m st
  ptr : (st.regs.getXReg side.ptr).toBitVec = cell m (win.fromBit + j)
  stop : (st.regs.getXReg side.stop).toBitVec = cell m (win.fromBit + win.len)
  count : (st.regs.getXReg side.count).toBitVec = BitVec.ofNat 64 (win.toBit + j)
  factor0 : st.regs.getXReg side.factor0 = factor.c0
  factor1 : st.regs.getXReg side.factor1 = factor.c1
  one : st.regs.X26 = 1
  row : EWsAt st.dmem (comRowA m) (windowPrefix row win.fromBit win.toBit j factor).toList

/-- Properties preserved through a bit loop, including the outer word index in X23. -/
structure BitTrace (m st st' : MachineData) : Prop where
  kept : Kept st.dmem st'.dmem
  same : SameOutside st.dmem st'.dmem (BitWrites m)
  x19 : st'.regs.X19 = st.regs.X19
  x23 : st'.regs.X23 = st.regs.X23
  x24 : st'.regs.X24 = st.regs.X24
  x26 : st'.regs.X26 = st.regs.X26

end

public section

private def Side.rd : Side → List Directive | .first => b28 | .second => b33
private def Side.wr : Side → List Directive | .first => b29 | .second => b34
private def Side.wrOff : Side → Nat
  | .first => NativeRustcVmArm.Vm.KeccakOpen.b29Offset
  | .second => NativeRustcVmArm.Vm.KeccakOpen.b34Offset
private def Side.loopLabel : Side → Label | .first => label_16 | .second => label_19
private abbrev Side.ss (side : Side) := bitS side.ptr
private abbrev Side.rdAfter (side : Side) := after side.rd side.ss
private abbrev Side.wrAfter (side : Side) := after side.wr side.ss

private theorem Side.rdCert (side : Side) :
    exec side.rd side.ss = some (side.rdAfter, .call NativeRustcVmArm.Vm.EWMul.entryLabel) := by
  cases side <;> first | exact e28 | exact e33

private theorem Side.wrCert (side : Side) : exec side.wr side.ss = some (side.wrAfter,
    .cond (.not (.cmp .eq .W64 (.ptr 0 16) (.reg side.stop))) side.loopLabel) := by
  cases side <;> first | exact e29 | exact e34

private theorem Side.rdIn (side : Side) : side.rd.IsInfixAt code side.readOff := by
  cases side <;> first | exact b28_in_code | exact b33_in_code

private theorem Side.wrIn (side : Side) : side.wr.IsInfixAt code side.wrOff := by
  cases side <;> first | exact b29_in_code | exact b34_in_code

private theorem Side.fall (side : Side) : side.wrOff + side.wr.length = side.doneOff := by
  cases side <;> rfl

private theorem Side.ret (side : Side) : side.readOff + side.rd.length = side.wrOff := by
  cases side <;> rfl

private theorem Side.target [Host] {k : Nat} (side : Side) (hp : Placed code k) :
    Labels.label side.loopLabel = Host.addrOf (k + side.readOff) := by
  cases side
  · exact hp.label (j := b28Offset) label_16_at
  · exact hp.label (j := b33Offset) label_19_at

private theorem BitTrace.trans {m x y z : MachineData} (h : BitTrace m x y) (h' : BitTrace m y z) :
    BitTrace m x z :=
  ⟨fun _ hq ↦ h'.kept _ (h.kept _ hq), NativeRustcVm.SameOutside.trans' h.same h'.same,
    h'.x19.trans h.x19, h'.x23.trans h.x23, h'.x24.trans h.x24, h'.x26.trans h.x26⟩

private theorem match_bit [Labels] (side : Side) {st : MachineData} {ptr : BitVec 64}
    (hx : (st.regs.getXReg side.ptr).toBitVec = ptr) :
    Match (Env.ofMachine st [(ptr, 16)]) side.ss st := by
  cases side <;>
    exact match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by change _ = ptr + 0#64; rw [BitVec.add_zero]; exact hx, trivial⟩
      trivial trivial trivial

private theorem bitNat (n : Nat) :
    UInt64.ofBitVec (BinOp.apply .lslv .W64 1#64 (BitVec.ofNat 64 n)) = (1 : UInt64) <<< n.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_shiftLeft, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.toUInt64]

private theorem cell_next (m : MachineData) (i : Nat) :
    cell m i + 16#64 = cell m (i + 1) := by
  change (comRowA m + BitVec.ofNat 64 (16 * i)) + BitVec.ofNat 64 16 = _
  rw [NativeRustcVm.addr_add_add]
  congr 2

private theorem cell_ne (m : MachineData) {i j : Nat} (hi : i ≤ 64) (hj : j ≤ 64) (hne : i ≠ j) :
    cell m i ≠ cell m j := by
  intro h
  have he : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * j) := by
    change comRowA m + BitVec.ofNat 64 (16 * i) = comRowA m + BitVec.ofNat 64 (16 * j) at h
    bv_omega
  have hh := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 16 * j < 2 ^ 64 by omega)] at hh
  omega

private theorem cell_row_update {m : MachineData} {d d' : DataMem} {row : Array EW} {j : Nat}
    {win : Window} {factor : EW} (hrow : row.size = 64) (hj : win.fromBit + j < 64)
    (hn : NoWrap (comRowA m) 1024)
    (hs : SameOutside d d' (InRange (cell m (win.fromBit + j)) 16))
    (ha : EWsAt d (comRowA m) (windowPrefix row win.fromBit win.toBit j factor).toList)
    (hw : EWAt d' (cell m (win.fromBit + j))
      ((windowPrefix row win.fromBit win.toBit j factor).getD (win.fromBit + j) 0 +
        factor * EW.ofNat (2 ^ (win.toBit + j)))) :
    EWsAt d' (comRowA m) (windowPrefix row win.fromBit win.toBit (j + 1) factor).toList := by
  apply ElemsAt.ewsAt
  intro i hi
  rw [Array.length_toList, windowPrefix_size, hrow] at hi
  have hi' : i < row.size := by omega
  dsimp only
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
  by_cases h : i = win.fromBit + j
  · subst i
    rw [windowPrefix_getD _ _ _ _ _ hi'] at hw ⊢
    have hlt : win.fromBit + j < win.fromBit + (j + 1) := by omega
    have hle : win.fromBit ≤ win.fromBit + j := by omega
    simpa only [hle, hlt, true_and, Nat.lt_irrefl, ite_false, ite_true, Nat.add_sub_cancel_left] using hw
  · have heq : (windowPrefix row win.fromBit win.toBit (j + 1) factor).getD i 0 =
        (windowPrefix row win.fromBit win.toBit j factor).getD i 0 := by
      rw [windowPrefix_getD _ _ _ _ _ hi', windowPrefix_getD _ _ _ _ _ hi']
      have he : (win.fromBit ≤ i ∧ i < win.fromBit + (j + 1)) ↔
          (win.fromBit ≤ i ∧ i < win.fromBit + j) := by omega
      simp only [he]
    rw [heq]
    have hh := ewsAt_getD ha (i := i) (by rwa [windowPrefix_size])
    apply NativeRustcVm.BytesAt.of_sameOutside hh hs
    intro x hx
    rw [NativeRustcVm.length_ewBytes] at hx
    change ¬ InRange (cell m (win.fromBit + j)) 16 (cell m i + BitVec.ofNat 64 x)
    have hap : Apart (cell m i) 16 (cell m (win.fromBit + j)) 16 := by
      apply NativeRustcVm.apart_of_le hn (by omega) (by omega)
      omega
    exact NativeRustcVm.Apart.not_inRange hap (NativeRustcVm.NoWrap.sub hn (by omega))
      (NativeRustcVm.NoWrap.sub hn (by omega)) (NativeRustcVm.inRange_add hx (by omega))

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m : MachineData}

private theorem bit_step (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (side : Side) {row : Array EW} {win : Window} {factor : EW} {j : Nat}
    (hrow : row.size = 64) (hfrom : win.fromBit + win.len ≤ 64) (hto : win.toBit + win.len ≤ 64)
    (hj : j < win.len) {st : MachineState} (hpc : st.pc = Host.addrOf (k + side.readOff))
    (hi : BitsAt side m win factor row j st.data) :
    Eventually (step1 Host.exe) (fun u ↦ BitTrace m st.data u.data ∧
      (if j + 1 = win.len then u.pc = Host.addrOf (k + side.doneOff) else
        u.pc = Host.addrOf (k + side.readOff)) ∧ BitsAt side m win factor row (j + 1) u.data) st := by
  let i := win.fromBit + j
  let old := (windowPrefix row win.fromBit win.toBit j factor).getD i 0
  have hi64 : i < 64 := by dsimp [i]; omega
  have hcell := cell_ok h hi64
  let env := Env.ofMachine st.data [(cell m i, 16)]
  have he : env.WF := wf_one (Mapped.kept' hcell.1 hi.body.kept) hcell.2
  have hm := match_bit side hi.ptr
  refine exec_at (side.rdIn.trans hp.1 (by cases side <;> decide)) side.rdCert he hpc hm fun u hu hpu ↦ ?_
  rw [Nat.add_assoc, side.ret] at hpu
  have hb : Body m u.data := hi.body.of_block hm hu he rfl all_slots (by cases side <;> decide)
  have hd : u.data.dmem = st.data.dmem := hu.dmem_eq he (by cases side <;> rfl)
  have hkeep := KeccakGkr.Match.regs_keep hm hu
    [.X19, .X23, .X24, .X26, side.stop, side.factor0, side.factor1] (by cases side <;> decide)
  obtain ⟨hl, hh⟩ := load_ew (env := env) (r := 0) (o := 0) (x := old) (by
    change EWAt st.data.dmem (cell m i + BitVec.ofNat 64 0) old
    rw [NativeRustcVm.addr_add_zero]
    exact ewsAt_getD hi.row (by rw [windowPrefix_size, hrow]; exact hi64))
  have hold0 : u.data.regs.X20 = old.c0 := UInt64.toBitVec_inj.mp
    ((hu.regs .X20 (.load 0 0 8) (by cases side <;> rfl)).trans hl)
  have hold1 : u.data.regs.X22 = old.c1 := UInt64.toBitVec_inj.mp
    ((hu.regs .X22 (.load 0 8 8) (by cases side <;> rfl)).trans hh)
  have hptr : (u.data.regs.getXReg side.ptr).toBitVec = cell m i := by
    rw [hu.regs side.ptr (.ptr 0 0) (by cases side <;> rfl)]
    exact NativeRustcVm.addr_add_zero _
  have hcount : (u.data.regs.getXReg side.count).toBitVec = BitVec.ofNat 64 (win.toBit + (j + 1)) := by
    rw [hu.regs side.count (.bin .add .W64 (.reg side.count) (.lit 1)) (by cases side <;> rfl)]
    sym_simp
    change (st.data.regs.getXReg side.count).toBitVec + 1#64 = _
    rw [hi.count, ← BitVec.ofNat_add]
    congr 1
  have h0 : u.data.regs.X0 = factor.c0 := by
    apply UInt64.toBitVec_inj.mp
    change (u.data.regs.getXReg .X0).toBitVec = _
    rw [hu.regs .X0 (.reg side.factor0) (by cases side <;> rfl)]
    exact congrArg UInt64.toBitVec hi.factor0
  have h1 : u.data.regs.X1 = factor.c1 := by
    apply UInt64.toBitVec_inj.mp
    change (u.data.regs.getXReg .X1).toBitVec = _
    rw [hu.regs .X1 (.reg side.factor1) (by cases side <;> rfl)]
    exact congrArg UInt64.toBitVec hi.factor1
  have h2 : u.data.regs.X2 = (1 : UInt64) <<< (win.toBit + j).toUInt64 := by
    rw [← bitNat]
    apply UInt64.toBitVec_inj.mp
    change (u.data.regs.getXReg .X2).toBitVec = _
    rw [hu.regs .X2 (.bin .lslv .W64 (.reg .X26) (.reg side.count)) (by cases side <;> rfl)]
    change BinOp.apply .lslv .W64 st.data.regs.X26.toBitVec (st.data.regs.getXReg side.count).toBitVec = _
    rw [hi.one, hi.count, UInt64.toBitVec_ofBitVec]
    rfl
  have h3 : u.data.regs.X3 = 0 := UInt64.toBitVec_inj.mp
    (hu.regs .X3 (.lit 0) (by cases side <;> rfl))
  refine call_then hpu hmul (hb.stackOk h.1 (by decide) (by decide)) fun v hpv hv ↦ ?_
  obtain ⟨v0, v1, hsame, hsv⟩ := hv
  let prod := factor * EW.ofNat (2 ^ (win.toBit + j))
  have v0' : v.data.regs.X0 = prod.c0 := by
    rw [v0, h0, h1, h2, h3]
    change (factor * EW.ofK _).c0 = prod.c0
    rw [ofK_shift_eq_ofNat (by omega : win.toBit + j < 64)]
  have v1' : v.data.regs.X1 = prod.c1 := by
    rw [v1, h0, h1, h2, h3]
    change (factor * EW.ofK _).c1 = prod.c1
    rw [ofK_shift_eq_ofNat (by omega : win.toBit + j < 64)]
  have hbv := call_body h hb hsame hsv
  have hsave (r : XReg) (hr : calleeSaved r = true) := hsv.1 r hr
  have hptrv : (v.data.regs.getXReg side.ptr).toBitVec = cell m i := by
    rw [hsave side.ptr (by cases side <;> rfl), hptr]
  let env' := Env.ofMachine v.data [(cell m i, 16)]
  have he' : env'.WF := wf_one (Mapped.kept' hcell.1 hbv.kept) hcell.2
  have hmv := match_bit side hptrv
  refine exec_at (side.wrIn.trans hp.1 (by cases side <;> decide)) side.wrCert he' hpv hmv
    fun w hw hpw ↦ ?_
  have hok : ∀ q, Written env' side.wrAfter q → InRange (cell m i) 16 q := by
    exact fun q hq ↦ NativeRustcVmArm.Sumcheck.Written.inRange (r := 0) (sz := 16) rfl hcell.2
      (by cases side <;> decide) hq
  have hcellRange {q : BitVec 64} (hq : InRange (cell m i) 16 q) : InRange (comRowA m) 1024 q :=
    inRange_mono hq (by omega)
  have hmem {q : BitVec 64} (hq : InRange (comRowA m) 1024 q) : NativeRustcVm.InAny (wsOf m) q := by
    refine ⟨_, mem_rows, ?_⟩
    have e : off (inRowA m) 1024 = comRowA m := NativeRustcVm.addr_add_add ..
    rw [← e] at hq
    exact inRange_mono hq (show 1024 + 1024 ≤ 2048 by decide)
  have hbw : Body m w.data := hbv.write h.1 frame_le (fun p hp ↦ (slots_le p hp).2)
    (wsOff_of_areas (pre_areas h) h.1) hmv hw he' rfl all_slots (by cases side <;> decide)
    fun q hq ↦ hmem (hcellRange (hok q hq))
  have hsw : SameOutside v.data.dmem w.data.dmem (InRange (cell m i) 16) :=
    fun q hq ↦ hw.sameOutside he' q fun hwq ↦ hq (hok q hwq)
  have hkeepw := KeccakGkr.Match.regs_keep hmv hw
    [.X19, .X23, .X24, .X26, side.stop, side.count, side.factor0, side.factor1]
    (by cases side <;> decide)
  have hokv : EWsAt v.data.dmem (comRowA m) (windowPrefix row win.fromBit win.toBit j factor).toList := by
    exact row_keep_call h (by rw [windowPrefix_size]; exact hrow) (hd ▸ hi.row) hb hsame
  have hwval : EWAt w.data.dmem (cell m i) (old + prod) := by
    have hx := KeccakGkr.Match.ewAt_write hw (r := 0) (o := 0) rfl (by decide)
      (v0 := .bin .eor .W64 (.reg .X0) (.reg .X20)) (v1 := .bin .eor .W64 (.reg .X1) (.reg .X22))
      (by cases side <;> decide +kernel) (by cases side <;> decide +kernel)
    sym_simp at hx
    change EWAt w.data.dmem (cell m i + BitVec.ofNat 64 0)
      ⟨UInt64.ofBitVec (v.data.regs.X0.toBitVec ^^^ v.data.regs.X20.toBitVec),
       UInt64.ofBitVec (v.data.regs.X1.toBitVec ^^^ v.data.regs.X22.toBitVec)⟩ at hx
    have hv20 : v.data.regs.X20 = old.c0 := (hsave .X20 rfl).trans hold0
    have hv22 : v.data.regs.X22 = old.c1 := (hsave .X22 rfl).trans hold1
    rw [NativeRustcVm.addr_add_zero, v0', v1', hv20, hv22] at hx
    simp only [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at hx
    rw [UInt64.xor_comm prod.c0 old.c0, UInt64.xor_comm prod.c1 old.c1] at hx
    exact hx
  have hnptr : (w.data.regs.getXReg side.ptr).toBitVec = cell m (win.fromBit + (j + 1)) := by
    rw [hw.regs side.ptr (.ptr 0 16) (by cases side <;> rfl)]
    change cell m i + 16#64 = _
    rw [cell_next, show i + 1 = win.fromBit + (j + 1) by dsimp [i]; omega]
  have hstop : (v.data.regs.getXReg side.stop).toBitVec = cell m (win.fromBit + win.len) := by
    rw [hsave side.stop (by cases side <;> rfl), hkeep side.stop (by simp), hi.stop]
  have hbranch : w.pc = if (cell m i + 16#64 != (v.data.regs.getXReg side.stop).toBitVec) then
      Labels.label side.loopLabel else Host.addrOf (k + side.doneOff) := by
    simp only [PcOk, Nat.add_assoc, side.fall, SBool.eval, CmpOp.apply, low_W64,
      Sym.eval] at hpw
    exact hpw
  have hpcw : w.pc = if j + 1 = win.len then Host.addrOf (k + side.doneOff) else
      Host.addrOf (k + side.readOff) := by
    rw [hbranch, side.target hp, hstop, cell_next]
    by_cases hj' : j + 1 = win.len
    · have hEq : i + 1 = win.fromBit + win.len := by dsimp [i]; omega
      simp [hj', hEq]
    · have hn := cell_ne m (i := i + 1) (j := win.fromBit + win.len) (by omega) hfrom
        (by dsimp [i]; omega)
      simp [hj', hn]
  have hk (r : XReg) (hc : calleeSaved r = true)
      (hr : r ∈ [.X19, .X23, .X24, .X26, side.stop, side.factor0, side.factor1])
      (hr' : r ∈ [.X19, .X23, .X24, .X26, side.stop, side.count, side.factor0, side.factor1]) :=
    (hkeepw r hr').trans ((hsave r hc).trans (hkeep r hr))
  have htrace : BitTrace m st.data w.data := by
    refine ⟨fun q hq ↦ hw.kept he' q (hsv.2.2 q (show (u.data.dmem.get? q).isSome from hd ▸ hq)),
      ?_, hk .X19 rfl (by simp) (by simp), hk .X23 rfl (by simp) (by simp),
      hk .X24 rfl (by simp) (by simp), hk .X26 rfl (by simp) (by simp)⟩
    exact NativeRustcVm.SameOutside.trans' (hd ▸ call_same hb hsame)
      (NativeRustcVm.SameOutside.mono hsw fun _ hq ↦ Or.inr (hcellRange hq))
  have hpcw' : if j + 1 = win.len then w.pc = Host.addrOf (k + side.doneOff) else
      w.pc = Host.addrOf (k + side.readOff) := by
    by_cases h : j + 1 = win.len <;> simpa only [h, ite_true, ite_false] using hpcw
  exact .done _ ⟨htrace, hpcw', hbw, hnptr,
    (congrArg UInt64.toBitVec (hkeepw side.stop (by simp))).trans hstop,
    by rw [hkeepw side.count (by simp), hsave _ (by cases side <;> rfl), hcount],
    (hk side.factor0 (by cases side <;> rfl) (by simp) (by simp)).trans hi.factor0,
    (hk side.factor1 (by cases side <;> rfl) (by simp) (by simp)).trans hi.factor1,
    htrace.x26.trans hi.one, cell_row_update hrow hi64 (row_ok h).2 hsw hokv hwval⟩

/-- Run one whole window; its boundary case is the last store, not an extra iteration. -/
theorem bits_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (side : Side) {row : Array EW} {win : Window} {factor : EW}
    (hrow : row.size = 64) (hfrom : win.fromBit + win.len ≤ 64) (hto : win.toBit + win.len ≤ 64)
    {j : Nat} (hj : j < win.len) {st : MachineState} (hpc : st.pc = Host.addrOf (k + side.readOff))
    (hi : BitsAt side m win factor row j st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + side.doneOff) ∧
      BitTrace m st.data u.data ∧ Body m u.data ∧ EWsAt u.data.dmem (comRowA m) (window row win factor).toList) st := by
  refine (bit_step hp h hmul side hrow hfrom hto hj hpc hi).bind fun u ⟨ht, hpu, hu⟩ ↦ ?_
  by_cases he : j + 1 = win.len
  · exact .done _ ⟨by simpa only [he, ite_true] using hpu, ht, hu.body,
      by simpa only [window, he] using hu.row⟩
  · have hpu' : u.pc = Host.addrOf (k + side.readOff) := by simpa only [he, ite_false] using hpu
    exact (bits_run hp h hmul side hrow hfrom hto (by omega) hpu' hu).bind fun v ⟨hpc', ht', hb', hr'⟩ ↦
      .done v ⟨hpc', ht.trans ht', hb', hr'⟩
termination_by win.len - j

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
