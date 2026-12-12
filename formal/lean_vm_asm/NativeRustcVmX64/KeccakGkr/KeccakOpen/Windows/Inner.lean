module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Frame

/-! # The two inner bit loops of `keccak_open`

Each turn multiplies the window's scale by one monomial, adds it to the current cell,
and stops when the advanced cell pointer reaches the window's end.
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding InRange NoWrap Apart SameOutside Mapped
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region InRange NoWrap Apart SameOutside Mapped EWAt)
open NativeRustcVm.Transcript hiding rowsBytes
open NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVm.KeccakGkr (rowsBytes)

private abbrev cell (m : MachineData) (i : Nat) : BitVec 64 := off (committedA m) (16 * i)
private abbrev readOff (second : Bool) : Nat := if second then b33Offset else b28Offset
private abbrev storeOff (second : Bool) : Nat := if second then b34Offset else b29Offset
private abbrev doneOff (second : Bool) : Nat := if second then b35Offset else b30Offset

private structure AtBit (second : Bool) (m d : MachineData) (row : Array EW)
    (startBit outBit len : Nat) (scale : EW) (j : Nat) : Prop where
  body : Body m d
  lo : frameWord m d 16 scale.c0.toBitVec
  ptr : reg d (cellReg second) = cell m (startBit + j)
  hi : reg d (highReg second) = scale.c1.toBitVec
  shift : reg d .rcx = BitVec.ofNat 64 (outBit + j)
  stop : reg d .rbx = cell m (startBit + len)
  rowAt : ElemsAt d.dmem (committedA m) ((windowPrefix row startBit outBit j scale).getD · 0) 64

private theorem new_cell (m : MachineData) (i : Nat) : cell m i + 16#64 = cell m (i + 1) := by
  change off (committedA m) (16 * i) + BitVec.ofNat 64 16 = _
  rw [off_add, show 16 * i + 16 = 16 * (i + 1) by omega]

private theorem atom_pair {S : SState} {r t : Reg64} (h : atoms S [r, t] = true) :
    S.reg r = some (.reg r) ∧ S.reg t = some (.reg t) := by
  simpa only [atoms, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] using h

private theorem prefix_update (row : Array EW) {startBit outBit j i : Nat} (scale : EW) (hi : i < row.size) :
    (windowPrefix row startBit outBit (j + 1) scale).getD i 0 =
      if i = startBit + j then (windowPrefix row startBit outBit j scale).getD i 0 + scale * EW.ofNat (2 ^ (outBit + j))
      else (windowPrefix row startBit outBit j scale).getD i 0 := by
  rw [windowPrefix_succ]
  by_cases h : i = startBit + j
  · subst i
    rw [← windowPrefix_size row startBit outBit j scale] at hi
    simp [Array.getD_eq_getD_getElem?, Array.getElem_modify_self, hi]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, h, Ne.symm h]

private theorem bit_arg {z : Nat} (hz : z < 64) :
    ewArg (BinOp.apply .shl .W64 1#64 (BitVec.ofNat 64 z)) 0#64 = EW.ofNat (2 ^ z) := by
  rw [← ofK_shift_eq_ofNat hz]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 z hz]
  change EW.ofK (UInt64.ofBitVec (1#64 <<< z)) = EW.ofK ((1 : UInt64) <<< z.toUInt64)
  congr 1
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show z < 2 ^ 64 by omega), Nat.mod_eq_of_lt hz]
  exact BitVec.toNat_shiftLeft

section

variable [Labels] {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m d : MachineData}

private theorem in_rows {q : BitVec 64} (h : PreOk a s inst first claim rho m)
    (hq : InRange (committedA m) 1024 q) : InRange (inputsA m) rowsBytes q := by
  rw [show committedA m = off (inputsA m) 1024 from (off_off ..).symm] at hq
  exact off_in (row_ok h).2 (by decide : 1024 + 1024 ≤ rowsBytes) hq

private theorem row_apart (h : PreOk a s inst first claim rho m) :
    Apart (committedA m) 1024 (stackBelow m N) (N + 8) := by
  have hw : rowR m ∈ openWrites m := by simp [openWrites]
  have hn : (inputsA m).toNat + 2048 ≤ 2 ^ 64 := (row_ok h).2
  have he : (committedA m).toNat = (inputsA m).toNat + 1024 := by
    rw [show committedA m = off (inputsA m) 1024 from (off_off ..).symm,
      toNat_off (b := inputsA m) (j := 1024) (by omega)]
  have hl : (inputsA m).toNat ≤ (committedA m).toNat := by rw [he]; omega
  have hu : (committedA m).toNat + 1024 ≤ (inputsA m).toNat + rowsBytes := by
    rw [he, show rowsBytes = 2048 from rfl, Nat.add_assoc]
  exact (Areas.apart_stack h.areas hw).mono hl hu (Nat.le_refl _) (Nat.le_refl _)

private theorem cell_wf (h : PreOk a s inst first claim rho m) (hb : Body m d)
    {i : Nat} (hi : i < 64) {ret : BitVec 64} : (frameEnv m d F [(cell m i, 16)] (fun _ ↦ 0) ret).WF := by
  have hcut : 16 * i + 16 ≤ 1024 := by omega
  have hn : (committedA m).toNat + 1024 ≤ 2 ^ 64 := row_noWrap h
  have hc : Mapped m.dmem (committedA m) 1024 := by
    rw [show committedA m = off (inputsA m) 1024 from (off_off ..).symm]
    exact mapped_off (row_ok h).1 (by decide : 1024 + 1024 ≤ rowsBytes)
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by decide)) hb.fr.kept, frame_noWrap h.stack (by decide)⟩
    ?_ (List.pairwise_pair.mpr ?_)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨Mapped.keeps (mapped_off hc hcut) hb.fr.kept, (row_noWrap h).sub hcut⟩
  · have ha := (NativeRustcVmX64.Transcript.apart_frame (row_apart h) h.stack.1 (by decide : F ≤ N)).symm
    have he := toNat_off (b := committedA m) (j := 16 * i) (by omega)
    exact ha.mono_right (by rw [he]; omega) (by rw [he]; omega)

private theorem cell_match (second : Bool) (hb : Body m d) {i : Nat} {ret : BitVec 64}
    (hp : reg d (cellReg second) = cell m i) :
    Match (frameEnv m d F [(cell m i, 16)] (fun _ ↦ 0) ret) (cellIn second) d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, known_ptr rfl hp, trivial⟩ trivial trivial trivial

private theorem row_keep (h : PreOk a s inst first claim rho m) {d' : MachineData} {f : Nat → EW}
    (hr : ElemsAt d.dmem (committedA m) f 64)
    (hs : SameOutside d.dmem d'.dmem (InRange (stackBelow m N) N)) :
    ElemsAt d'.dmem (committedA m) f 64 := by
  refine hr.keep hs (fun q hq hS ↦ ?_) (row_noWrap h)
  exact (row_apart h).not_inRange (row_noWrap h) (noWrap_stackBelow h.stack) hq
    (inRange_mono hS (Nat.le_add_right N 8))

omit [Labels] in
private theorem saved_cell_regs (b : Bool) : calleeSaved (cellReg b) = true ∧ calleeSaved (highReg b) = true ∧
    calleeSaved (oldLo b) = true ∧ calleeSaved (oldHi b) = true ∧ calleeSaved (nextReg b) = true := by
  cases b <;> decide

end

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m : MachineData}

private theorem read_in (hp : Placed code k) (b : Bool) : (loadCell b).IsInfixAt Host.prog (k + readOff b) := by
  cases b
  · exact infix_of b28_in_code (by change b28 ≠ []; simp [b28]) hp
  · exact infix_of b33_in_code (by change b33 ≠ []; simp [b33]) hp

private theorem store_in (hp : Placed code k) (b : Bool) : (storeCell b).IsInfixAt Host.prog (k + storeOff b) := by
  cases b
  · exact infix_of b29_in_code (by change b29 ≠ []; simp [b29]) hp
  · exact infix_of b34_in_code (by change b34 ≠ []; simp [b34]) hp

omit [Host] in
private theorem read_next (b : Bool) : readOff b + (loadCell b).length = storeOff b := by
  cases b <;> decide +kernel

omit [Host] in
private theorem store_next (b : Bool) : storeOff b + (storeCell b).length = doneOff b := by
  cases b <;> decide +kernel

private theorem read_label (hp : Placed code k) (b : Bool) :
    Labels.label (cellLabel b) = Host.addrOf (k + readOff b) := by
  cases b
  · exact label_of_infix hp b28_in_code rfl
  · exact label_of_infix hp b33_in_code rfl

private theorem bit_step (hp : Placed code k) (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    (h : PreOk a s inst first claim rho m) (b : Bool) {row : Array EW} {startBit outBit len : Nat} {scale : EW}
    (hrow : row.size = 64) (hf : startBit + len ≤ 64) (ht : outBit + len ≤ 64) {j : Nat} (hj : j < len)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + readOff b))
    (hi : AtBit b m st.data row startBit outBit len scale j) :
    Eventually (step1 Host.exe) (fun u ↦
      u.pc = Host.addrOf (k + if j + 1 = len then doneOff b else readOff b) ∧
      AtBit b m u.data row startBit outBit len scale (j + 1) ∧
      SameOutside st.data.dmem u.data.dmem (Changed m [0]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let i := startBit + j
  let old := (windowPrefix row startBit outBit j scale).getD i 0
  let prod := scale * EW.ofNat (2 ^ (outBit + j))
  have hi64 : i < 64 := by dsimp [i]; omega
  have hn := row_noWrap h
  let ret := (Host.addrOf (k + readOff b + (loadCell b).length)).toBitVec
  let env := frameEnv m st.data F [(cell m i, 16)] (fun _ ↦ 0) ret
  have hwf : env.WF := cell_wf h hi.body hi64
  refine exec_at (read_in hp b) (exitLoad b) hwf (fun _ _ ↦ rfl) hpc (cell_match b hi.body hi.ptr)
    fun v hv hvpc ↦ ?_
  obtain ⟨hmid, hframe, hwr, hdi, hsi, hdx, hcx, hold0, hold1, hnext, hptr, hats⟩ := okLoad b
  obtain ⟨hbx, hhi⟩ := atom_pair hats
  have hframe' : ∀ w ∈ (after (loadCell b) (cellIn b)).mem, w.r = 0 ∧ w.off + w.n ≤ F :=
    fun w hw ↦ ⟨(hframe w hw).1, (hframe w hw).2.trans (by decide)⟩
  have hbv := hi.body.frameBlock h.stack hwf hv hmid hframe'
  have hreg (r : Reg64) (x : Sym) (hx : (after (loadCell b) (cellIn b)).reg r = some x) :
      reg v.data r = x.eval env := hv.regs r x hx
  have hvso : SameOutside st.data.dmem v.data.dmem (InRange (stackBelow m N) N) := by
    intro q hq
    exact hv.get?_mem0 hwf fun hw ↦ hq
      (inRange_frame_stack h.stack.2.1 h.stack.1 (by decide) (written_frame hwf hframe' hw))
  have hvchg := frame_writes hwf hv hwr (by simp)
  have hwold := NativeRustcVm.ewAt_iff.mp (hi.rowAt i hi64)
  have hr0 : reg v.data (oldLo b) = old.c0.toBitVec := by
    rw [hreg _ _ hold0]
    exact load_ofMachine (r := 1) (o := 0) (b := cell m i) rfl (by simpa only [off_zero] using hwold.1)
  have hr1 : reg v.data (oldHi b) = old.c1.toBitVec := by
    rw [hreg _ _ hold1]
    exact load_ofMachine (r := 1) (o := 8) (b := cell m i) rfl (by simpa only [off_add] using hwold.2)
  have hvptr : reg v.data (cellReg b) = cell m i := (hreg _ _ hptr).trans (eval_ptr (i := 1) rfl)
  have hvnext : reg v.data (nextReg b) = BitVec.ofNat 64 (outBit + (j + 1)) := by
    rw [hreg _ _ hnext]
    change reg st.data .rcx + 1#64 = _
    rw [hi.shift, ← BitVec.ofNat_add, Nat.add_assoc]
  have hva : ewArg (reg v.data .rdi) (reg v.data .rsi) = scale := by
    rw [hreg _ _ hdi, hreg _ _ hsi]
    change ewArg (env.load 0 24 8) (reg st.data (highReg b)) = _
    rw [load_frame hi.lo, hi.hi]
    cases scale
    simp [ewArg]
  have hvb : ewArg (reg v.data .rdx) (reg v.data .rcx) = EW.ofNat (2 ^ (outBit + j)) := by
    rw [hreg _ _ hdx, hreg _ _ hcx]
    change ewArg (BinOp.apply .shl .W64 1#64 (reg st.data .rcx)) 0#64 = _
    rw [hi.shift, bit_arg (by omega)]
  refine call_then hvpc hmul (hbv.callStack h.stack (by decide)) fun w hwpc hwsp hwpost ↦ ?_
  obtain ⟨hw0, hw1, hwso, hsave⟩ := hwpost
  change SameOutside v.data.dmem w.data.dmem (InRange (stackBelow v.data ewMulStack) ewMulStack) at hwso
  have saved (r : Reg64) (hr : calleeSaved r = true) : reg w.data r = reg v.data r := hsave.1 r hr
  have hprod0 : reg w.data .rax = prod.c0.toBitVec := by
    change reg w.data .rax = (EW.mul (ewArg (reg v.data .rdi) (reg v.data .rsi))
      (ewArg (reg v.data .rdx) (reg v.data .rcx))).c0.toBitVec at hw0
    rw [hw0, hva, hvb]; rfl
  have hprod1 : reg w.data .rdx = prod.c1.toBitVec := by
    change reg w.data .rdx = (EW.mul (ewArg (reg v.data .rdi) (reg v.data .rsi))
      (ewArg (reg v.data .rdx) (reg v.data .rcx))).c1.toBitVec at hw1
    rw [hw1, hva, hvb]; rfl
  have hbw := call_body h hbv hsave hwsp hwso
  have hwchg := call_writes h (o := 0) hbv hwso
  have hsw : SameOutside st.data.dmem w.data.dmem (InRange (stackBelow m N) N) := by
    refine hvso.trans' (hwso.mono fun _ hq ↦ ?_)
    have he : rspOf v.data = fbA m := by simpa only [off_zero] using hbv.fr.sp
    exact (inRange_callee he h.stack.2.1 h.stack.1 (by decide) hq).1
  have hwp := (saved _ (saved_cell_regs b).1).trans hvptr
  have hwHi := (saved _ (saved_cell_regs b).2.1).trans ((hreg _ _ hhi).trans hi.hi)
  have hwStop := (saved _ (by decide : calleeSaved .rbx = true)).trans ((hreg _ _ hbx).trans hi.stop)
  have hwpc' : w.pc = Host.addrOf (k + storeOff b) := by rwa [← read_next b, ← Nat.add_assoc]
  let env' := frameEnv m w.data F [(cell m i, 16)] (fun _ ↦ 0) 0
  have hwf' : env'.WF := cell_wf h hbw hi64
  refine exec_at (store_in hp b) (exitStore b) hwf' (fun _ he ↦ by cases he) hwpc'
    (cell_match b hbw hwp) fun u hu hupc ↦ ?_
  obtain ⟨hmid', hwr', hu0, hu1, hucx, huptr, huats⟩ := okStore b
  obtain ⟨hubx, huhi⟩ := atom_pair huats
  have hbound : 16 * i + 16 ≤ 1024 := by omega
  have huwrite {q : BitVec 64} (hq : Written env' (after (storeCell b) (cellIn b)) q) : InRange (cell m i) 16 q :=
    inRange_of_touch (hn.sub hbound) (touch_of_written hwf' (r := 1) (lo := 0) rfl (by decide)
      (fun p hp ↦ ⟨(hwr' p hp).1, Nat.zero_le _, (hwr' p hp).2⟩) hq)
  have hus : SameOutside w.data.dmem u.data.dmem (InRange (cell m i) 16) :=
    fun q hq ↦ hu.get?_mem0 hwf' fun hw ↦ hq (huwrite hw)
  have huchg : SameOutside w.data.dmem u.data.dmem (Changed m [0]) :=
    hus.mono fun _ hq ↦ Or.inl (off_in hn hbound hq)
  have hchg : SameOutside st.data.dmem u.data.dmem (Changed m [0]) := (hvchg.trans' hwchg).trans' huchg
  have hbu := hbw.block h.stack hwf' hu hmid' fun q hq ↦
    ⟨rowR m, List.mem_cons_of_mem _ (by simp [openWrites]), in_rows h (off_in hn hbound (huwrite hq))⟩
  have hsum : EWAt u.data.dmem (cell m i) (old + prod) := by
    have he := Match.ewAt_write hu (r := 1) (o := 0) (b := cell m i) (sz := 16) rfl (by decide) hu0 hu1
    simp only [addCell, Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    change EWAt u.data.dmem (off (cell m i) 0)
      (ewArg (reg w.data .rax ^^^ reg w.data (oldLo b)) (reg w.data .rdx ^^^ reg w.data (oldHi b))) at he
    rw [off_zero, hprod0, hprod1, saved _ (saved_cell_regs b).2.2.1,
      saved _ (saved_cell_regs b).2.2.2.1, hr0, hr1] at he
    change EWAt u.data.dmem (cell m i) (prod + old) at he
    have heq : prod + old = old + prod :=
      congrArg₂ EW.mk (UInt64.xor_comm prod.c0 old.c0) (UInt64.xor_comm prod.c1 old.c1)
    rwa [heq] at he
  have hrow' : ElemsAt u.data.dmem (committedA m) ((windowPrefix row startBit outBit (j + 1) scale).getD · 0) 64 := by
    have hupdate := (row_keep h hi.rowAt hsw).update hn hi64 hus hsum
    intro x hx
    change EWAt u.data.dmem (cell m x) ((windowPrefix row startBit outBit (j + 1) scale).getD x 0)
    rw [prefix_update row scale (by omega : x < row.size)]
    by_cases hxi : x = startBit + j
    · subst x
      simpa only [i, old, prod, ite_true] using hupdate i hi64
    · simpa only [i, hxi, ite_false] using hupdate x hx
  have hcell' : reg u.data (cellReg b) = cell m (startBit + (j + 1)) := by
    have he : reg u.data (cellReg b) = cell m i + 16#64 := hu.regs _ _ huptr
    rw [he]
    rw [new_cell, show i + 1 = startBit + (j + 1) by dsimp [i]; omega]
  have hpw : u.pc = if !(cell m (startBit + (j + 1)) == cell m (startBit + len)) then
      Host.addrOf (k + readOff b) else Host.addrOf (k + doneOff b) := by
    have hbase : env'.base 1 = cell m i := rfl
    have hstop : env'.regs .rbx = cell m (startBit + len) := hwStop
    simp only [PcOk, loopCond, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hbase, hstop] at hupc
    rw [hupc, read_label hp b, Nat.add_assoc, store_next b]
    change (if !(cell m i + 16#64 == cell m (startBit + len)) then _ else _) = _
    rw [new_cell, show i + 1 = startBit + (j + 1) by dsimp [i]; omega]
  apply Eventually.done
  refine ⟨?_, ⟨hbu, keep_word h hchg (by simp [F]) (by decide) (by simp) hi.lo, hcell',
    (hu.regs _ _ huhi).trans hwHi,
    (hu.regs _ _ hucx).trans ((saved _ (saved_cell_regs b).2.2.2.2).trans hvnext),
    (hu.regs _ _ hubx).trans hwStop, hrow'⟩, hchg,
    kept_trans (hv.kept hwf) (kept_trans hsave.2 (hu.kept hwf'))⟩
  rw [hpw]
  by_cases hj' : j + 1 = len
  · simp [hj']
  · have hne : cell m (startBit + (j + 1)) ≠ cell m (startBit + len) := by
      intro he
      have hn' : BitVec.ofNat 64 (16 * (startBit + (j + 1))) = BitVec.ofNat 64 (16 * (startBit + len)) := by
        change committedA m + _ = committedA m + _ at he
        bv_omega
      have ht' := congrArg BitVec.toNat hn'
      rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at ht'
      omega
    simp [hj', hne]

public section

/-- Starting at either nonempty window's first cell, apply exactly that window to the committed row. -/
theorem inner_run (hp : Placed code k) (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    (h : PreOk a s inst first claim rho m) (second : Bool) (row : Array EW) (startBit outBit len : Nat) (scale : EW)
    (hrow : row.size = 64) (hlen : 0 < len) (hfrom : startBit + len ≤ 64) (hto : outBit + len ≤ 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + (if second then b33Offset else b28Offset)))
    (hb : Body m st.data) (hword : frameWord m st.data 16 scale.c0.toBitVec)
    (hcell : reg st.data (cellReg second) = off (committedA m) (16 * startBit))
    (hhigh : reg st.data (highReg second) = scale.c1.toBitVec)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 outBit)
    (hrbx : reg st.data .rbx = off (committedA m) (16 * (startBit + len)))
    (hrowAt : ElemsAt st.data.dmem (committedA m) (row.getD · 0) 64) :
    Eventually (step1 Host.exe) (fun u ↦
      u.pc = Host.addrOf (k + (if second then b35Offset else b30Offset)) ∧ Body m u.data ∧
      ElemsAt u.data.dmem (committedA m) ((windowPrefix row startBit outBit len scale).getD · 0) 64 ∧
      SameOutside st.data.dmem u.data.dmem (Changed m [0]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let goal (st u : MachineState) := u.pc = Host.addrOf (k + doneOff second) ∧ Body m u.data ∧
    ElemsAt u.data.dmem (committedA m) ((windowPrefix row startBit outBit len scale).getD · 0) 64 ∧
    SameOutside st.data.dmem u.data.dmem (Changed m [0]) ∧ Kept st.data.dmem u.data.dmem
  let rec run (j : Nat) (hj : j < len) (st : MachineState)
      (hpc : st.pc = Host.addrOf (k + readOff second)) (hi : AtBit second m st.data row startBit outBit len scale j) :
      Eventually (step1 Host.exe) (goal st) st := by
    refine (bit_step hp hmul h second hrow hfrom hto hj hpc hi).bind fun u ⟨hpc', hi', hso, hk⟩ ↦ ?_
    by_cases hdone : j + 1 = len
    · apply Eventually.done
      exact ⟨by simpa only [hdone, ite_true] using hpc', hi'.body, hdone ▸ hi'.rowAt, hso, hk⟩
    · have hpc'' : u.pc = Host.addrOf (k + readOff second) := by simpa only [hdone, ite_false] using hpc'
      exact (run (j + 1) (by omega) u hpc'' hi').mono fun v ⟨hpcv, hbv, hrv, hsv, hkv⟩ ↦
        ⟨hpcv, hbv, hrv, hso.trans' hsv, kept_trans hk hkv⟩
    termination_by len - j
  exact run 0 hlen st hpc ⟨hb, hword, hcell, hhigh, hrcx, hrbx, hrowAt⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
