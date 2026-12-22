module

public import NativeRustcVmArm.Field.ScaledMul.Exec
public import NativeRustcVmArm.Field.EWMem
public import NativeRustcVmArm.Spec.Scaled

/-! `Scaled::mul` on AArch64: read the cubic argument, add three entries per window, then write the
result. The read-only loop and final store use separate environments, so the proof also permits
aliasing of the output and inputs. -/

namespace NativeRustcVmArm.Field.ScaledMul

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Model.Scaled NativeRustcVmArm.Arrays
  NativeRustcVmArm.Vm.ScaledMul NativeRustcVmArm.Field
open NativeRustcVm (EWAt ewOf)
open NativeRustcVm.Field

@[expose] public section

abbrev limb (a : EW) (t : Nat) : UInt64 :=
  match t with | 0 => a.c0 | 1 => a.c1 | _ => a.c2

abbrev entry (s : Scaled) (a : EW) (t j : Nat) : EW :=
  (s.tables.getD (11 * t + j) #[]).getD (windowOf (limb a t) j) 0
/-- The sum of the three limbs' windows below `n`. -/
def partialMul (s : Scaled) (a : EW) (n : Nat) : EW :=
  (List.range n).foldl (fun x j => x + entry s a 0 j + entry s a 1 j + entry s a 2 j) 0

abbrev arg (m : MachineData) : EW := ewOf m.dmem m.regs.X2.toBitVec
abbrev acc (m : MachineData) : EW := ⟨m.regs.X14, m.regs.X15, m.regs.X16⟩

/-- At the head of window `j`, all inputs are intact and the earlier windows are accumulated. -/
structure Inv (m : MachineData) (j : Nat) (s : MachineData) : Prop where
  mem : s.dmem = m.dmem
  saved : Saved m s
  ret : s.regs.X30 = m.regs.X30
  dst : s.regs.X0 = m.regs.X0
  table : s.regs.X1.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (1536 * j)
  shift : s.regs.X8.toBitVec = BitVec.ofNat 64 (6 * j)
  a0 : s.regs.X10 = (arg m).c0
  a1 : s.regs.X11 = (arg m).c1
  a2 : s.regs.X9 = (arg m).c2
  x12 : s.regs.X12.toBitVec = 24#64
  x13 : s.regs.X13.toBitVec = 16896#64
  product : ∀ t, ScaledAt m.dmem m.regs.X1.toBitVec t → acc s = partialMul t (arg m) j

end

private theorem partialMul_succ (s : Scaled) (a : EW) (j : Nat) :
    partialMul s a (j + 1) = partialMul s a j + entry s a 0 j + entry s a 1 j + entry s a 2 j := by
  rw [partialMul, List.range_succ, List.foldl_append]
  rfl

private theorem window_lt (a : UInt64) (j : Nat) : windowOf a j < 64 := by
  rw [windowOf, UInt64.toNat_mod]
  exact Nat.mod_lt _ (by native_decide)

private theorem idx_eval [Labels] (e : Env) {r : XReg} {a : UInt64} {j : Nat}
    (hr : e.regs r = a.toBitVec) (hj : e.regs .X8 = BitVec.ofNat 64 (6 * j)) (hlt : j < 11) :
    (idx r).eval e = BitVec.ofNat 64 (windowOf a j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [idx, Sym.eval, BinOp.apply, low_W64, ext_W64, hr, hj, BitVec.toNat_ofNat,
    BitVec.toNat_and, windowOf, UInt64.toNat_mod, UInt64.toNat_shiftRight, scaledWindow]
  rw [show ∀ x : Nat, x &&& 63 = x % 64 from fun x => Nat.and_two_pow_sub_one_eq_mod x 6]
  change ((a.toBitVec >>> (6 * j % 2 ^ 64 % 64)).toNat % 64) =
    (a.toNat >>> ((6 * j).toUInt64.toNat % 64)) % 64 % (2 ^ 64)
  rw [BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
  have h : 6 * j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show (a.toNat >>> (6 * j % 64)) % 64 < 2 ^ 64 by
    have := Nat.mod_lt (a.toNat >>> (6 * j % 64)) (by decide : 0 < 64); omega)]

private theorem indexed_eval [Labels] (e : Env) {r : XReg} {a : UInt64} {j : Nat}
    (hr : e.regs r = a.toBitVec) (hj : e.regs .X8 = BitVec.ofNat 64 (6 * j)) (hlt : j < 11) :
    (indexed r).eval e = e.regs .X1 + BitVec.ofNat 64 (24 * windowOf a j) := by
  simp only [indexed, Sym.eval, idx_eval e hr hj hlt, UnOp.apply, BinOp.apply, low_W64, ext_W64]
  have trunc : ext .W32 (low .W32 (BitVec.ofNat 64 (windowOf a j))) = BitVec.ofNat 64 (windowOf a j) := by
    apply BitVec.eq_of_toNat_eq
    have := window_lt a j
    simp only [ext, low, RegWidth.bits, BitVec.toNat_setWidth, BitVec.take, BitVec.extractLsb',
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (show windowOf a j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show windowOf a j < 2 ^ 32 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [trunc, ← BitVec.ofNat_mul, BitVec.add_comm]
  congr 2
  omega

private theorem table_entry {d : DataMem} {b : BitVec 64} {s : Scaled} (hs : ScaledAt d b s)
    (a : EW) {t j : Nat} (ht : t < 3) (hj : j < 11) :
    EWAt d (b + BitVec.ofNat 64 (1536 * (11 * t + j) + 24 * windowOf (limb a t) j))
      (entry s a t j) := by
  have hk : 11 * t + j < s.tables.size := by rw [hs.1]; change 11 * t + j < 33; omega
  obtain ⟨hz, h⟩ := hs.2 _ hk
  have hi : windowOf (limb a t) j < s.tables[11 * t + j].size := by
    rw [hz]; exact window_lt _ _
  have hl : windowOf (limb a t) j < s.tables[11 * t + j].toList.length := by simpa using hi
  have hh := NativeRustcVm.ewsAt_iff.mp h _ hl
  simp only [entry, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk,
    Array.getElem?_eq_getElem hi, Option.getD_some]
  rw [NativeRustcVm.Transcript.off, addr_add, Array.getElem_toList] at hh
  exact hh

private theorem read_sub {m : MachineData} {p : BitVec 64} {o n N : Nat} (h : Readable m p N)
    (ho : o + n ≤ N) : Readable m (p + BitVec.ofNat 64 o) n :=
  ⟨NativeRustcVm.Mapped.sub h.1 ho, NativeRustcVm.NoWrap.sub h.2 ho⟩

private theorem wf_entries {m : MachineData} {b : BitVec 64} {o0 o1 o2 : Nat}
    (h : Readable m b scaledBytes) (h01 : o0 + 24 ≤ o1) (h12 : o1 + 24 ≤ o2)
    (hl : o2 + 24 ≤ scaledBytes) :
    (Env.ofMachine m [(b + BitVec.ofNat 64 o0, 24), (b + BitVec.ofNat 64 o1, 24),
      (b + BitVec.ofNat 64 o2, 24)]).WF := by
  refine Env.wf_of ⟨read_sub h (by omega), read_sub h (by omega), read_sub h hl, trivial⟩ ?_
  have hoff : ∀ i ≤ o2, (b + BitVec.ofNat 64 i).toNat = b.toNat + i := fun i hi =>
    toNat_add_ofNat' (by have := h.2; change b.toNat + scaledBytes ≤ 2 ^ 64 at this; omega)
  simp [Env.ofMachine_regions, List.pairwise_cons]
  refine ⟨⟨Or.inl ?_, Or.inl ?_⟩, Or.inl ?_⟩ <;>
    rw [hoff _ (by omega), hoff _ (by omega)] <;> omega

private theorem accum_eval [Labels] {e : Env} {r : XReg} {off : Nat} {w x y z : UInt64}
    (hw : e.regs r = w.toBitVec) (hx : e.load 0 off 8 = x.toBitVec)
    (hy : e.load 1 off 8 = y.toBitVec) (hz : e.load 2 off 8 = z.toBitVec) :
    (accum r off).eval e = (((w ^^^ x) ^^^ y) ^^^ z).toBitVec := by
  simp only [accum, Sym.eval, BinOp.apply, low_W64, ext_W64, hw, hx, hy, hz, UInt64.toBitVec_xor]
  ac_rfl

section
variable [Host] {k : Nat} (hp : Placed code k)
include hp

private theorem at_block {b : List Directive} {i : Nat} (hi : b.IsInfixAt code i) (hne : b ≠ []) :
    b.IsInfixAt Host.prog (k + i) := hi.trans hp.1 hne

private theorem start {m : MachineData} (hpre : ScaledMulPre m) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + b1Offset) ∧ Inv m 0 s.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let e := Env.ofMachine m [(m.regs.X2.toBitVec, 24)]
  have hwf : e.WF := wf_one hpre.2.2.1 hpre.2.2.2
  have hm : Match e entryS m := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hd, hk, h0, h1, h30, h8, h10, h11, h9, h12, h13, h14, h15, h16⟩ := entry_facts
  refine exec_then (at_block hp b0_in_code (by native_decide)) entry_run hwf hm fun s hs hpc => .done _ ⟨?_, ?_⟩
  · change s.pc = Host.addrOf (k + b0Offset + b0.length) at hpc
    rw [hpc, Nat.add_assoc, b0_next]
  · have hh : arg m = ⟨UInt64.ofBitVec (e.load 0 0 8), UInt64.ofBitVec (e.load 0 8 8),
      UInt64.ofBitVec (e.load 0 16 8)⟩ := by
        have he := ewOf_loads e 0 0
        rw [add_ofNat_zero] at he
        exact he
    refine ⟨hs.dmem_eq hwf hd, Match.saved hm hs hwf rfl hk, Match.reg_eq hm hs rfl h30,
      Match.reg_eq hm hs rfl h0, ?_, hs.regs _ _ h8, ?_, ?_, ?_, hs.regs _ _ h12, hs.regs _ _ h13,
      fun t _ => ?_⟩
    · change (s.data.regs.getXReg .X1).toBitVec = _
      exact (hs.regs .X1 _ h1).trans (BitVec.add_zero _).symm
    · exact (reg_word hs h10).trans (congrArg EW.c0 hh.symm)
    · exact (reg_word hs h11).trans (congrArg EW.c1 hh.symm)
    · exact (reg_word hs h9).trans (congrArg EW.c2 hh.symm)
    · change EW.mk (s.data.regs.getXReg .X14) (s.data.regs.getXReg .X15) (s.data.regs.getXReg .X16) = 0
      rw [reg_word hs h14, reg_word hs h15, reg_word hs h16]; rfl

private theorem step {m : MachineData} (hpre : ScaledMulPre m) {s : MachineState} {j : Nat}
    (hj : j < 11) (hpc : s.pc = Host.addrOf (k + b1Offset)) (h : Inv m j s.data) :
    Eventually (step1 Host.exe) (fun s' => Inv m (j + 1) s'.data ∧
      s'.pc = if j + 1 < 11 then Host.addrOf (k + b1Offset) else Host.addrOf (k + b2Offset)) s := by
  let a := arg m
  let b := m.regs.X1.toBitVec
  let o0 := 1536 * j + 24 * windowOf a.c0 j
  let o1 := 1536 * (11 + j) + 24 * windowOf a.c1 j
  let o2 := 1536 * (22 + j) + 24 * windowOf a.c2 j
  let e := Env.ofMachine s.data [(b + BitVec.ofNat 64 o0, 24), (b + BitVec.ofNat 64 o1, 24),
    (b + BitVec.ofNat 64 o2, 24)]
  have hb0 := window_lt a.c0 j
  have hb1 := window_lt a.c1 j
  have hb2 := window_lt a.c2 j
  have hwf : e.WF := wf_entries (by rw [Readable, h.mem]; exact hpre.2.1)
    (by dsimp [o0, o1]; omega) (by dsimp [o1, o2]; omega) (by rw [scaledBytes_val]; dsimp [o2]; omega)
  have hx1 : e.regs .X1 = b + BitVec.ofNat 64 (1536 * j) := h.table
  have hx8 : e.regs .X8 = BitVec.ofNat 64 (6 * j) := h.shift
  have hm : Match e loopS s.data := by
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, rfl, nofun, trivial⟩ rfl
      ⟨h.x12, h.x13, trivial⟩ trivial trivial ⟨?_, ?_, ?_, trivial⟩
    · change (indexed .X10).eval e = b + BitVec.ofNat 64 o0 + BitVec.ofInt 64 0
      rw [indexed_eval e (r := .X10) (congrArg UInt64.toBitVec h.a0) hx8 hj, hx1, addr_add]
      change b + BitVec.ofNat 64 o0 = b + BitVec.ofNat 64 o0 + 0
      exact (BitVec.add_zero _).symm
    · change (indexed .X11).eval e = b + BitVec.ofNat 64 o1 + BitVec.ofInt 64 (-16896)
      rw [indexed_eval e (r := .X11) (congrArg UInt64.toBitVec h.a1) hx8 hj, hx1, addr_add]
      let n := 1536 * j + 24 * windowOf a.c1 j
      rw [show o1 = n + 16896 by dsimp [o1, n]; omega, ← addr_add b n 16896]
      change b + BitVec.ofNat 64 n = b + BitVec.ofNat 64 n + 16896#64 + BitVec.ofInt 64 (-16896)
      rw [BitVec.add_assoc (b + BitVec.ofNat 64 n), show (16896#64 + BitVec.ofInt 64 (-16896)) = 0 from by native_decide]
      exact (BitVec.add_zero _).symm
    · change (indexed .X9).eval e = b + BitVec.ofNat 64 o2 + BitVec.ofInt 64 (-33792)
      rw [indexed_eval e (r := .X9) (congrArg UInt64.toBitVec h.a2) hx8 hj, hx1, addr_add]
      let n := 1536 * j + 24 * windowOf a.c2 j
      rw [show o2 = n + 33792 by dsimp [o2, n]; omega, ← addr_add b n 33792]
      change b + BitVec.ofNat 64 n = b + BitVec.ofNat 64 n + 33792#64 + BitVec.ofInt 64 (-33792)
      rw [BitVec.add_assoc (b + BitVec.ofNat 64 n), show (33792#64 + BitVec.ofInt 64 (-33792)) = 0 from by native_decide]
      exact (BitVec.add_zero _).symm
  obtain ⟨hd, hk, h0, h1, h30, h8, h10, h11, h9, h12, h13, h14, h15, h16⟩ := loop_facts
  have he : nextShift.eval e = BitVec.ofNat 64 (6 * (j + 1)) := by
    simp only [nextShift, Sym.eval, BinOp.apply, low_W64, ext_W64, hx8, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine exec_at (at_block hp b1_in_code (by native_decide)) loop_run hwf hpc hm fun s' hs hpc' => .done _ ⟨?_, ?_⟩
  · refine ⟨(hs.dmem_eq hwf hd).trans h.mem, h.saved.trans (Match.saved hm hs hwf rfl hk),
      (Match.reg_eq hm hs rfl h30).trans h.ret, (Match.reg_eq hm hs rfl h0).trans h.dst, ?_,
      (hs.regs _ _ h8).trans he, (Match.reg_eq hm hs rfl h10).trans h.a0,
      (Match.reg_eq hm hs rfl h11).trans h.a1, (Match.reg_eq hm hs rfl h9).trans h.a2,
      hs.regs _ _ h12, hs.regs _ _ h13, ?_⟩
    · change (s'.data.regs.getXReg .X1).toBitVec = _
      rw [hs.regs .X1 _ h1]
      change BinOp.apply .add .W64 (e.regs .X1) 1536#64 = _
      simp only [BinOp.apply, low_W64, ext_W64, hx1, addr_add]
      exact congrArg (b + ·) (congrArg (BitVec.ofNat 64) (by omega))
    · intro t ht
      have ht' : ScaledAt s.data.dmem b t := h.mem.symm ▸ ht
      have ha0 : EWAt e.mem0 (e.base 0) (entry t a 0 j) := by
        change EWAt s.data.dmem (b + BitVec.ofNat 64 o0) _
        simpa only [o0, Nat.mul_zero, Nat.zero_add, limb] using table_entry ht' a (t := 0) (by native_decide) hj
      have ha1 : EWAt e.mem0 (e.base 1) (entry t a 1 j) := table_entry ht' a (t := 1) (by native_decide) hj
      have ha2 : EWAt e.mem0 (e.base 2) (entry t a 2 j) := table_entry ht' a (t := 2) (by native_decide) hj
      obtain ⟨ha00, ha01, ha02⟩ := NativeRustcVm.ewAt_iff.mp ha0
      obtain ⟨ha10, ha11, ha12⟩ := NativeRustcVm.ewAt_iff.mp ha1
      obtain ⟨ha20, ha21, ha22⟩ := NativeRustcVm.ewAt_iff.mp ha2
      have e0 := accum_eval (e := e) (r := .X14) (off := 0) (w := s.data.regs.X14)
        (x := (entry t a 0 j).c0) (y := (entry t a 1 j).c0) (z := (entry t a 2 j).c0) rfl
        (load_word (by simpa only [add_ofNat_zero] using ha00))
        (load_word (by simpa only [add_ofNat_zero] using ha10))
        (load_word (by simpa only [add_ofNat_zero] using ha20))
      have e1 := accum_eval (e := e) (r := .X15) (off := 8) (w := s.data.regs.X15)
        rfl (load_word ha01) (load_word ha11) (load_word ha21)
      have e2 := accum_eval (e := e) (r := .X16) (off := 16) (w := s.data.regs.X16)
        rfl (load_word ha02) (load_word ha12) (load_word ha22)
      rw [partialMul_succ, ← h.product t ht]
      change EW.mk (s'.data.regs.getXReg .X14) (s'.data.regs.getXReg .X15) (s'.data.regs.getXReg .X16) = _
      rw [reg_word hs h14, reg_word hs h15, reg_word hs h16, e0, e1, e2]
      simp only [UInt64.ofBitVec_toBitVec]
      rfl
  · simp only [PcOk] at hpc'
    have hb : more.eval e = decide (j + 1 < 11) := by
      change (!(CmpOp.apply .eq .W64 (nextShift.eval e) 66#64)) = _
      rw [he]
      rw [CmpOp.apply, low_W64, low_W64, ofNat_beq (by omega : 6 * (j + 1) < 2 ^ 64) (by decide : 66 < 2 ^ 64)]
      by_cases hlt : j + 1 < 11
      · rw [decide_eq_true hlt, decide_eq_false (show 6 * (j + 1) ≠ 66 by omega)]; rfl
      · rw [decide_eq_false hlt, decide_eq_true (show 6 * (j + 1) = 66 by omega)]; rfl
    rw [hpc', hb, hp.label label_1_at, Nat.add_assoc, b1_next, show label_1Offset = b1Offset from rfl]
    simp

private theorem finish {m : MachineData} (hpre : ScaledMulPre m) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b2Offset)) (h : Inv m 11 s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = retOf m ∧ ScaledMulPost m s'.data) s := by
  let e := Env.ofMachine s.data [(m.regs.X0.toBitVec, 24)]
  have hr : Readable s.data m.regs.X0.toBitVec 24 := by rw [Readable, h.mem]; exact hpre.1
  have hwf : e.WF := wf_one hr.1 hr.2
  have hm : Match e storeS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨(congrArg UInt64.toBitVec h.dst).trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hk, h30, hw, h0, h1, h2⟩ := store_facts
  refine exec_at (at_block hp b2_in_code (by native_decide)) store_run hwf hpc hm fun s' hs hpc' => .done _ ⟨?_, ?_, ?_,
    h.saved.trans (Match.saved hm hs hwf rfl hk)⟩
  · have hret : s'.data.regs.X30 = m.regs.X30 := (Match.reg_eq hm hs rfl h30).trans h.ret
    change s'.pc = retOf s'.data at hpc'
    rwa [retOf, hret] at hpc'
  · intro t a ht ha
    have hacc := h.product t ht
    change acc s.data = partialMul t (ewOf m.dmem m.regs.X2.toBitVec) 11 at hacc
    rw [NativeRustcVm.ewOf_of_ewAt ha] at hacc
    have he : partialMul t a 11 = t.mul a := by simp [partialMul, Scaled.mul, entry, limb, scaledWindows]
    rw [he] at hacc
    have eq0 := wordAt_write hs (r := 0) (n := 24) (o := 0) (a := m.regs.X0.toBitVec) rfl
      (by native_decide) (fun i hi => by simpa only [Nat.zero_add] using h0 i hi)
    have eq1 := wordAt_write hs (r := 0) (n := 24) (a := m.regs.X0.toBitVec) rfl (by native_decide) h1
    have eq2 := wordAt_write hs (r := 0) (n := 24) (a := m.regs.X0.toBitVec) rfl (by native_decide) h2
    rw [add_ofNat_zero] at eq0
    have hW : EWAt s'.data.dmem m.regs.X0.toBitVec (acc s.data) := NativeRustcVm.ewAt_iff.mpr ⟨eq0, eq1, eq2⟩
    exact hacc ▸ hW
  · intro p hp'
    refine (hs.get?_mem0 hwf fun ⟨w, hmem, u, n, hb, hlo, hhi⟩ => hp' (Or.inl ?_)).trans
      (congrArg (·.get? p) h.mem)
    · obtain ⟨hwr, hbound⟩ := hw w hmem
      rw [hwr] at hb
      change some (m.regs.X0.toBitVec, 24) = some (u, n) at hb
      cases hb
      exact (Sym.inRange_iff hr.2).mpr ⟨by omega, by omega⟩

private theorem windows {m : MachineData} (hpre : ScaledMulPre m) {s : MachineState} {j : Nat}
    (hj : j < 11) (hpc : s.pc = Host.addrOf (k + b1Offset)) (h : Inv m j s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = retOf m ∧ ScaledMulPost m s'.data) s := by
  refine Eventually.bind (step hp hpre hj hpc h) fun s' ⟨hs, hc⟩ => ?_
  by_cases hn : j + 1 < 11
  · exact windows hpre hn (by simpa [hn] using hc) hs
  · have e : j + 1 = 11 := by omega
    exact finish hp hpre (by simpa [hn] using hc) (e ▸ hs)
termination_by 11 - j
decreasing_by omega

omit hp in
/-- `Scaled::mul` writes the cubic product computed by the model, confining writes to its result. -/
public theorem scaledMul_spec {k : Nat} (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost := by
  intro m hpre
  rw [show Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := entryOffset) entry_at]
  exact Eventually.bind (start hp hpre) fun s ⟨hc, hs⟩ => windows hp hpre (by native_decide) hc hs

end

end NativeRustcVmArm.Field.ScaledMul
