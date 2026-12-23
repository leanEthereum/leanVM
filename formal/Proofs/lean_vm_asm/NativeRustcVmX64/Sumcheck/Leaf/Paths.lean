module

public import NativeRustcVmX64.Sumcheck.Leaf.Entry
import NativeRustcVmX64.Sumcheck.RowsLeaf

/-! The row bounds checks and the two routes to absorption. -/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks)
open NativeRustcVmX64.Sumcheck (low8_merge)
open NativeRustcVmX64.Sumcheck.RowsLeaf
  (shl3 mul_ofNat sub_ofNat ult_ofNat mulC_false flag_byte toBitVec_toUInt64)

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 d : MachineData} {P : BitVec 64}
section
variable [Labels]

omit [Labels] in
private theorem rowsS_some : ∀ r ∈ allRegs, (rowsS.reg r).isSome := by native_decide

private theorem bounds (g : Geo a rows m0 P) :
    kk m0 < 2 ^ 64 ∧ 8 * rows.row < 2 ^ 64 ∧ rows.bytes.length < 2 ^ 64 ∧
      kk m0 * (8 * rows.row) + 8 * rows.row ≤ rows.bytes.length := by
  have hw := g.hW
  have hl := g.len_le
  have he := g.rowEnd
  simp only [Nat.add_mul, Nat.one_mul] at he
  exact ⟨BitVec.toNat_lt_twoPow_of_le (by rfl), by omega, by omega, he⟩

private theorem bound_tests (g : Geo a rows m0 P) {x y L : BitVec 64}
    (hx : x = BitVec.ofNat 64 (kk m0)) (hy : y = BitVec.ofNat 64 (8 * rows.row))
    (hL : L = BitVec.ofNat 64 rows.bytes.length) :
    CmpOp.apply .ult .W64 L (BinOp.apply .mul .W64 x y) = false ∧
    CmpOp.apply .mulC .W64 x y = false := by
  obtain ⟨hk, hr, hl, he⟩ := bounds g
  rw [hx, hy, hL]
  refine ⟨?_, mulC_false hk hr (by omega)⟩
  rw [mul_ofNat, ult_ofNat hl (by omega), decide_eq_false_iff_not]
  omega

private theorem row_sub (g : Geo a rows m0 P) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 rows.bytes.length)
      (BitVec.ofNat 64 (kk m0 * (8 * rows.row))) = BitVec.ofNat 64 (stop rows (kk m0)) ∧
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (stop rows (kk m0)))
      (BitVec.ofNat 64 (8 * rows.row)) = BitVec.ofNat 64 (start rows (kk m0)) := by
  obtain ⟨_, _, hl, he⟩ := bounds g
  refine ⟨sub_ofNat (by omega) hl, ?_⟩
  rw [sub_ofNat (by simp only [stop]; omega) (by simp only [stop]; omega)]
  congr 1
  simp only [stop, start, Nat.add_mul, Nat.one_mul]
  omega

private theorem rowsMatch (h : Dimensions rows m0 d) :
    Match (frameEnv m0 d 336 [(reg m0 .rcx, 48)]) rowsS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨h.cm.fr.rsp_eval, known_ptr rfl h.rbp, trivial⟩ trivial trivial trivial

end

variable [Host] {c0 : Nat}

/-- With no complete blocks, `b2` and `b3` go directly to the tail. -/
theorem shortPath (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + b2Offset)) (h : Dimensions rows m0 st.data)
    (hn : nbk rows = 0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b28Offset) ∧
      At28 rows m0 P s.data) st := by
  let env := frameEnv m0 st.data 336 [(reg m0 .rcx, 48)]
  have hwf := g.rowsWF (ret := 0) h.cm
  have hm := rowsMatch h
  have hs : row2.eval env = BitVec.ofNat 64 (8 * rows.row) := by
    show BinOp.apply .shl .W64 (reg st.data .rcx) (BitVec.ofNat 64 3) = _
    rw [h.rcx]; exact shl3 (bounds g).2.1
  have hkr : kr2.eval env = BitVec.ofNat 64 (kk m0 * (8 * rows.row)) := by
    show BinOp.apply .mul .W64 (reg st.data .r13) (row2.eval env) = _
    rw [h.r13, hs, mul_ofNat]
  obtain ⟨hb, ho⟩ := bound_tests g h.r13 hs h.rsi
  have hb' : CmpOp.apply .ult .W64 (reg st.data .rsi) (kr2.eval env) = false := hb
  have hf : flag2.eval env = false := by
    change ( !(CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (kr2.eval env)
        (if CmpOp.apply .ult .W64 (reg st.data .rsi) (kr2.eval env) then 1#64 else 0#64))
      (BinOp.apply .merge .W8 (reg st.data .r10)
        (if CmpOp.apply .mulC .W64 (reg st.data .r13) (row2.eval env) then 1#64 else 0#64))) 0#64)) = false
    rw [hb', ho]
    simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.apply, BinOp.apply, low8_merge, low_ext]
    native_decide
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hk, hdx, hdi, h8, h9⟩ := ok_b2
  have hd := hm1.dmem_eq hwf hmem
  have hc : Cm m0 8 st1.data := ⟨Frame.of_block h.cm.fr hwf hm1 hmid slots_le,
    fun q hq ↦ by rw [hd]; exact h.cm.so q hq⟩
  have hr := keepR hm hm1 hk rowsS_some
  have hstop : BinOp.apply .sub .W64 (reg st.data .rsi) (kr2.eval env) =
      BitVec.ofNat 64 (stop rows (kk m0)) := by rw [h.rsi, hkr]; exact (row_sub g).1
  have hstart : BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (reg st.data .rsi) (kr2.eval env))
      (row2.eval env) = BitVec.ofNat 64 (start rows (kk m0)) := by
    rw [hstop, hs]; exact (row_sub g).2
  have hp1 := pcc hpc1 hf
  simp only [Bool.false_eq_true, ↓reduceIte] at hp1
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 (hc.wf0 g) nofun
    (next_pc b2_next hp1) hc.match0 fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hc2, hd2, hr2⟩ := blkB g hc hm2 ok_b3
  refine .done _ ⟨hpc2.trans (hp.label label_22_at), ⟨hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hd2, hd]; exact h.nb
  · rw [hd2, hd, hn]; exact h.ln
  · exact (hr2 .r8 rfl).trans ((hm1.regs .r8 _ h8).trans hs)
  · exact (hr2 .rdx rfl).trans ((hm1.regs .rdx _ hdx).trans hstop)
  · exact (hr2 .rdi rfl).trans ((hm1.regs .rdi _ hdi).trans hstart)
  · exact (hr2 .r9 rfl).trans ((hm1.regs .r9 _ h9).trans (g.rowsLoad h.cm (by native_decide) g.w0))
  · exact (hr2 .r12 rfl).trans ((hr .r12 rfl).trans h.r12)
  · exact (hr2 .r14 rfl).trans ((hr .r14 rfl).trans h.r14)
  · exact (hr2 .r15 rfl).trans ((hr .r15 rfl).trans h.r15)
  · exact (hr2 .rbx rfl).trans ((hr .rbx rfl).trans h.rbx)

omit [Host] in
/-- The whole-block counter, state and row cursor at the start of `b18`. -/
structure Whole (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (b : Nat)
    (d : MachineData) : Prop where
  cm : Cm m0 8 d
  sl : Sl rows m0 P d.dmem
  ln : LanesAt d.dmem (fb m0) (Keccak.lane (wordBlocks (wv rows (kk m0)) b))
  r14 : reg d .r14 = BitVec.ofNat 64 (17 * b)
  r13 : reg d .r13 = BitVec.ofNat 64 (136 * b) - BitVec.ofNat 64 (8 * rows.zeros)
  rbp : reg d .rbp = P + BitVec.ofNat 64 (start rows (kk m0)) -
    BitVec.ofNat 64 (8 * rows.zeros) + BitVec.ofNat 64 (136 * b)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 rows.zeros
  r8 : reg d .r8 = BitVec.ofNat 64 (8 * rows.row)
  r12 : reg d .r12 = BitVec.ofNat 64 b

private theorem lowBlock (g : Geo a rows m0 P) (h : Cm m0 8 d)
    {rest : List (BitVec 64 × Nat)} {S : SState} {d' : MachineData} {n : Nat}
    (hwf : (frameEnv m0 d 336 rest).WF) (hm : Match (frameEnv m0 d 336 rest) S d')
    (hmid : MidOk 336 8 slots S = true) (hn : n ≤ 336)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n) :
    Cm m0 8 d' := by
  refine ⟨Frame.of_block h.fr hwf hm hmid slots_le, fun q hq ↦ ?_⟩
  exact (sameOutside_low hwf hm (r := 0) rfl (by omega) hw q
    (fun h' ↦ hq (g.stk_in (inRange_mono h' hn)))).trans (h.so q hq)

omit [Host] in
private theorem mid_writes {S : SState} (hm : MidOk 336 8 slots S = true) : writesIn S = true := by
  simp only [MidOk, Bool.and_eq_true] at hm
  exact hm.1.1.2

private theorem storedWord {d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {S : SState} {o : Nat} {x : UInt64} {v : Sym}
    (hm : Match (frameEnv m0 d 336 rest) S d') (ho : o + 8 ≤ 344)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i))
    (hv : v.eval (frameEnv m0 d 336 rest) = x.toBitVec) :
    NativeRustcVm.WordAt d'.dmem (off (fb m0) o) x := by
  have h := wordAt_write hm rfl ho hw
  rwa [hv, UInt64.ofBitVec_toBitVec] at h

omit [Host] in
private theorem rbpStart (p : BitVec 64) (k r L z : Nat)
    (h : (k + 1) * (8 * r) ≤ L) (hl : L < 2 ^ 64) :
    p + (BitVec.ofNat 64 L + (~~~BitVec.ofNat 64 k) * BitVec.ofNat 64 r * 8 -
      BitVec.ofNat 64 z * 8) =
    p + BitVec.ofNat 64 (L - (k + 1) * (8 * r)) - BitVec.ofNat 64 (8 * z) := by
  have hs := sub8 h hl
  rw [← hs, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul,
    BitVec.not_eq_neg_add]
  change p + (BitVec.ofNat 64 L + _ * _ * 8 - _ * 8) = p + (_ - _ * (8 * _)) - 8 * _
  ring

/-- Set up the first complete block, bypassing the paths for a missing row. -/
theorem fullSetup (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + b4Offset)) (h : Dimensions rows m0 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b18Offset) ∧
      Whole rows m0 P 0 s.data) st := by
  let e := frameEnv m0 st.data 336 [(reg m0 .rcx, 48)]
  have hwf := g.rowsWF (ret := 0) h.cm
  have hm := rowsMatch h
  have hrow : row4.eval e = BitVec.ofNat 64 (8 * rows.row) := by
    show BinOp.apply .mul .W64 (reg st.data .rcx) (8#64) = _
    rw [h.rcx, mul_ofNat, Nat.mul_comm]
  have hkr : kr4.eval e = BitVec.ofNat 64 (kk m0 * (8 * rows.row)) := by
    show BinOp.apply .mul .W64 (reg st.data .r13) (row4.eval e) = _
    rw [h.r13, hrow, mul_ofNat]
  have hstop : stop4.eval e = BitVec.ofNat 64 (stop rows (kk m0)) := by
    show BinOp.apply .sub .W64 (reg st.data .rsi) (kr4.eval e) = _
    rw [h.rsi, hkr]; exact (row_sub g).1
  have hstart : start4.eval e = BitVec.ofNat 64 (start rows (kk m0)) := by
    show BinOp.apply .sub .W64 (stop4.eval e) (row4.eval e) = _
    rw [hstop, hrow]; exact (row_sub g).2
  obtain ⟨hb, ho⟩ := bound_tests g h.r13 hrow h.rsi
  have hb' : CmpOp.apply .ult .W64 (reg st.data .rsi) (kr4.eval e) = false := hb
  have hov : ovf4.eval e = BinOp.apply .merge .W8 (reg st.data .r10) 0#64 := by
    show BinOp.apply .merge .W8 (reg st.data .r10)
      (if CmpOp.apply .mulC .W64 (reg st.data .r13) (row4.eval e) then 1#64 else 0#64) = _
    rw [ho]; rfl
  have ha : CmpOp.apply .eq .W8 (al4.eval e) 1#64 = false := by
    show CmpOp.apply .eq .W8 (BinOp.apply .merge .W8
      (BinOp.apply .merge .W8 (kr4.eval e) (if CmpOp.apply .ult .W64
        (reg st.data .rsi) (kr4.eval e) then 1#64 else 0#64))
      (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (kr4.eval e) (if CmpOp.apply .ult .W64
        (reg st.data .rsi) (kr4.eval e) then 1#64 else 0#64)) (ovf4.eval e))) 1#64 = false
    rw [hb', hov]
    exact flag_byte _ _
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hmW1, hk1, hdx1, _, h81, h91⟩ := ok_b4
  have hc1 := lowBlock g h.cm hwf hm1 hmid1 (n := 72) (by native_decide) (by rw [hmW1]; native_decide)
  have hr1 := keepR hm hm1 hk1 rowsS_some
  have hnb1 := word_keep (bytes_keep hwf hm1 (mid_writes hmid1) (lo := 16) (hi := 24)
    (by native_decide) (by rw [hmW1]; native_decide)) h.nb
  have hln1 := lanes_keep (bytes_keep hwf hm1 (mid_writes hmid1) (lo := 88) (hi := 288)
    (by native_decide) (by rw [hmW1]; native_decide)) h.ln
  have hv : (Sym.un .trunc .W8 ovf4).eval e = 0#64 := by
    show UnOp.apply .trunc .W8 (ovf4.eval e) = _
    rw [hov]
    simp only [UnOp.apply, BinOp.apply, low8_merge]
    native_decide
  have hov1 : st1.data.dmem.get? (off (fb m0) 15) = some 0 := by
    have hw := hm1.bytesAt_write (r := 0) (o := 15) (n := 1) rfl (by native_decide)
      (v := .un .trunc .W8 ovf4) (by rw [hmW1]; native_decide)
    rw [hv] at hw
    have hh := hw 0 (by native_decide)
    change st1.data.dmem.get? (off (off (fb m0) 15) 0) = some 0 at hh
    rwa [off_zero] at hh
  have hkr1 := storedWord hm1 (o := 48) (by native_decide) (by rw [hmW1]; native_decide)
    (hkr.trans (toBitVec_toUInt64 _).symm)
  have hstp1 := storedWord hm1 (o := 32) (by native_decide) (by rw [hmW1]; native_decide)
    (hstop.trans (toBitVec_toUInt64 _).symm)
  have hsta1 := storedWord hm1 (o := 40) (by native_decide) (by rw [hmW1]; native_decide)
    (hstart.trans (toBitVec_toUInt64 _).symm)
  have hbl1 := storedWord hm1 (o := 56) (v := .reg .rsi) (by native_decide) (by rw [hmW1]; native_decide)
    (h.rsi.trans (toBitVec_toUInt64 _).symm)
  have hrow1 := storedWord hm1 (o := 64) (by native_decide) (by rw [hmW1]; native_decide)
    (hrow.trans (toBitVec_toUInt64 _).symm)
  have hp1 := pcc hpc1 (b := true) (show (!(CmpOp.apply .eq .W8 (al4.eval e) 1#64)) = true by rw [ha]; rfl)
  simp only [↓reduceIte] at hp1
  have h81' : reg st1.data .r8 = BitVec.ofNat 64 (8 * rows.row) := (hm1.regs .r8 _ h81).trans hrow
  have h91' : reg st1.data .r9 = BitVec.ofNat 64 (stop rows (kk m0)) := (hm1.regs .r9 _ h91).trans hstop
  have hp1' : reg st1.data .rdx = P :=
    (hm1.regs .rdx _ hdx1).trans (g.rowsLoad h.cm (by native_decide) g.w0)
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 (hc1.wf0 g) nofun
    (hp1.trans (hp.label label_6_at)) hc1.match0 fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid2, hmW2, hk2⟩ := ok_b9
  have hwf2 := hc1.wf0 g
  have hc2 := lowBlock g hc1 hwf2 hm2 hmid2 (n := 80) (by native_decide) (by rw [hmW2]; native_decide)
  have hr2 := keepR hc1.match0 hm2 hk2 bodyS_some
  have hkeep2 := bytes_keep hwf2 hm2 (mid_writes hmid2) (lo := 15) (hi := 72)
    (by native_decide) (by rw [hmW2]; native_decide)
  have hln2 := lanes_keep (bytes_keep hwf2 hm2 (mid_writes hmid2) (lo := 88) (hi := 288)
    (by native_decide) (by rw [hmW2]; native_decide)) hln1
  have hlen2 := storedWord hm2 (o := 72) (v := .reg .r14) (by native_decide) (by rw [hmW2]; native_decide)
    (((hr1 .r14 rfl).trans h.r14).trans (toBitVec_toUInt64 _).symm)
  have hp2 := pcc hpc2 (b := true) (by
    show (!(CmpOp.apply .ult .W64 (reg st1.data .r9) (reg st1.data .r8))) = true
    have hl := g.len_le
    obtain ⟨_, hr, _, hle⟩ := bounds g
    have hst : stop rows (kk m0) < 2 ^ 64 := (Nat.sub_le _ _).trans_lt (by omega)
    rw [h91', h81', ult_ofNat hst hr]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [stop]
    omega)
  simp only [↓reduceIte] at hp2
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) exit_b14 (hc2.wf0 g) nofun
    (hp2.trans (hp.label label_10_at)) hc2.match0 fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmW3, hk3, hbp3, h123, h133, h143⟩ := ok_b14
  have hwf3 := hc2.wf0 g
  have hc3 := lowBlock g hc2 hwf3 hm3 hmid3 (n := 88) (by native_decide) (by rw [hmW3]; native_decide)
  have hr3 := keepR hc2.match0 hm3 hk3 bodyS_some
  have hkeep3 := bytes_keep hwf3 hm3 (mid_writes hmid3) (lo := 32) (hi := 80)
    (by native_decide) (by rw [hmW3]; native_decide)
  have hkeep3' := bytes_keep hwf3 hm3 (mid_writes hmid3) (lo := 15) (hi := 24)
    (by native_decide) (by rw [hmW3]; native_decide)
  have hslots {o : Nat} {w : UInt64} (ho : 32 ≤ o) (hh : o + 8 ≤ 72)
      (hw : NativeRustcVm.WordAt st1.data.dmem (off (fb m0) o) w) :
      NativeRustcVm.WordAt st3.data.dmem (off (fb m0) o) w :=
    word_keep (fun j hj hj' ↦ (hkeep3 j (by omega) (by omega)).trans
      (hkeep2 j (by omega) (by omega))) hw
  have hP2 := (hr2 .rdx rfl).trans hp1'
  have hout2 := (hr2 .r12 rfl).trans ((hr1 .r12 rfl).trans h.r12)
  have hsl : Sl rows m0 P st3.data.dmem := by
    refine ⟨word_keep (fun j hj hj' ↦ (hkeep3' j (by omega) (by omega)).trans
      (hkeep2 j (by omega) (by omega))) hnb1, ?_, hslots (by native_decide) (by native_decide) hstp1,
      hslots (by native_decide) (by native_decide) hsta1, hslots (by native_decide) (by native_decide) hkr1,
      hslots (by native_decide) (by native_decide) hbl1, hslots (by native_decide) (by native_decide) hrow1,
      word_keep (fun j hj hj' ↦ hkeep3 j (by omega) (by omega)) hlen2, ?_, ?_⟩
    · exact storedWord hm3 (o := 24) (v := .reg .rdx) (by native_decide) (by rw [hmW3]; native_decide)
        (hP2.trans (UInt64.toBitVec_ofBitVec _).symm)
    · exact storedWord hm3 (o := 80) (v := .reg .r12) (by native_decide) (by rw [hmW3]; native_decide)
        (hout2.trans (UInt64.toBitVec_ofBitVec _).symm)
    · rw [hkeep3' 15 (by native_decide) (by native_decide), hkeep2 15 (by native_decide) (by native_decide), hov1]
  have hz2 := (hr2 .rbx rfl).trans ((hr1 .rbx rfl).trans h.rbx)
  refine .done _ ⟨hpc3.trans (hp.label label_12_at), ⟨hc3, hsl, ?_, hm3.regs .r14 _ h143, ?_, ?_,
    (hr3 .r15 rfl).trans ((hr2 .r15 rfl).trans ((hr1 .r15 rfl).trans h.r15)),
    (hr3 .rbx rfl).trans hz2, (hr3 .r8 rfl).trans ((hr2 .r8 rfl).trans h81'),
    hm3.regs .r12 _ h123⟩⟩
  · exact lanes_keep (bytes_keep hwf3 hm3 (mid_writes hmid3) (lo := 88) (hi := 288)
      (by native_decide) (by rw [hmW3]; native_decide)) hln2
  · rw [show reg st3.data .r13 = _ from hm3.regs .r13 _ h133]
    show UnOp.apply .neg .W64 (BinOp.apply .mul .W64 (reg st2.data .rbx) 8#64) = _
    rw [hz2, mul_ofNat, Nat.mul_comm rows.zeros]
    simp [UnOp.apply, low_W64, BitVec.zero_sub]
  · rw [show reg st3.data .rbp = _ from hm3.regs .rbp _ hbp3]
    simp only [rbp14, Sym.eval, NativeRustcVmX64.Sumcheck.InsD.add64,
      NativeRustcVmX64.Sumcheck.InsD.mul64]
    change (reg st2.data .rdx + (reg st2.data .rsi + (~~~reg st2.data .r13) *
      reg st2.data .rcx * 8 - reg st2.data .rbx * 8)) = _
    rw [hP2, hz2, (hr2 .rsi rfl).trans ((hr1 .rsi rfl).trans h.rsi),
      (hr2 .r13 rfl).trans ((hr1 .r13 rfl).trans h.r13),
      (hr2 .rcx rfl).trans ((hr1 .rcx rfl).trans h.rcx)]
    simpa only [Nat.mul_zero, BitVec.add_zero] using rbpStart P (kk m0) rows.row
      rows.bytes.length rows.zeros g.rowEnd (bounds g).2.2.1

end
end NativeRustcVmX64.Sumcheck.Leaf
