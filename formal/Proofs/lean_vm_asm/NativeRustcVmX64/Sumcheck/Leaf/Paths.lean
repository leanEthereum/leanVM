module

public import NativeRustcVmX64.Sumcheck.Leaf.Entry
import NativeRustcVmX64.Sumcheck.RowsLeaf

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: the set up

From `b2` (no whole block): `b2` keeps the leaf's bounds in registers and jumps to `b98`
(`shortPath`). From `b3`: `b3`, `b8` and `b13` keep them in the frame's slots and start the whole
blocks' loop at `b18` (`fullSetup`); the permute-only loops for a leaf out of the bytes are not
taken.
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks)
open NativeRustcVmX64.Sumcheck (low8_merge)
open NativeRustcVmX64.Sumcheck.RowsLeaf (mulC_false flag_byte add_ofNat mul_ofNat ult_ofNat shl3
  sub_ofNat toBitVec_toUInt64)

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 d : MachineData} {P : BitVec 64}

/-- The whole blocks' state at `b18`, before block `b`. -/
structure Whole (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (b : Nat)
    (d : MachineData) [Labels] : Prop where
  cm : Cm m0 8 d
  sl : Sl rows m0 P d.dmem
  ln : LanesAt d.dmem (fb m0) (Keccak.lane (wordBlocks (wv rows (kk m0)) b))
  r12 : reg d .r12 = BitVec.ofNat 64 (16 + 17 * b)
  r14 : reg d .r14 = BitVec.ofNat 64 (136 * b)
  r13 : reg d .r13 = P + BitVec.ofNat 64 (start rows (kk m0) + 128)
  rbp : reg d .rbp = BitVec.ofNat 64 (136 * nbk rows)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 (8 * wid rows)

section
variable [Labels]

omit [Labels] in
private theorem rowsS_some : ∀ r ∈ allRegs, (rowsS.reg r).isSome := by decide

private theorem bounds (g : Geo a rows m0 P) :
    kk m0 < 2 ^ 64 ∧ 8 * wid rows < 2 ^ 64 ∧ rows.bytes.length < 2 ^ 64 ∧
      kk m0 * (8 * wid rows) + 8 * wid rows ≤ rows.bytes.length := by
  have hw := g.hW
  have hl := g.len_le
  have he := g.rowEnd
  simp only [Nat.add_mul, Nat.one_mul] at he
  exact ⟨BitVec.toNat_lt_twoPow_of_le (by rfl), by omega, by omega, he⟩

private theorem bound_tests (g : Geo a rows m0 P) {x y L : BitVec 64}
    (hx : x = BitVec.ofNat 64 (kk m0)) (hy : y = BitVec.ofNat 64 (8 * wid rows))
    (hL : L = BitVec.ofNat 64 rows.bytes.length) :
    CmpOp.apply .ult .W64 L (BinOp.apply .mul .W64 x y) = false ∧
    CmpOp.apply .mulC .W64 x y = false := by
  obtain ⟨hk, hr, hl, he⟩ := bounds g
  rw [hx, hy, hL]
  refine ⟨?_, mulC_false hk hr (by omega)⟩
  rw [mul_ofNat, ult_ofNat hl (by omega), decide_eq_false_iff_not]
  omega

private theorem leaf_sub (g : Geo a rows m0 P) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 rows.bytes.length)
      (BitVec.ofNat 64 (kk m0 * (8 * wid rows))) = BitVec.ofNat 64 (stop rows (kk m0)) ∧
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (stop rows (kk m0)))
      (BitVec.ofNat 64 (8 * wid rows)) = BitVec.ofNat 64 (start rows (kk m0)) := by
  obtain ⟨_, _, hl, he⟩ := bounds g
  have hw : rows.width = wid rows := rfl
  refine ⟨sub_ofNat (by omega) hl, ?_⟩
  rw [sub_ofNat (by simp only [stop, hw]; omega) (by simp only [stop]; omega)]
  congr 1
  simp only [stop, start, hw, Nat.add_mul, Nat.one_mul]
  omega

private theorem rowsMatch (h : Dimensions rows m0 d) :
    Match (frameEnv m0 d 336 [(reg m0 .rcx, 40)]) rowsS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨h.cm.fr.rsp_eval, known_ptr rfl h.rbp, trivial⟩ trivial trivial trivial

end

variable [Host] {c0 : Nat}

/-- With no whole block, `b2` goes to the last block. -/
theorem shortPath (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + b2Offset)) (h : Dimensions rows m0 st.data)
    (hn : nbk rows = 0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b98Offset) ∧
      At98 rows m0 P s.data) st := by
  let env := frameEnv m0 st.data 336 [(reg m0 .rcx, 40)]
  have hwf := g.rowsWF (ret := 0) h.cm
  have hm := rowsMatch h
  have hs : row2.eval env = BitVec.ofNat 64 (8 * wid rows) := by
    show BinOp.apply .shl .W64 (reg st.data .rcx) (BitVec.ofNat 64 3) = _
    rw [h.rcx]; exact shl3 (bounds g).2.1
  have hkr : kr2.eval env = BitVec.ofNat 64 (kk m0 * (8 * wid rows)) := by
    show BinOp.apply .mul .W64 (reg st.data .r13) (row2.eval env) = _
    rw [h.r13, hs, mul_ofNat]
  obtain ⟨-, ho⟩ := bound_tests g h.r13 hs h.rsi
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hk, hax, hbx, hdx, hdi, hbp⟩ := ok_b2
  have hso := sameOutside_low hwf hm1 (r := 0) rfl (hi := 80) (by omega) (by rw [hmem]; decide)
  have hc : Cm m0 8 st1.data := ⟨Frame.of_block h.cm.fr hwf hm1 hmid slots_le,
    fun q hq ↦ (hso q fun h' ↦ hq (g.stk_in (inRange_mono h' (by omega)))).trans (h.cm.so q hq)⟩
  have hr := keepR hm hm1 hk rowsS_some
  have hstop : BinOp.apply .sub .W64 (reg st.data .rsi) (kr2.eval env) =
      BitVec.ofNat 64 (stop rows (kk m0)) := by rw [h.rsi, hkr]; exact (leaf_sub g).1
  have hstart : BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (reg st.data .rsi) (kr2.eval env))
      (row2.eval env) = BitVec.ofNat 64 (start rows (kk m0)) := by
    rw [hstop, hs]; exact (leaf_sub g).2
  have hnb : NativeRustcVm.WordAt st1.data.dmem (off (fb m0) 32) (nbk rows).toUInt64 :=
    word_keep (bytes_keep hwf hm1 (by simp only [MidOk, Bool.and_eq_true] at hmid; exact hmid.1.1.2)
      (lo := 32) (hi := 40) (by decide) (by rw [hmem]; decide)) h.nb
  have hln := lanes_keep (bytes_keep hwf hm1
    (by simp only [MidOk, Bool.and_eq_true] at hmid; exact hmid.1.1.2) (lo := 88) (hi := 288)
    (by decide) (by rw [hmem]; decide)) h.ln
  have hstp := wordAt_write hm1 (r := 0) (o := 72) rfl (by decide)
    (v := .bin .sub .W64 (.reg .rsi) kr2) (by rw [hmem]; decide)
  rw [show (Sym.bin .sub .W64 (.reg .rsi) kr2).eval env = BitVec.ofNat 64 (stop rows (kk m0)) from
    hstop, ← toBitVec_toUInt64, UInt64.ofBitVec_toBitVec] at hstp
  simp only [PcOk] at hpc1
  refine .done _ ⟨hpc1.trans (hp.label label_83_at), ⟨hc, hnb, hstp, by rw [hn]; exact hln,
    (hr .rsi rfl).trans h.rsi, (hm1.regs .rax _ hax).trans hkr,
    (hm1.regs .rdi _ hdi).trans hstart, ?_, (hm1.regs .rbp _ hbp).trans
      (g.rowsLoad h.cm (by decide) g.w0),
    (hr .r12 rfl).trans h.r12, (hr .r14 rfl).trans h.r14, (hr .r15 rfl).trans h.r15,
    (hm1.regs .rbx _ hbx).trans hs⟩⟩
  refine ⟨BinOp.apply .mulhi .W64 (reg st.data .r13) (row2.eval env), ?_⟩
  rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]
  show BinOp.apply .merge .W8 (BinOp.apply .mulhi .W64 (reg st.data .r13) (row2.eval env))
    (if CmpOp.apply .mulC .W64 (reg st.data .r13) (row2.eval env) then 1#64 else 0#64) = _
  rw [ho]
  rfl

private theorem storedWord {d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {S : SState} {o : Nat} {x : UInt64} {v : Sym}
    (hm : Match (frameEnv m0 d 336 rest) S d') (ho : o + 8 ≤ 344)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i))
    (hv : v.eval (frameEnv m0 d 336 rest) = x.toBitVec) :
    NativeRustcVm.WordAt d'.dmem (off (fb m0) o) x := by
  have h := wordAt_write hm rfl ho hw
  rwa [hv, UInt64.ofBitVec_toBitVec] at h

private theorem lowBlock (g : Geo a rows m0 P) (h : Cm m0 8 d)
    {rest : List (BitVec 64 × Nat)} {S : SState} {d' : MachineData} {n : Nat}
    (hwf : (frameEnv m0 d 336 rest).WF) (hm : Match (frameEnv m0 d 336 rest) S d')
    (hmid : MidOk 336 8 slots S = true) (hn : n ≤ 336)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n) :
    Cm m0 8 d' :=
  ⟨Frame.of_block h.fr hwf hm hmid slots_le, fun q hq ↦
    (sameOutside_low hwf hm (r := 0) rfl (by omega) hw q
      (fun h' ↦ hq (g.stk_in (inRange_mono h' hn)))).trans (h.so q hq)⟩

omit [Host] in
private theorem mid_writes {S : SState} (hm : MidOk 336 8 slots S = true) : writesIn S = true := by
  simp only [MidOk, Bool.and_eq_true] at hm
  exact hm.1.1.2

omit [Host] in
/-- `b13`'s leaf start. -/
private theorem leafStart (p : BitVec 64) (k w L : Nat) (h : (k + 1) * (8 * w) ≤ L)
    (hl : L < 2 ^ 64) :
    128#64 + (BitVec.ofNat 64 L + (~~~BitVec.ofNat 64 k) * BitVec.ofNat 64 w * 8#64 + p) =
      p + BitVec.ofNat 64 (L - (k + 1) * (8 * w) + 128) := by
  have hs := sub8 h hl
  rw [BitVec.ofNat_add (L - (k + 1) * (8 * w)), ← hs, BitVec.ofNat_mul, BitVec.ofNat_add,
    BitVec.ofNat_mul, BitVec.not_eq_neg_add]
  change 128 + (BitVec.ofNat 64 L + _ * _ * 8 + p) = p + (_ - _ * (8 * _) + 128)
  ring

/-- Set up the first whole block. -/
theorem fullSetup (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + b3Offset)) (h : Dimensions rows m0 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b18Offset) ∧
      Whole rows m0 P 0 s.data) st := by
  let e := frameEnv m0 st.data 336 [(reg m0 .rcx, 40)]
  have hwf := g.rowsWF (ret := 0) h.cm
  have hm := rowsMatch h
  have hrow : row3.eval e = BitVec.ofNat 64 (8 * wid rows) := by
    show BinOp.apply .mul .W64 (reg st.data .rcx) (8#64) = _
    rw [h.rcx, mul_ofNat, Nat.mul_comm]
  have hkr : kr3.eval e = BitVec.ofNat 64 (kk m0 * (8 * wid rows)) := by
    show BinOp.apply .mul .W64 (reg st.data .r13) (row3.eval e) = _
    rw [h.r13, hrow, mul_ofNat]
  have hstop : stop3.eval e = BitVec.ofNat 64 (stop rows (kk m0)) := by
    show BinOp.apply .sub .W64 (reg st.data .rsi) (kr3.eval e) = _
    rw [h.rsi, hkr]; exact (leaf_sub g).1
  have hstart : start3.eval e = BitVec.ofNat 64 (start rows (kk m0)) := by
    show BinOp.apply .sub .W64 (stop3.eval e) (row3.eval e) = _
    rw [hstop, hrow]; exact (leaf_sub g).2
  obtain ⟨hb, ho⟩ := bound_tests g h.r13 hrow h.rsi
  have hb' : CmpOp.apply .ult .W64 (reg st.data .rsi) (kr3.eval e) = false := hb
  have hbr : br3.eval e = BinOp.apply .merge .W8 (kr3.eval e) 0#64 := by
    show BinOp.apply .merge .W8 (kr3.eval e)
      (if CmpOp.apply .ult .W64 (reg st.data .rsi) (kr3.eval e) then 1#64 else 0#64) = _
    rw [hb']; rfl
  have hov : ovf3.eval e = BinOp.apply .merge .W8
      (BinOp.apply .mulhi .W64 (reg st.data .r13) (row3.eval e)) 0#64 := by
    show BinOp.apply .merge .W8 (BinOp.apply .mulhi .W64 (reg st.data .r13) (row3.eval e))
      (if CmpOp.apply .mulC .W64 (reg st.data .r13) (row3.eval e) then 1#64 else 0#64) = _
    rw [ho]; rfl
  have hal : CmpOp.apply .eq .W8 (al3.eval e) 1#64 = false := by
    show CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (br3.eval e)
      (BinOp.apply .or .W8 (br3.eval e) (ovf3.eval e))) 1#64 = false
    rw [hbr, hov]
    exact flag_byte _ _
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hmem1, hk1, hbx1, hsi1, hbp1⟩ := ok_b3
  have hc1 := lowBlock g h.cm hwf hm1 hmid1 (n := 80) (by decide) (by rw [hmem1]; decide)
  have hr1 := keepR hm hm1 hk1 rowsS_some
  have hnb1 := word_keep (bytes_keep hwf hm1 (mid_writes hmid1) (lo := 32) (hi := 40)
    (by decide) (by rw [hmem1]; decide)) h.nb
  have hln1 := lanes_keep (bytes_keep hwf hm1 (mid_writes hmid1) (lo := 88) (hi := 288)
    (by decide) (by rw [hmem1]; decide)) h.ln
  have hv : (Sym.un .trunc .W8 ovf3).eval e = 0#64 := by
    show UnOp.apply .trunc .W8 (ovf3.eval e) = _
    rw [hov]
    simp only [UnOp.apply, BinOp.apply, low8_merge]
    decide
  have hov1 : st1.data.dmem.get? (off (fb m0) 23) = some 0 := by
    have hw := hm1.bytesAt_write (r := 0) (o := 23) (n := 1) rfl (by decide)
      (v := .un .trunc .W8 ovf3) (by rw [hmem1]; decide)
    rw [hv] at hw
    have hh := hw 0 (by decide)
    change st1.data.dmem.get? (off (off (fb m0) 23) 0) = some 0 at hh
    rwa [off_zero] at hh
  have hkr1 := storedWord hm1 (o := 56) (by decide) (by rw [hmem1]; decide)
    (hkr.trans (toBitVec_toUInt64 _).symm)
  have hstp1 := storedWord hm1 (o := 72) (by decide) (by rw [hmem1]; decide)
    (hstop.trans (toBitVec_toUInt64 _).symm)
  have hsta1 := storedWord hm1 (o := 48) (by decide) (by rw [hmem1]; decide)
    (hstart.trans (toBitVec_toUInt64 _).symm)
  have hbl1 := storedWord hm1 (o := 24) (v := .reg .rsi) (by decide) (by rw [hmem1]; decide)
    (h.rsi.trans (toBitVec_toUInt64 _).symm)
  have hcnd := pcc hpc1 (b := true) (by
    show (!(CmpOp.apply .eq .W8 (al3.eval e) 1#64)) = true
    rw [hal]; rfl)
  simp only [↓reduceIte] at hcnd
  have hbx1' : reg st1.data .rbx = BitVec.ofNat 64 (8 * wid rows) :=
    (hm1.regs .rbx _ hbx1).trans hrow
  have hsi1' : reg st1.data .rsi = BitVec.ofNat 64 (stop rows (kk m0)) :=
    (hm1.regs .rsi _ hsi1).trans hstop
  have hbp1' : reg st1.data .rbp = P :=
    (hm1.regs .rbp _ hbp1).trans (g.rowsLoad h.cm (by decide) g.w0)
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 (hc1.wf0 g) nofun
    (hcnd.trans (hp.label label_6_at)) hc1.match0 fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid2, hmem2, hk2⟩ := ok_b8
  have hwf2 := hc1.wf0 g
  have hc2 := lowBlock g hc1 hwf2 hm2 hmid2 (n := 72) (by decide) (by rw [hmem2]; decide)
  have hr2 := keepR hc1.match0 hm2 hk2 bodyS_some
  have hkeep2 := bytes_keep hwf2 hm2 (mid_writes hmid2) (lo := 23) (hi := 64)
    (by decide) (by rw [hmem2]; decide)
  have hkeep2' := bytes_keep hwf2 hm2 (mid_writes hmid2) (lo := 72) (hi := 80)
    (by decide) (by rw [hmem2]; decide)
  have hln2 := lanes_keep (bytes_keep hwf2 hm2 (mid_writes hmid2) (lo := 88) (hi := 288)
    (by decide) (by rw [hmem2]; decide)) hln1
  have hlen2 := storedWord hm2 (o := 64) (v := .reg .r14) (by decide) (by rw [hmem2]; decide)
    (((hr1 .r14 rfl).trans h.r14).trans (toBitVec_toUInt64 _).symm)
  have hcnd2 := pcc hpc2 (b := true) (by
    show (!(CmpOp.apply .ult .W64 (reg st1.data .rsi) (reg st1.data .rbx))) = true
    obtain ⟨-, hr, hl, he⟩ := bounds g
    have hw : rows.width = wid rows := rfl
    have hst : stop rows (kk m0) < 2 ^ 64 := (Nat.sub_le _ _).trans_lt hl
    rw [hsi1', hbx1', ult_ofNat hst hr]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, stop, hw]
    omega)
  simp only [↓reduceIte] at hcnd2
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 (hc2.wf0 g) nofun
    (hcnd2.trans (hp.label label_10_at)) hc2.match0 fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hk3, hbp3, h123, h133, h143⟩ := ok_b13
  have hwf3 := hc2.wf0 g
  have hc3 := lowBlock g hc2 hwf3 hm3 hmid3 (n := 88) (by decide) (by rw [hmem3]; decide)
  have hr3 := keepR hc2.match0 hm3 hk3 bodyS_some
  have hkeep3 := bytes_keep hwf3 hm3 (mid_writes hmid3) (lo := 48) (hi := 80)
    (by decide) (by rw [hmem3]; decide)
  have hkeep3' := bytes_keep hwf3 hm3 (mid_writes hmid3) (lo := 23) (hi := 40)
    (by decide) (by rw [hmem3]; decide)
  have hslots {o : Nat} {w : UInt64} (ho : 48 ≤ o) (hh : o + 8 ≤ 64)
      (hw : NativeRustcVm.WordAt st1.data.dmem (off (fb m0) o) w) :
      NativeRustcVm.WordAt st3.data.dmem (off (fb m0) o) w :=
    word_keep (fun j hj hj' ↦ (hkeep3 j (by omega) (by omega)).trans
      (hkeep2 j (by omega) (by omega))) hw
  have hsl : Sl rows m0 P st3.data.dmem := by
    refine ⟨?_, word_keep (fun j hj hj' ↦ (hkeep3' j (by omega) (by omega)).trans
      (hkeep2 j (by omega) (by omega))) hbl1,
      word_keep (fun j hj hj' ↦ (hkeep3' j (by omega) (by omega)).trans
        (hkeep2 j (by omega) (by omega))) hnb1, ?_,
      hslots (by decide) (by decide) hsta1, hslots (by decide) (by decide) hkr1,
      word_keep (fun j hj hj' ↦ hkeep3 j (by omega) (by omega)) hlen2,
      word_keep (fun j hj hj' ↦ (hkeep3 j (by omega) (by omega)).trans
        (hkeep2' j (by omega) (by omega))) hstp1, ?_⟩
    · rw [hkeep3' 23 (by decide) (by decide), hkeep2 23 (by decide) (by decide), hov1]
    · exact storedWord hm3 (o := 40) (v := .reg .r12) (by decide) (by rw [hmem3]; decide)
        (((hr2 .r12 rfl).trans ((hr1 .r12 rfl).trans h.r12)).trans
          (UInt64.toBitVec_ofBitVec _).symm)
    · exact storedWord hm3 (o := 80) (v := .reg .rbp) (by decide) (by rw [hmem3]; decide)
        (((hr2 .rbp rfl).trans hbp1').trans (UInt64.toBitVec_ofBitVec _).symm)
  have hnbv : (frameEnv m0 st2.data 336 []).load 0 32 8 = BitVec.ofNat 64 (nbk rows) :=
    load_ofMachine rfl (word_keep (fun j hj hj' ↦ (hkeep2 j (by omega) (by omega))) hnb1)
  have hblv : (frameEnv m0 st2.data 336 []).load 0 24 8 = BitVec.ofNat 64 rows.bytes.length :=
    load_ofMachine rfl (word_keep (fun j hj hj' ↦ (hkeep2 j (by omega) (by omega))) hbl1)
  have hW := g.hW
  have hnb3 : nbk rows < 4 := by simp only [nbk]; omega
  have h13 : reg st2.data .r13 = BitVec.ofNat 64 (kk m0) :=
    (hr2 .r13 rfl).trans ((hr1 .r13 rfl).trans h.r13)
  have hcx2 : reg st2.data .rcx = BitVec.ofNat 64 (wid rows) :=
    (hr2 .rcx rfl).trans ((hr1 .rcx rfl).trans h.rcx)
  have hbp2 : reg st2.data .rbp = P := (hr2 .rbp rfl).trans hbp1'
  simp only [PcOk] at hpc3
  refine .done _ ⟨hpc3.trans (hp.label label_13_at), ⟨hc3, hsl, ?_, ?_, ?_, ?_, ?_,
    (hr3 .r15 rfl).trans ((hr2 .r15 rfl).trans ((hr1 .r15 rfl).trans h.r15)),
    (hr3 .rbx rfl).trans ((hr2 .rbx rfl).trans hbx1')⟩⟩
  · exact lanes_keep (bytes_keep hwf3 hm3 (mid_writes hmid3) (lo := 88) (hi := 288)
      (by decide) (by rw [hmem3]; decide)) hln2
  · exact hm3.regs .r12 _ h123
  · exact hm3.regs .r14 _ h143
  · rw [show reg st3.data .r13 = _ from hm3.regs .r13 _ h133]
    show 128#64 + ((frameEnv m0 st2.data 336 []).load 0 24 8 +
      (~~~reg st2.data .r13) * reg st2.data .rcx * 8#64 + reg st2.data .rbp) = _
    rw [hblv, h13, hcx2, hbp2]
    exact leafStart P _ _ _ g.rowEnd (bounds g).2.2.1
  · rw [show reg st3.data .rbp = _ from hm3.regs .rbp _ hbp3]
    show n136F ((frameEnv m0 st2.data 336 []).load 0 32 8) = _
    rw [hnbv, n136_val _ hnb3]

end
end NativeRustcVmX64.Sumcheck.Leaf
