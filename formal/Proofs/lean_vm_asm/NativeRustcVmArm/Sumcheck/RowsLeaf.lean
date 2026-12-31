module

public import NativeRustcVmArm.Sumcheck.RowsLeaf.Loop
public import NativeRustcVmArm.Sumcheck.InsD.Arith

/-!
# `Rows::leaf` on AArch64

**`rowsLeaf_spec`**: `rows.leaf position` (`position` X1) of the `Rows` at X0, X0 its tag, the
leaf at X2 and its width in X1. `b0` tests for no positions (`b10`, `b11` return `None`); `b1`
starts the search (`scan2`: `b2` compares position `j` with X1, `b3` goes on or gives up, `b4`).
Found at `k` (`found5`): `b5` takes the width (at most `MAX_LEAF_WORDS`), `b6` returns an empty
leaf (`b29`); `b7`, `b12` check the leaf's end (never short: the leaf's bytes are in the slice),
`b21` takes its first byte and starts the copy (`loop23`).
-/

namespace NativeRustcVmArm.Sumcheck.RowsLeaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RowsLeaf NativeRustcVmArm.Transcript
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Transcript.RowsLeaf

public section

variable {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

theorem umulh_small {x y : Nat} (h : x * y < 2 ^ 64) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BinOp.apply .umulh .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [NativeRustcVmArm.Sumcheck.InsD.umulh_toNat, toNat_ofNat_lt hx, toNat_ofNat_lt hy]
  exact Nat.div_eq_of_lt h

/-- The `Rows`' five words at X0. -/
structure Rw (P : BitVec 64) : Prop where
  w0 : NativeRustcVm.WordAt m0.dmem (off (rp m0) 0) (UInt64.ofBitVec P)
  w8 : NativeRustcVm.WordAt m0.dmem (off (rp m0) 8) rows.bytes.length.toUInt64
  w16 : NativeRustcVm.WordAt m0.dmem (off (rp m0) 16) (UInt64.ofBitVec q)
  w24 : NativeRustcVm.WordAt m0.dmem (off (rp m0) 24) rows.positions.size.toUInt64
  w32 : NativeRustcVm.WordAt m0.dmem (off (rp m0) 32) rows.width.toUInt64

section
variable [Labels]

/-- The `Rows`' environment. -/
theorem rowsEnv (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d)
    (h0 : d.regs.X0 = m0.regs.X0) :
    (Env.ofMachine d [(rp m0, 40)]).WF ∧ Match (Env.ofMachine d [(rp m0, 40)]) rowsS d :=
  ⟨Env.wf_of ⟨⟨rows_mapped g hc, g.nwR⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨known_ptr rfl (by show d.regs.X0.toBitVec = _; rw [h0]), trivial⟩ trivial trivial trivial⟩

omit [Labels] in
theorem loadR (g : Geo a q rows m0)
    {d : MachineData} (hc : Cm m0 d) {o : Nat} {w : UInt64}
    (ho : o + 8 ≤ 40) (h : NativeRustcVm.WordAt m0.dmem (off (rp m0) o) w) :
    (Env.ofMachine d [(rp m0, 40)]).load 0 o 8 = w.toBitVec :=
  load_ofMachine rfl (rowsW g hc ho h)

end

variable [Host] {c : Nat}

/-- **The `None` return** (`b10`, `b11`). -/
theorem none10 (hp : Placed code c) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b10Offset)) (hc : Cm m0 st.data)
    (hnone : rows.leaf m0.regs.X1 = none) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hwf : (Env.ofMachine st.data []).WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match (Env.ofMachine st.data []) regS st.data :=
    match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hwf hpc hm fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf
    (hpc1.trans (by rw [Nat.add_assoc, b10_next])) hm1 fun st2 hm2 hpc2 => ?_
  obtain ⟨hok, hmem, hx0⟩ := ok_b10
  have hm2' : Match (Env.ofMachine st.data []) (after b11 (after b10 regS)) st2.data :=
    (after_eq run_b11).symm ▸ ((after_eq run_b10).symm ▸ hm2)
  obtain ⟨hc2, -⟩ := hc.step0 hwf hm hm2' hok rfl hmem
  refine .done _ ⟨by simp only [PcOk] at hpc2; rw [hpc2]; simp only [retOf, hc2.x30], ?_, ?_,
    hc2.same, hc2.sv⟩
  · rw [hnone]; exact UInt64.toBitVec_inj.mp (hm2'.regs .X0 _ hx0)
  · intro ws h; rw [hnone] at h; cases h

private theorem nextPc {st : MachineState} {o n o' : Nat} (h : o + n = o')
    (hpc : st.pc = Host.addrOf (c + o + n)) : st.pc = Host.addrOf (c + o') := by
  rw [hpc, Nat.add_assoc, h]

omit [Host] in
private theorem regEnv (d : MachineData) : (Env.ofMachine d []).WF :=
  Env.wf_of trivial List.Pairwise.nil

private theorem regMatch (d : MachineData) : Match (Env.ofMachine d []) regS d :=
  match_ofMachine trivial rfl trivial trivial trivial trivial

variable {P : BitVec 64} {k : Nat}

private theorem empty29 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b29Offset)) (hc : Cm m0 st.data)
    (hz : rows.width = 0) (h1 : st.data.regs.X1.toBitVec = 0#64) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hf := regEnv st.data
  have hm := regMatch st.data
  refine exec_at (infix_of b29_in_code (by simp [b29]) hp) exit_b29 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hmem, h0, h1s⟩ := ok_b29
  obtain ⟨hc', -⟩ := hc.step0 hf hm hm' hok rfl hmem
  have h1' : st'.data.regs.X1 = st.data.regs.X1 := keepRegs hm hm' (by decide) h1s .X1 (by simp)
  refine .done _ ⟨?_, ?_, ?_, hc'.same, hc'.sv⟩
  · simp only [PcOk] at hpc'
    rw [hpc', retOf, retOf, hc'.x30]
  · rw [fd.hleaf]
    exact UInt64.toBitVec_inj.mp (hm'.regs .X0 _ h0)
  · intro l hl
    rw [fd.hleaf] at hl
    cases hl
    refine ⟨?_, out_full (k := k) (fun j hj ↦ by omega)⟩
    rw [h1', ← UInt64.toNat_toBitVec, h1, leafAt_size, hz]
    rfl

/-- In the found branch the whole leaf fits: it starts at byte
`bytes.length - (k + 1) * (8 * width)`. -/
private theorem setupCopy (hp : Placed code c) (rwds : Rw (q := q) (rows := rows) (m0 := m0) P)
    (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b7Offset)) (hc : Cm m0 st.data)
    (h0 : st.data.regs.X0 = m0.regs.X0) (h2 : st.data.regs.X2 = m0.regs.X2)
    (h1 : st.data.regs.X1.toBitVec = BitVec.ofNat 64 rows.width)
    (h8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 k)
    (h10 : st.data.regs.X10.toBitVec = 0#64 - BitVec.ofNat 64 (8 * (k + 1)))
    (hW0 : 0 < rows.width) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  let e := Env.ofMachine st.data [(rp m0, 40)]
  obtain ⟨hf, hm⟩ := rowsEnv fd.g hc h0
  have hW := fd.hW
  have hK := fd.hk
  have hn := fd.hn
  have hlen := fd.len_le
  have hend := rowEnd_le fd.hk fd.hlen
  rw [Nat.add_mul, Nat.one_mul] at hend
  have hload8 : (Sym.load 0 8 8).eval e = BitVec.ofNat 64 rows.bytes.length :=
    loadR fd.g hc (by decide) rwds.w8
  have hc8 : (Sym.reg .X8).eval e = BitVec.ofNat 64 k := h8
  have hc1 : (Sym.reg .X1).eval e = BitVec.ofNat 64 rows.width := h1
  have h8w : (x8 (.reg .X1)).eval e = BitVec.ofNat 64 (8 * rows.width) := by
    change UnOp.apply (.ubfm 61 60) .W64 ((Sym.reg .X1).eval e) = _
    rw [hc1, lsl3, toNat_ofNat_lt (by omega)]
  have hkr : kr.eval e = BitVec.ofNat 64 (k * (8 * rows.width)) := by
    change BinOp.apply .mul .W64 ((Sym.reg .X8).eval e) ((x8 (.reg .X1)).eval e) = _
    rw [hc8, h8w, mul64, ofNat_mul]
  have hhi : (.bin .umulh .W64 (.reg .X8) (x8 (.reg .X1)) : Sym).eval e = 0#64 := by
    change BinOp.apply .umulh .W64 ((Sym.reg .X8).eval e) ((x8 (.reg .X1)).eval e) = _
    rw [hc8, h8w]
    exact umulh_small (by omega) (by omega) (by omega)
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 rows.bytes.length)
      (BitVec.ofNat 64 (k * (8 * rows.width))) = false := by
    simp only [CmpOp.apply, low_W64, ofNat_ult (by omega : rows.bytes.length < 2 ^ 64)
      (by omega : k * (8 * rows.width) < 2 ^ 64),
      show ¬ rows.bytes.length < k * (8 * rows.width) by omega, decide_false]
  have hfit : (SBool.bit .W32 fitS 0).eval e = true := by
    have h1 : UnOp.apply (.ubfm 61 60) .W64 (BitVec.ofNat 64 rows.width) =
        BitVec.ofNat 64 (8 * rows.width) := by rw [lsl3, toNat_ofNat_lt (by omega)]
    have h2 : BinOp.apply .mul .W64 (BitVec.ofNat 64 k) (BitVec.ofNat 64 (8 * rows.width)) =
        BitVec.ofNat 64 (k * (8 * rows.width)) := by rw [mul64, ofNat_mul]
    have h3 : BinOp.apply .umulh .W64 (BitVec.ofNat 64 k) (BitVec.ofNat 64 (8 * rows.width)) =
        0#64 := umulh_small (by omega) (by omega) (by omega)
    simp only [SBool.eval, fitS, kr, x8, Sym.eval, show e.load 0 8 8 = _ from hload8,
      show e.regs .X8 = _ from hc8, show e.regs .X1 = _ from hc1, h1, h2, h3, hu,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7
    (show e.WF from hf) hpc (show Match e rowsS st.data from hm) fun st' hm' hpc' ↦ ?_
  change PcOk e _ _ _ at hpc'
  have hp12 : st'.pc = Host.addrOf (c + b12Offset) := by
    simpa only [PcOk, hfit, ↓reduceIte, hp.label (j := b12Offset) label_11_at] using hpc'
  obtain ⟨hok7, hmem7, h9s, h12s, h11s, h0s, hk7⟩ := ok_b7
  obtain ⟨hc', -⟩ := hc.step0 hf hm hm' hok7 rfl hmem7
  have hr := keepRegs hm hm' (by decide : Keep rowsS [.X1, .X2, .X10]) hk7
  have h9' : st'.data.regs.X9.toBitVec = BitVec.ofNat 64 (8 * rows.width) :=
    (hm'.regs .X9 _ h9s).trans h8w
  have h12' : st'.data.regs.X12.toBitVec =
      BitVec.ofNat 64 (rows.bytes.length - k * (8 * rows.width)) := by
    refine (hm'.regs .X12 _ h12s).trans ?_
    change BinOp.apply .sub .W64 ((Sym.load 0 8 8).eval e) (kr.eval e) = _
    rw [hload8, hkr, sub64, ofNat_sub (by omega) (by omega)]
  have h11' : st'.data.regs.X11.toBitVec = BitVec.ofNat 64 rows.bytes.length :=
    (hm'.regs .X11 _ h11s).trans hload8
  have h0' : st'.data.regs.X0 = m0.regs.X0 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm'.regs .X0 _ h0s).trans ?_
    change rp m0 + 0#64 = rp m0
    exact BitVec.add_zero _
  have hf1 := regEnv st'.data
  have hm1 := regMatch st'.data
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 hf1 hp12 hm1
    fun st'' hm'' hpc'' ↦ ?_
  obtain ⟨hok12, hmem12, hk12⟩ := ok_b12
  obtain ⟨hc'', -⟩ := hc'.step0 hf1 hm1 hm'' hok12 rfl hmem12
  have hr' := keepRegs hm1 hm'' (by decide : Keep regS [.X0, .X1, .X2, .X9, .X10, .X11]) hk12
  have hcmp : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (rows.bytes.length - k * (8 * rows.width)))
      (BitVec.ofNat 64 (8 * rows.width)) = false := by
    simp only [CmpOp.apply, low_W64,
      ofNat_ult (by omega : rows.bytes.length - k * (8 * rows.width) < 2 ^ 64)
      (by omega : 8 * rows.width < 2 ^ 64),
      show ¬ rows.bytes.length - k * (8 * rows.width) < 8 * rows.width by omega, decide_false]
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs,
    show (st'.data.regs.getXReg .X12).toBitVec = _ from h12',
    show (st'.data.regs.getXReg .X9).toBitVec = _ from h9', hcmp, Bool.not_false,
    ↓reduceIte] at hpc''
  have hp21 : st''.pc = Host.addrOf (c + b21Offset) :=
    hpc''.trans (hp.label (j := b21Offset) label_19_at)
  have h0'' : st''.data.regs.X0 = m0.regs.X0 := (hr' .X0 (by simp)).trans h0'
  obtain ⟨hf2, hm2⟩ := rowsEnv fd.g hc'' h0''
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) exit_b21 hf2 hp21 hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hok, hmem, hx0, hx8, hx10, hKp⟩ := ok_b21
  obtain ⟨hc3, -⟩ := hc''.step0 hf2 hm2 hm3 hok rfl hmem
  have hr'' := keepRegs hm2 hm3 (by decide : Keep rowsS [.X1, .X2, .X9]) hKp
  have hp23 : st3.pc = Host.addrOf (c + b23Offset) := by
    simpa only [PcOk, hp.label (j := b23Offset) label_21_at] using hpc3
  have e1 : st''.data.regs.X1 = st.data.regs.X1 := (hr' .X1 (by simp)).trans (hr .X1 (by simp))
  refine loop23 hp fd hp23 ⟨hc3, hm3.regs .X0 _ hx0, ?_, ?_, hm3.regs .X8 _ hx8,
    ?_, ?_, hW0, fun j hj ↦ by omega⟩
  · exact (congrArg UInt64.toBitVec ((hr'' .X1 (by simp)).trans e1)).trans h1
  · exact (hr'' .X2 (by simp)).trans ((hr' .X2 (by simp)).trans ((hr .X2 (by simp)).trans h2))
  · exact (congrArg UInt64.toBitVec ((hr'' .X9 (by simp)).trans (hr' .X9 (by simp)))).trans h9'
  · have hh := hm3.regs .X10 _ hx10
    refine hh.trans ?_
    let e2 := Env.ofMachine st''.data [(rp m0, 40)]
    change BinOp.apply .add .W64
      (BinOp.apply .mul .W64 st''.data.regs.X1.toBitVec st''.data.regs.X10.toBitVec)
      (BinOp.apply .add .W64 ((Sym.load 0 0 8).eval e2) st''.data.regs.X11.toBitVec) = _
    have hP : (Sym.load 0 0 8).eval e2 = P :=
      (loadR fd.g hc'' (by decide) rwds.w0).trans (UInt64.toBitVec_ofBitVec P)
    rw [hP, show st''.data.regs.X1.toBitVec = BitVec.ofNat 64 rows.width from
        (congrArg UInt64.toBitVec e1).trans h1,
      show st''.data.regs.X10.toBitVec = 0#64 - BitVec.ofNat 64 (8 * (k + 1)) from
        (congrArg UInt64.toBitVec ((hr' .X10 (by simp)).trans (hr .X10 (by simp)))).trans h10,
      show st''.data.regs.X11.toBitVec = BitVec.ofNat 64 rows.bytes.length from
        (congrArg UInt64.toBitVec (hr' .X11 (by simp))).trans h11',
      mul64, add64, add64]
    have hs : (k + 1) * (8 * rows.width) ≤ rows.bytes.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have e : BitVec.ofNat 64 (start rows k) =
        BitVec.ofNat 64 rows.bytes.length -
          BitVec.ofNat 64 rows.width * BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [ofNat_mul, show rows.width * (8 * (k + 1)) = (k + 1) * (8 * rows.width) by ring,
        ofNat_sub hs (by omega)]
    rw [off, e, show (0#64 : BitVec 64) = 0 from rfl]
    ring

private theorem found (hp : Placed code c) (rwds : Rw (q := q) (rows := rows) (m0 := m0) P)
    (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b5Offset)) (hc : Cm m0 st.data)
    (h0 : st.data.regs.X0 = m0.regs.X0) (h2 : st.data.regs.X2 = m0.regs.X2)
    (h8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 k)
    (h10 : st.data.regs.X10.toBitVec = 0#64 - BitVec.ofNat 64 (8 * (k + 1))) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  let e := Env.ofMachine st.data [(rp m0, 40)]
  obtain ⟨hf, hm⟩ := rowsEnv fd.g hc h0
  have hW := fd.hW
  have hrw : (Sym.load 0 32 8).eval e = BitVec.ofNat 64 rows.width :=
    loadR fd.g hc (by decide) rwds.w32
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5
    (show e.WF from hf) hpc (show Match e rowsS st.data from hm) fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hmem, h1s, h0s, hkeep⟩ := ok_b5
  obtain ⟨hc', -⟩ := hc.step0 hf hm hm' hok rfl hmem
  have hr := keepRegs hm hm' (by decide : Keep rowsS [.X2, .X8, .X10]) hkeep
  have h1' : st'.data.regs.X1.toBitVec = BitVec.ofNat 64 rows.width := (hm'.regs .X1 _ h1s).trans hrw
  have h0' : st'.data.regs.X0 = m0.regs.X0 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm'.regs .X0 _ h0s).trans ?_
    change rp m0 + 0#64 = rp m0
    exact BitVec.add_zero _
  have hb (x : Nat) (hx : x ≤ 64) :
      (! (CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) 64#64) &&
       ! (CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) 64#64)) = false := by
    simp only [CmpOp.apply, low_W64]
    rw [ofNat_ult (by omega : x < 2 ^ 64) (by decide : 64 < 2 ^ 64),
      ofNat_beq (by omega : x < 2 ^ 64) (by decide : 64 < 2 ^ 64)]
    rcases Nat.lt_or_eq_of_le hx with hlt | heq
    · simp [hlt]
    · simp [heq]
  have hp6 : st'.pc = Host.addrOf (c + b5Offset + b5.length) := by
    simpa only [PcOk, SBool.eval, hrw, show (Sym.lit 64).eval e = 64#64 from rfl,
      hb _ hW, Bool.false_eq_true, ↓reduceIte] using hpc'
  have hf' := regEnv st'.data
  have hm'0 := regMatch st'.data
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hf'
    (nextPc b5_next hp6) hm'0 fun st'' hm'' hpc'' ↦ ?_
  obtain ⟨hok6, hm6, hr6⟩ := ok_b6
  obtain ⟨hc'', -⟩ := hc'.step0 hf' hm'0 hm'' hok6 rfl hm6
  have hr' := keepRegs hm'0 hm'' (by decide : Keep regS [.X0, .X1, .X2, .X8, .X10]) hr6
  have h1'' := (congrArg UInt64.toBitVec (hr' .X1 (by simp))).trans h1'
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs,
    show (st'.data.regs.getXReg .X1).toBitVec = _ from h1', CmpOp.apply, low_W64,
    ofNat_beq (by omega : rows.width < 2 ^ 64) (by decide : 0 < 2 ^ 64)] at hpc''
  by_cases hz : rows.width = 0
  · have hp29 : st''.pc = Host.addrOf (c + b29Offset) := by
      simpa only [hz, decide_true, ↓reduceIte, hp.label (j := b29Offset) label_26_at] using hpc''
    exact empty29 hp fd hp29 hc'' hz (hz ▸ h1'')
  · have hp7 : st''.pc = Host.addrOf (c + b6Offset + b6.length) := by
      simpa only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] using hpc''
    exact setupCopy hp rwds fd (nextPc b6_next hp7) hc'' ((hr' .X0 (by simp)).trans h0')
      ((hr' .X2 (by simp)).trans ((hr .X2 (by simp)).trans h2)) h1''
      ((congrArg UInt64.toBitVec (hr' .X8 (by simp))).trans
        ((congrArg UInt64.toBitVec (hr .X8 (by simp))).trans h8))
      ((congrArg UInt64.toBitVec (hr' .X10 (by simp))).trans
        ((congrArg UInt64.toBitVec (hr .X10 (by simp))).trans h10)) (by omega)

private structure Scan (j : Nat) (d : MachineData) : Prop where
  cm : Cm m0 d
  x0 : d.regs.X0 = m0.regs.X0
  x1 : d.regs.X1 = m0.regs.X1
  x2 : d.regs.X2 = m0.regs.X2
  x8 : d.regs.X8.toBitVec = BitVec.ofNat 64 j
  x9 : d.regs.X9.toBitVec = q
  x10 : d.regs.X10.toBitVec = 0#64 - BitVec.ofNat 64 (8 * (j + 1))
  x11 : d.regs.X11.toBitVec = BitVec.ofNat 64 (8 * rows.positions.size)
  lt : j < rows.positions.size
  ne : ∀ i (hi : i < j), rows.positions[i]'(by omega) ≠ m0.regs.X1

omit [Host] in
private theorem positions_le (g : Geo a q rows m0) : rows.positions.size ≤ 223 := by
  have h := g.ra.positions.1
  rwa [Array.length_toList] at h

omit [Host] in
private theorem wordEq (x y : UInt64) :
    CmpOp.apply .eq .W64 x.toBitVec y.toBitVec = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toBitVec_inj]

private theorem scanRows (hp : Placed code c) (g : Geo a q rows m0)
    {st : MachineState} {j : Nat} (hpc : st.pc = Host.addrOf (c + b2Offset))
    (s : Scan (q := q) (rows := rows) (m0 := m0) j st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hn := positions_le g
  have hj := s.lt
  have hq := g.nwQ
  have ha := g.apOQ
  have hx : (off q (8 * j)).toNat = q.toNat + 8 * j := toNat_off (by omega)
  have hnw : NativeRustcVm.NoWrap (off q (8 * j)) 8 := by
    change (off q (8 * j)).toNat + 8 ≤ 2 ^ 64
    omega
  have hap : NativeRustcVm.Apart (off q (8 * j)) 8 (out m0) 512 := by
    unfold NativeRustcVm.Apart at ha ⊢
    omega
  have hw : NativeRustcVm.WordAt st.data.dmem (off q (8 * j)) rows.positions[j] := by
    refine keepW g s.cm hnw hap ?_
    have hword := (wordsAt_iff.mp g.ra.positions.2) j (by simpa only [Array.length_toList] using hj)
    simpa only [Array.getElem_toList] using hword
  let e := Env.ofMachine st.data [(off q (8 * j), 8)]
  have hf : e.WF := Env.wf_of ⟨⟨mapped_of_word hw, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have haddr : scanAddr.eval e = off q (8 * j) + BitVec.ofInt 64 0 := by
    change BinOp.apply .add .W64 st.data.regs.X9.toBitVec
      (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64 st.data.regs.X8.toBitVec) = _
    rw [s.x9, s.x8, memExt3, add64, toNat_ofNat_lt (by omega : j < 2 ^ 64),
      Nat.mul_comm j 8, ofInt_zero64, BitVec.add_zero]
  have hm : Match e scanS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨haddr, trivial⟩
  have hload : (Sym.load 0 0 8).eval e = rows.positions[j].toBitVec := by
    apply load_ofMachine (m := st.data) (rs := [(off q (8 * j), 8)]) rfl
    rwa [off_zero]
  have hX1 : (Sym.reg .X1).eval e = m0.regs.X1.toBitVec := congrArg UInt64.toBitVec s.x1
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hmem, hkeep⟩ := ok_b2
  obtain ⟨hc', -⟩ := s.cm.step0 hf hm hm' hok rfl hmem
  have hr := keepRegs hm hm' (by decide : Keep scanS [.X0, .X1, .X2, .X8, .X9, .X10, .X11]) hkeep
  have hx0 : st'.data.regs.X0 = m0.regs.X0 := (hr .X0 (by simp)).trans s.x0
  have hx1 : st'.data.regs.X1 = m0.regs.X1 := (hr .X1 (by simp)).trans s.x1
  have hx2 : st'.data.regs.X2 = m0.regs.X2 := (hr .X2 (by simp)).trans s.x2
  have hx8 : st'.data.regs.X8.toBitVec = BitVec.ofNat 64 j :=
    (congrArg UInt64.toBitVec (hr .X8 (by simp))).trans s.x8
  have hx9 : st'.data.regs.X9.toBitVec = q :=
    (congrArg UInt64.toBitVec (hr .X9 (by simp))).trans s.x9
  have hx10 : st'.data.regs.X10.toBitVec = 0#64 - BitVec.ofNat 64 (8 * (j + 1)) :=
    (congrArg UInt64.toBitVec (hr .X10 (by simp))).trans s.x10
  have hx11 : st'.data.regs.X11.toBitVec = BitVec.ofNat 64 (8 * rows.positions.size) :=
    (congrArg UInt64.toBitVec (hr .X11 (by simp))).trans s.x11
  simp only [PcOk, SBool.eval, hload, hX1, wordEq] at hpc'
  by_cases he : rows.positions[j] = m0.regs.X1
  · have hp5 : st'.pc = Host.addrOf (c + b5Offset) := by
      simpa only [he, decide_true, ↓reduceIte, hp.label (j := b5Offset) label_4_at] using hpc'
    have hleaf : rows.leaf m0.regs.X1 = some (rows.leafAt j) := by
      simp only [RowsW.leaf, findIdx_some hj s.ne he, Option.map_some]
    obtain ⟨P, -, h0, h8, hB, hIn⟩ := g.ra.bytes
    rw [← off_zero (rp m0)] at h0
    have hR : Rw (q := q) (rows := rows) (m0 := m0) P :=
      ⟨h0, h8, g.ra.positions_ptr, g.ra.positions_len, g.ra.width⟩
    have hF : Fd a q rows m0 P j :=
      ⟨g, hj, hn, g.ra.width_le, g.ra.bytes_len, hB, hIn, g.anw, hleaf⟩
    exact found hp hR hF hp5 hc' hx0 hx2 hx8 hx10
  · have hp3 : st'.pc = Host.addrOf (c + b2Offset + b2.length) := by
      simpa only [he, decide_false, Bool.false_eq_true, ↓reduceIte] using hpc'
    have hf' := regEnv st'.data
    have hm'0 := regMatch st'.data
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hf'
      (nextPc b2_next hp3) hm'0 fun st'' hm'' hpc'' ↦ ?_
    obtain ⟨hok3, hmem3, h10s, h8s, hk3⟩ := ok_b3
    obtain ⟨hc'', -⟩ := hc'.step0 hf' hm'0 hm'' hok3 rfl hmem3
    have hr' := keepRegs hm'0 hm'' (by decide : Keep regS [.X0, .X1, .X2, .X9, .X11]) hk3
    have hne' (i : Nat) (hi : i < j + 1) : rows.positions[i]'(by omega) ≠ m0.regs.X1 := by
      by_cases hij : i = j
      · subst i; exact he
      · exact s.ne i (by omega)
    have e3 : BitVec.ofNat 64 (8 * rows.positions.size) +
        (0#64 - BitVec.ofNat 64 (8 * (j + 1)) - BitVec.ofNat 64 8) + BitVec.ofNat 64 8 =
        BitVec.ofNat 64 (8 * (rows.positions.size - (j + 1))) := by
      rw [show 8 * (rows.positions.size - (j + 1)) =
        8 * rows.positions.size - 8 * (j + 1) by omega, ← ofNat_sub (by omega) (by omega),
        show (0#64 : BitVec 64) = 0 from rfl]
      ring
    have hcond := ofNat_beq (a := 8 * (rows.positions.size - (j + 1))) (b := 0) (by omega)
      (by decide)
    simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs,
      show (st'.data.regs.getXReg .X10).toBitVec = _ from hx10,
      show (st'.data.regs.getXReg .X11).toBitVec = _ from hx11, CmpOp.apply, low_W64, add64,
      sub64, e3, hcond] at hpc''
    by_cases hlast : j + 1 = rows.positions.size
    · have h8e : 8 * (rows.positions.size - (j + 1)) = 0 := by omega
      have hp4 : st''.pc = Host.addrOf (c + b3Offset + b3.length) := by
        simpa only [h8e, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hpc''
      have hNone : rows.leaf m0.regs.X1 = none := by
        simp only [RowsW.leaf, findIdx_none (fun i hi ↦ hne' i (by omega)), Option.map_none]
      have hf'' := regEnv st''.data
      have hr'' := regMatch st''.data
      refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hf''
        (nextPc b3_next hp4) hr'' fun st3 hm3' hpc3 ↦ ?_
      obtain ⟨hok4, hmem4⟩ := ok_b4
      obtain ⟨hc3, -⟩ := hc''.step0 hf'' hr'' hm3' hok4 rfl hmem4
      simp only [PcOk, hp.label (j := b10Offset) label_9_at] at hpc3
      exact none10 hp hpc3 hc3 hNone
    · have h8n : 8 * (rows.positions.size - (j + 1)) ≠ 0 := by omega
      have hp2 : st''.pc = Host.addrOf (c + b2Offset) := by
        simpa only [h8n, decide_false, Bool.not_false, ↓reduceIte,
          hp.label (j := b2Offset) label_2_at] using hpc''
      refine scanRows hp g (j := j + 1) hp2 ⟨hc'', (hr' .X0 (by simp)).trans hx0,
        (hr' .X1 (by simp)).trans hx1, (hr' .X2 (by simp)).trans hx2, ?_,
        (congrArg UInt64.toBitVec (hr' .X9 (by simp))).trans hx9, ?_,
        (congrArg UInt64.toBitVec (hr' .X11 (by simp))).trans hx11, by omega, hne'⟩
      · have hh := hm''.regs .X8 _ h8s
        change st''.data.regs.X8.toBitVec = BinOp.apply .add .W64 st'.data.regs.X8.toBitVec 1 at hh
        rw [hh, hx8, add64]
        exact ofNat_add j 1
      · have hh := hm''.regs .X10 _ h10s
        change st''.data.regs.X10.toBitVec = BinOp.apply .sub .W64 st'.data.regs.X10.toBitVec 8 at hh
        rw [hh, hx10, sub64, show 8 * (j + 1 + 1) = 8 * (j + 1) + 8 by ring, ← ofNat_add]
        change _ - BitVec.ofNat 64 8 = _
        ring
termination_by rows.positions.size - j
decreasing_by omega

/-- `Rows::leaf` finds the first matching position and copies its leaf to the output. -/
theorem rowsLeaf_spec (hp : Placed code c) (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) :
    Spec (Labels.label entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows) := by
  intro m0 h
  have g := geo h
  have hn := positions_le g
  let s : MachineState := ⟨m0, Labels.label entryLabel⟩
  have hpc : s.pc = Host.addrOf (c + b0Offset) := hp.label entry_at
  have hc : Cm m0 m0 := Cm.entry
  obtain ⟨hf, hm⟩ := rowsEnv g hc rfl
  let e := Env.ofMachine m0 [(rp m0, 40)]
  have hload : (Sym.load 0 24 8).eval e = BitVec.ofNat 64 rows.positions.size :=
    loadR g hc (by decide) g.ra.positions_len
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) exit_b0
    (show e.WF from hf) hpc (show Match e rowsS m0 from hm) fun st hm' hpc' ↦ ?_
  obtain ⟨hok, hmem, h8s, hk⟩ := ok_b0
  obtain ⟨hc', -⟩ := hc.step0 hf hm hm' hok rfl hmem
  have hr := keepRegs hm hm' (by decide : Keep rowsS [.X1, .X2]) hk
  have hx10 : st.data.regs.X10.toBitVec = BitVec.ofNat 64 rows.positions.size :=
    (hm'.regs .X10 _ h8s).trans hload
  change PcOk e _ _ _ at hpc'
  simp only [PcOk, SBool.eval, hload, show (Sym.lit 0).eval e = 0#64 from rfl, CmpOp.apply, low_W64,
    ofNat_beq (a := rows.positions.size) (b := 0) (by omega) (by decide)] at hpc'
  by_cases hz : rows.positions.size = 0
  · have hp10 : st.pc = Host.addrOf (c + b10Offset) := by
      simpa only [hz, decide_true, ↓reduceIte, hp.label (j := b10Offset) label_9_at] using hpc'
    have hNone : rows.leaf m0.regs.X1 = none := by
      have he := findIdx_none (x := m0.regs.X1) (ps := rows.positions) (fun i hi ↦ by omega)
      simp only [RowsW.leaf, he, Option.map_none]
    exact none10 hp hp10 hc' hNone
  · have hp1 : st.pc = Host.addrOf (c + b0Offset + b0.length) := by
      simpa only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] using hpc'
    have h0s : (after b0 rowsS).reg .X0 = some (.ptr 0 0) := by decide +kernel
    have hp_eval {d : MachineData} :
        (Sym.ptr 0 0).eval (Env.ofMachine d [(rp m0, 40)]) = rp m0 := by
      change rp m0 + 0#64 = rp m0
      exact BitVec.add_zero _
    have hx0 : st.data.regs.X0 = m0.regs.X0 :=
      UInt64.toBitVec_inj.mp ((hm'.regs .X0 _ h0s).trans hp_eval)
    obtain ⟨hf', hm'0⟩ := rowsEnv g hc' hx0
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hf'
      (nextPc b0_next hp1) hm'0 fun st' hm'' hpc'' ↦ ?_
    obtain ⟨hok1, hmem1, h9s, h11s, h8s1, h10s, h0s1, hk1⟩ := ok_b1
    obtain ⟨hc'', -⟩ := hc'.step0 hf' hm'0 hm'' hok1 rfl hmem1
    have hr' := keepRegs hm'0 hm'' (by decide : Keep rowsS [.X1, .X2]) hk1
    have hp2 : st'.pc = Host.addrOf (c + b2Offset) := nextPc b1_next hpc''
    refine scanRows hp g (j := 0) hp2 ⟨hc'',
      UInt64.toBitVec_inj.mp ((hm''.regs .X0 _ h0s1).trans hp_eval),
      (hr' .X1 (by simp)).trans (hr .X1 (by simp)), (hr' .X2 (by simp)).trans (hr .X2 (by simp)),
      hm''.regs .X8 _ h8s1, ?_, ?_, ?_, by omega, fun i hi ↦ by omega⟩
    · exact (hm''.regs .X9 _ h9s).trans
        ((loadR g hc' (by decide) g.ra.positions_ptr).trans (UInt64.toBitVec_ofBitVec q))
    · exact (hm''.regs .X10 _ h10s).trans (by
        change BitVec.ofNat 64 (2 ^ 64 - 8) = _
        decide)
    · have h' := hm''.regs .X11 _ h11s
      change st'.data.regs.X11.toBitVec = UnOp.apply (.ubfm 61 60) .W64 st.data.regs.X10.toBitVec at h'
      rw [h', hx10, lsl3, toNat_ofNat_lt (by omega)]

end

end NativeRustcVmArm.Sumcheck.RowsLeaf
