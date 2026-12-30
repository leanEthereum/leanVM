module

public import NativeRustcVmX64.Sumcheck.RowsLeaf.Loop
public import NativeRustcVmX64.Sumcheck.Common

/-!
# `Rows::leaf` on x86-64

**`rowsLeaf_spec`**: `rows.leaf position` (`position` RSI) of the `Rows` at RDI, RAX its tag, the
leaf at RDX and its width in RDX. `b0` tests for no positions (`b5` returns `None`); `b1` pushes
R15, R14 and RBX (the frame, `slots`). The search (`b2`, `b3`: `scan2`) compares position `j` with
RSI until it is found or none is left (`b4`, `None`). Found at `k` (`found6`): `b6` takes the width
(at most `MAX_LEAF_WORDS`), `b7` returns an empty leaf (`b15`), `b8`, `b16` and `b24` find the
leaf, which lies within the bytes; a width of one writes its word alone (`b40`, `tail41`), a wider
one copies two words a turn (`b25`, `loop29`).
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.RowsLeaf
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 add_mul8 keep_reg eq_u64 negAdd_ofNat)

public section

/-! ## The flag `b8` tests -/

theorem mulC_false {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x * y < 2 ^ 64) :
    CmpOp.apply .mulC .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = false := by
  have e : (BitVec.ofNat 64 x * BitVec.ofNat 64 y).toNat = x * y := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt h]
  simp only [CmpOp.apply, low_W64, BitVec.unsigned, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  push_cast
  simp

theorem flag_byte (x y : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0))
      (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0))
        (BinOp.apply .merge .W8 y (BitVec.ofNat 64 0)))) (BitVec.ofNat 64 1) = false := by
  simp only [CmpOp.apply, BinOp.apply, NativeRustcVmX64.Sumcheck.low8_merge, low_ext]
  decide

variable [Labels] in
theorem flag8_eval {env : Env} {k w L : Nat} (h8 : env.regs .r8 = BitVec.ofNat 64 k)
    (hw : env.regs .rcx = BitVec.ofNat 64 w) (hl : env.load 1 8 8 = BitVec.ofNat 64 L)
    (hle : k * (8 * w) ≤ L) (hL : L < 2 ^ 64) (hrow : 8 * w < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.apply .eq .W8 (flag8.eval env) (BitVec.ofNat 64 1) = false := by
  have hs : BinOp.apply .mul .W64 (env.regs .rcx) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * w) := by
    rw [hw, mul_ofNat, Nat.mul_comm]
  have hb : CmpOp.apply .ult .W64 (env.load 1 8 8)
      (BinOp.apply .mul .W64 (env.regs .r8) (BinOp.apply .mul .W64 (env.regs .rcx)
        (BitVec.ofNat 64 8))) = false := by
    rw [hs, h8, hl, mul_ofNat, ult_ofNat hL (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  have hc : CmpOp.apply .mulC .W64 (env.regs .r8)
      (BinOp.apply .mul .W64 (env.regs .rcx) (BitVec.ofNat 64 8)) = false := by
    rw [hs, h8]; exact mulC_false (by omega) hrow (by omega)
  simp only [flag8, kr, borrow8, Sym.eval, SBool.eval, hb, hc, Bool.false_eq_true, ↓reduceIte]
  exact flag_byte _ _

/-! ## The `Rows` -/

section
variable (q : BitVec 64) (rows : RowsW) (m0 : MachineData)

/-- The `Rows`'s five words at RDI. -/
structure Rw (P : BitVec 64) : Prop where
  w0 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rdi) 0) (UInt64.ofBitVec P)
  w8 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rdi) 8) rows.bytes.length.toUInt64
  w16 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rdi) 16) (UInt64.ofBitVec q)
  w24 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rdi) 24) rows.positions.size.toUInt64
  w32 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rdi) 32) rows.width.toUInt64

end

variable {a q rows m0} {P : BitVec 64}

theorem Rw.mapped (h : Rw q rows m0 P) : NativeRustcVm.Mapped m0.dmem (reg m0 .rdi) 40 :=
  mapped40 fun j hj ↦ by
    interval_cases j
    · exact ⟨_, h.w0⟩
    · exact ⟨_, h.w8⟩
    · exact ⟨_, h.w16⟩
    · exact ⟨_, h.w24⟩
    · exact ⟨_, h.w32⟩

/-- A word of the `Rows`, kept. -/
theorem rdR (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {o : Nat} {w : UInt64}
    (ho : o + 8 ≤ 40) (h : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rdi) o) w) :
    NativeRustcVm.WordAt d.dmem (off (reg m0 .rdi) o) w :=
  keepB g hc g.nwR (Apart.symm' g.apOR) g.apR (by rw [length_wordBytes]; omega) h

variable [Labels] in
/-- The environment of a block reading the `Rows`. -/
theorem rowsEnv (g : Geo a q rows m0) (hw : Rw q rows m0 P) {d : MachineData} (hc : Cm m0 d)
    (hrdi : reg d .rdi = reg m0 .rdi) :
    (frameEnv m0 d 24 [(reg m0 .rdi, 40)]).WF ∧
      Match (frameEnv m0 d 24 [(reg m0 .rdi, 40)]) rowsS d :=
  ⟨wf1 g hc.frame (Mapped.keeps hw.mapped hc.frame.kept) g.nwR g.apR,
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, known_ptr rfl hrdi, trivial⟩ trivial
      trivial trivial⟩

theorem rowsS_some : ∀ r ∈ allRegs, (rowsS.reg r).isSome := by decide

theorem loadR (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {o : Nat} {w : UInt64}
    (ho : o + 8 ≤ 40) (h : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rdi) o) w) :
    (frameEnv m0 d 24 [(reg m0 .rdi, 40)]).load 1 o 8 = w.toBitVec :=
  load_ofMachine rfl (rdR g hc ho h)

variable [Host] {c : Nat}

/-! ## Found -/

omit [Host] in
/-- The leaf's start plus a word, as `b25` computes it from the negated offset. -/
theorem rbx_start (P : BitVec 64) {L w k : Nat} (h : (k + 1) * (8 * w) ≤ L) :
    BitVec.ofNat 64 8 + (-(BitVec.ofNat 64 (8 * (k + 1))) * BitVec.ofNat 64 w +
      (P + BitVec.ofNat 64 L)) = off P (L - (k + 1) * (8 * w) + 8) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel]
  simp only [off, BitVec.ofNat_add, BitVec.ofNat_mul]
  ring

/-- **Position `k` found**, at `b6`: the width, the leaf's start, then the copy. -/
theorem found6 (hp : Placed code c) {k : Nat} (fd : Fd a q rows m0 P k) (hw : Rw q rows m0 P)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + b6Offset)) (hc : Cm m0 st.data)
    (hrdi : reg st.data .rdi = reg m0 .rdi) (hrdx : reg st.data .rdx = reg m0 .rdx)
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 k)
    (hr11 : reg st.data .r11 = -(BitVec.ofNat 64 (8 * (k + 1)))) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have g := fd.g
  have hW : rows.width ≤ 64 := fd.hW
  have hk := fd.hk
  have hn := fd.hn
  have hll := fd.len_lt
  have hkk := rowEnd_le fd.hk fd.hlen
  have hsl : stop rows k ≤ rows.bytes.length := Nat.sub_le _ _
  have hst := fd.stop_eq
  -- `b6`: the width.
  obtain ⟨hwf, hm⟩ := rowsEnv g hw hc hrdi
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf nofun hpc hm
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid1, hmem1, hrcx1, hk1⟩ := ok_b6
  obtain ⟨hc1, hd1, hr1⟩ := blk (rs := [.rcx]) hc hwf hm hm1 hmid1 hmem1 rowsS_some hk1
  have hl32 := loadR g hc (o := 32) (by omega) hw.w32
  have hcnd1 := pc_cond hpc1 (b := false) (by
    show ((!CmpOp.apply .ult .W64 (Env.load _ 1 32 8) (BitVec.ofNat 64 64)) &&
      !CmpOp.apply .eq .W64 (Env.load _ 1 32 8) (BitVec.ofNat 64 64)) = _
    rw [hl32, toBitVec_toUInt64, ult_ofNat (by omega) (by omega), beq_ofNat (by omega) (by omega)]
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd1
  have hrcx1' : reg st1.data .rcx = BitVec.ofNat 64 rows.width :=
    (show reg st1.data .rcx = _ from hm1.regs .rcx _ hrcx1).trans hl32
  -- `b7`: RAX = 1; an empty leaf?
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7 (wf0 g hc1.frame) nofun
    (next_pc' b6_next hcnd1) (match_reg hc1.frame) fun st2 hm2 hpc2 => ?_
  obtain ⟨hok2, hrax2⟩ := ok_b7
  obtain ⟨hc2, hd2, hr2⟩ := blkR g hc1 hm2 hok2
  have hrax2' : reg st2.data .rax = BitVec.ofNat 64 1 := hm2.regs .rax _ hrax2
  have hcnd2 := pc_cond hpc2 (b := decide (rows.width = 0)) (by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st1.data .rcx) (reg st1.data .rcx))
      (BitVec.ofNat 64 0) = _
    rw [hrcx1', and_self_ofNat, beq_ofNat (by omega) (by omega)])
  by_cases hW0 : rows.width = 0
  · simp only [hW0, decide_true, ↓reduceIte] at hcnd2
    refine exec_at (infix_of b15_in_code (by simp [b15]) hp) exit_b15 (wf0 g hc2.frame) nofun
      (hcnd2.trans (hp.label label_10_at)) (match_reg hc2.frame) fun st3 hm3 hpc3 => ?_
    obtain ⟨hok3, hrcx3⟩ := ok_b15
    obtain ⟨hc3, hd3, hr3⟩ := blkR g hc2 hm3 hok3
    simp only [PcOk] at hpc3
    refine done45 hp fd (hpc3.trans (hp.label label_40_at)) hc3 ((hr3 .rax rfl).trans hrax2') ?_
      fun j hj ↦ absurd hj (by omega)
    rw [show reg st3.data .rcx = _ from hm3.regs .rcx _ hrcx3, hW0]
    rfl
  simp only [hW0, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd2
  have hle : k * (8 * rows.width) ≤ rows.bytes.length := by rw [Nat.add_mul] at hkk; omega
  -- `b8`: the leaf's end.
  have hrdi2 : reg st2.data .rdi = reg m0 .rdi :=
    (hr2 .rdi rfl).trans ((hr1 .rdi rfl).trans hrdi)
  obtain ⟨hwf3, hm3⟩ := rowsEnv g hw hc2 hrdi2
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf3 nofun
    (next_pc' b7_next hcnd2) hm3 fun st3 hm3' hpc3 => ?_
  obtain ⟨hmid3, hmem3, hrbx3, hrsi3, hr143, hrdx3, hk3⟩ := ok_b8
  obtain ⟨hc3, hd3, hr3⟩ := blk (rs := [.rax, .rbx, .rdx, .rsi, .r8, .r9, .r14]) hc2 hwf3 hm3
    hm3' hmid3 hmem3 rowsS_some hk3
  have hr8_2 : reg st2.data .r8 = BitVec.ofNat 64 k := (hr2 .r8 rfl).trans ((hr1 .r8 rfl).trans hr8)
  have hrcx2 : reg st2.data .rcx = BitVec.ofNat 64 rows.width := (hr2 .rcx rfl).trans hrcx1'
  have hl8 := loadR g hc2 (o := 8) (by omega) hw.w8
  have hcnd3 := pc_cond hpc3 (b := true) (by
    show (!CmpOp.apply .eq .W8 (flag8.eval _) (BitVec.ofNat 64 1)) = true
    rw [flag8_eval hr8_2 hrcx2 hl8 hle (by omega) (by omega) (by omega)]
    rfl)
  simp only [↓reduceIte] at hcnd3
  have hrsi3' : reg st3.data .rsi = BitVec.ofNat 64 (8 * rows.width) := by
    rw [show reg st3.data .rsi = _ from hm3'.regs .rsi _ hrsi3]
    show BinOp.apply .mul .W64 (reg st2.data .rcx) (BitVec.ofNat 64 8) = _
    rw [hrcx2, mul_ofNat, Nat.mul_comm]
  have hrbx3' : reg st3.data .rbx = reg m0 .rdx := by
    rw [show reg st3.data .rbx = _ from hm3'.regs .rbx _ hrbx3]
    exact (hr2 .rdx rfl).trans ((hr1 .rdx rfl).trans hrdx)
  have hr143' : reg st3.data .r14 = BitVec.ofNat 64 rows.bytes.length := by
    rw [show reg st3.data .r14 = _ from hm3'.regs .r14 _ hr143]
    exact hl8.trans (toBitVec_toUInt64 _)
  have hrdx3' : reg st3.data .rdx = BitVec.ofNat 64 (stop rows k) := by
    rw [show reg st3.data .rdx = _ from hm3'.regs .rdx _ hrdx3]
    show BinOp.apply .sub .W64 (Env.load _ 1 8 8) (BinOp.apply .mul .W64 (reg st2.data .r8)
      (BinOp.apply .mul .W64 (reg st2.data .rcx) (BitVec.ofNat 64 8))) = _
    rw [hl8, toBitVec_toUInt64, hr8_2, hrcx2, mul_ofNat, mul_ofNat, Nat.mul_comm rows.width 8,
      sub_ofNat hle (by omega)]
  -- `b16`: the leaf within the bytes.
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) exit_b16 (wf0 g hc3.frame) nofun
    (hcnd3.trans (hp.label label_18_at)) (match_reg hc3.frame) fun st4 hm4 hpc4 => ?_
  obtain ⟨hok4, hr84, hr104⟩ := ok_b16
  obtain ⟨hc4, hd4, hr4⟩ := blkR g hc3 hm4 hok4
  have hcnd4 := pc_cond hpc4 (b := true) (by
    show (!CmpOp.apply .ult .W64 (reg st3.data .rdx) (reg st3.data .rsi)) = _
    rw [hrdx3', hrsi3', ult_ofNat (by omega) (by omega)]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    omega)
  simp only [↓reduceIte] at hcnd4
  have hsub : BinOp.apply .add .W64 (reg st3.data .rsi) (BitVec.ofNat 64 18446744073709551608) =
      BitVec.ofNat 64 (8 * (rows.width - 1)) := by
    rw [hrsi3', add64, BitVec.add_comm, ← add64,
      show (18446744073709551608 : Nat) = 2 ^ 64 - 8 from rfl,
      negAdd_ofNat (by omega) (by omega), Nat.mul_sub, Nat.mul_one]
  have hr84' : reg st4.data .r8 = BitVec.ofNat 64 (8 * rows.width - 8) := by
    rw [show reg st4.data .r8 = _ from hm4.regs .r8 _ hr84]
    exact hsub.trans (by rw [Nat.mul_sub, Nat.mul_one])
  have hr104' : reg st4.data .r10 = BitVec.ofNat 64 rows.width := by
    rw [show reg st4.data .r10 = _ from hm4.regs .r10 _ hr104]
    show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (reg st3.data .rsi)
      (BitVec.ofNat 64 18446744073709551608)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 1) = _
    rw [hsub, shr3 (by omega), add_ofNat, Nat.sub_add_cancel (by omega)]
  -- `b24`: the bytes' address; one word?
  have hrdi4 : reg st4.data .rdi = reg m0 .rdi := (hr4 .rdi rfl).trans ((hr3 .rdi rfl).trans hrdi2)
  obtain ⟨hwf5, hm5⟩ := rowsEnv g hw hc4 hrdi4
  refine exec_at (infix_of b24_in_code (by simp [b24]) hp) exit_b24 hwf5 nofun
    (hcnd4.trans (hp.label label_19_at)) hm5 fun st5 hm5' hpc5 => ?_
  obtain ⟨hmid5, hmem5, hrax5, hrdi5, hr95, hk5⟩ := ok_b24
  obtain ⟨hc5, hd5, hr5⟩ := blk (rs := [.rax, .rdi, .r9]) hc4 hwf5 hm5 hm5' hmid5 hmem5
    rowsS_some hk5
  have hl0 := loadR g hc4 (o := 0) (by omega) hw.w0
  have hrax5' : reg st5.data .rax = BitVec.ofNat 64 1 := hm5'.regs .rax _ hrax5
  have hrdi5' : reg st5.data .rdi = reg m0 .rdx := by
    rw [show reg st5.data .rdi = _ from hm5'.regs .rdi _ hrdi5]
    exact (hr4 .rbx rfl).trans hrbx3'
  have hr95' : reg st5.data .r9 = P := (show reg st5.data .r9 = _ from hm5'.regs .r9 _ hr95).trans hl0
  have hrcx5 : reg st5.data .rcx = BitVec.ofNat 64 rows.width :=
    (hr5 .rcx rfl).trans ((hr4 .rcx rfl).trans ((hr3 .rcx rfl).trans hrcx2))
  have hrsi5 : reg st5.data .rsi = BitVec.ofNat 64 (8 * rows.width) :=
    (hr5 .rsi rfl).trans ((hr4 .rsi rfl).trans hrsi3')
  have hrdx5 : reg st5.data .rdx = BitVec.ofNat 64 (stop rows k) :=
    (hr5 .rdx rfl).trans ((hr4 .rdx rfl).trans hrdx3')
  have hr85 : reg st5.data .r8 = BitVec.ofNat 64 (8 * rows.width - 8) := (hr5 .r8 rfl).trans hr84'
  have hr105 : reg st5.data .r10 = BitVec.ofNat 64 rows.width := (hr5 .r10 rfl).trans hr104'
  have hr115 : reg st5.data .r11 = -(BitVec.ofNat 64 (8 * (k + 1))) :=
    (hr5 .r11 rfl).trans ((hr4 .r11 rfl).trans ((hr3 .r11 rfl).trans ((hr2 .r11 rfl).trans
      ((hr1 .r11 rfl).trans hr11))))
  have hr145 : reg st5.data .r14 = BitVec.ofNat 64 rows.bytes.length :=
    (hr5 .r14 rfl).trans ((hr4 .r14 rfl).trans hr143')
  have hcnd5 := pc_cond hpc5 (b := decide (rows.width = 1)) (by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st4.data .r8) (reg st4.data .r8))
      (BitVec.ofNat 64 0) = _
    rw [hr84', and_self_ofNat, beq_ofNat (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega)
  by_cases hW1 : rows.width = 1
  · -- `b40`: the one word.
    simp only [hW1, decide_true, ↓reduceIte] at hcnd5
    refine exec_at (infix_of b40_in_code (by simp [b40]) hp) exit_b40 (wf0 g hc5.frame) nofun
      (hcnd5.trans (hp.label label_20_at)) (match_reg hc5.frame) fun st6 hm6 hpc6 => ?_
    obtain ⟨hok6, hr116⟩ := ok_b40
    obtain ⟨hc6, hd6, hr6⟩ := blkR g hc5 hm6 hok6
    refine tail41 hp fd (t := 0) (next_pc' b40_next hpc6) hc6 ((hr6 .rax rfl).trans hrax5')
      ((hr6 .rcx rfl).trans hrcx5) ((hr6 .rsi rfl).trans hrsi5) ((hr6 .r9 rfl).trans hr95')
      ((hr6 .rdx rfl).trans hrdx5) (by omega) ?_ (hm6.regs .r11 _ hr116)
      fun j hj ↦ absurd hj (by omega)
    rw [hr6 .rdi rfl, hrdi5', Nat.mul_zero, off_zero]
  · -- `b25`: the loop's start.
    simp only [hW1, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd5
    refine exec_at (infix_of b25_in_code (by simp [b25]) hp) exit_b25 (wf0 g hc5.frame) nofun
      (next_pc' b24_next hcnd5) (match_reg hc5.frame) fun st6 hm6 hpc6 => ?_
    obtain ⟨hok6, hrbx6, hr106, hr116, hr156⟩ := ok_b25
    obtain ⟨hc6, hd6, hr6⟩ := blkR g hc5 hm6 hok6
    simp only [PcOk] at hpc6
    have hr106' : reg st6.data .r10 = BitVec.ofNat 64 (evenW rows) := by
      rw [show reg st6.data .r10 = _ from hm6.regs .r10 _ hr106]
      show BinOp.apply .and .W64 (reg st5.data .r10) (BitVec.ofNat 64 18446744073709551614) = _
      rw [hr105]; exact even_and hW
    have hrbx6' : reg st6.data .rbx = off P (start rows k + 8) := by
      rw [show reg st6.data .rbx = _ from hm6.regs .rbx _ hrbx6]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64
        (BinOp.apply .mul .W64 (reg st5.data .r11) (reg st5.data .rcx))
        (BinOp.apply .add .W64 (reg st5.data .r9) (reg st5.data .r14))) = _
      rw [hr115, hrcx5, hr95', hr145, add64, add64, add64, mul64]
      exact rbx_start P hkk
    refine loop29 hp fd 0 (hpc6.trans (hp.label label_27_at))
      ⟨⟨hc6, (hr6 .rax rfl).trans hrax5', (hr6 .rcx rfl).trans hrcx5,
        (hr6 .rdx rfl).trans hrdx5, (hr6 .rsi rfl).trans hrsi5, (hr6 .rdi rfl).trans hrdi5',
        (hr6 .r8 rfl).trans hr85, (hr6 .r9 rfl).trans hr95', hr106', hrbx6'⟩,
        hm6.regs .r15 _ hr156, hm6.regs .r11 _ hr116,
        show 0 + 2 ≤ rows.width - rows.width % 2 by omega, rfl, fun j hj ↦ absurd hj (by omega)⟩

/-! ## The search -/

section
variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)
  (P : BitVec 64)

/-- What the search knows of the `Rows`. -/
structure Ctx : Prop where
  g : Geo a q rows m0
  hw : Rw q rows m0 P
  hn : rows.positions.size ≤ 223
  hW : rows.width ≤ 64
  hlen : rows.bytes.length = 8 * rows.width * rows.positions.size
  hB : NativeRustcVm.BytesAt m0.dmem P rows.bytes
  hIn : InArea a P rows.bytes.length
  hpos : NativeRustcVm.WordsAt m0.dmem q rows.positions.toList

/-- **The search's head** `b2`: positions below `j` not RSI. -/
structure Sc (j : Nat) (d : MachineData) : Prop where
  cm : Cm m0 d
  rdi : reg d .rdi = reg m0 .rdi
  rsi : reg d .rsi = reg m0 .rsi
  rdx : reg d .rdx = reg m0 .rdx
  rax : reg d .rax = BitVec.ofNat 64 0
  r8 : reg d .r8 = BitVec.ofNat 64 j
  r9 : reg d .r9 = q
  rcx : reg d .rcx = BitVec.ofNat 64 (8 * rows.positions.size)
  r11 : reg d .r11 = -(BitVec.ofNat 64 (8 * (j + 1)))
  hj : j < rows.positions.size
  hne : ∀ i (h : i < j), rows.positions[i] ≠ UInt64.ofBitVec (reg m0 .rsi)

end

omit [Host] in
theorem scanS_some : ∀ r ∈ allRegs, (scanS.reg r).isSome := by decide

/-- **The search**, from `b2` at `j`. -/
theorem scan2 (hp : Placed code c) (cx : Ctx a q rows m0 P) :
    ∀ (j : Nat) {st : MachineState}, st.pc = Host.addrOf (c + b2Offset) →
      Sc q rows m0 j st.data → Eventually (step1 Host.exe) (Goal rows m0) st := by
  intro j st hpc hS
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (c + b2Offset) ∧
    ∃ j, rows.positions.size - j = n ∧ Sc q rows m0 j st.data) (fun n st ⟨hpc, j, hjn, hS⟩ ↦ ?_)
    ⟨hpc, j, rfl, hS⟩
  have g := cx.g
  have hn := cx.hn
  have hj := hS.hj
  have hc := hS.cm
  have hnwq : (q.toNat + 1784 ≤ 2 ^ 64) := g.nwQ
  -- `b2`: position `j` against RSI.
  have hwj := keepB g hc g.nwQ (Apart.symm' g.apOQ) g.apQ (o := 8 * j)
    (by rw [length_wordBytes]; omega) (wordsAt_iff.mp cx.hpos j (by simp; omega))
  have hx : (off q (8 * j)).toNat = q.toNat + 8 * j := toNat_off (by omega)
  have hwf := wf1 g hc.frame (mapped_of_word hwj) (by unfold NativeRustcVm.NoWrap; omega)
    (by have := g.apQ; unfold NativeRustcVm.Apart at this ⊢; omega)
  have hm : Match (frameEnv m0 st.data 24 [(off q (8 * j), 8)]) scanS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (reg st.data .r9)
          (BinOp.apply .mul .W64 (reg st.data .r8) (BitVec.ofNat 64 8)) =
          off q (8 * j) + BitVec.ofInt 64 0
        rw [hS.r9, hS.r8, add64, mul64, add_mul8]
        exact (BitVec.add_zero _).symm, trivial⟩
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun hpc hm
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid1, hmem1, hk1⟩ := ok_b2
  obtain ⟨hc1, hd1, hr1⟩ := blk (rs := []) hc hwf hm hm1 hmid1 hmem1 scanS_some
    fun r hr _ ↦ hk1 r hr
  have hcnd := pc_cond hpc1
    (b := decide (rows.positions[j]'(by omega) = UInt64.ofBitVec (reg m0 .rsi))) (by
    show CmpOp.apply .eq .W64 (Env.load _ 1 0 8) (reg st.data .rsi) = _
    rw [load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hwj), hS.rsi]
    exact eq_u64 _ (UInt64.ofBitVec (reg m0 .rsi)))
  by_cases hfound : rows.positions[j]'(by omega) = UInt64.ofBitVec (reg m0 .rsi)
  · simp only [hfound, decide_true, ↓reduceIte] at hcnd
    have fd : Fd a q rows m0 P j := ⟨g, by omega, hn, cx.hW, cx.hlen, cx.hB, cx.hIn, by
      unfold RowsW.leaf
      rw [findIdx_some (by omega) hS.hne hfound]
      rfl⟩
    exact Eventually.mono (found6 hp fd cx.hw (hcnd.trans (hp.label label_7_at)) hc1
      ((hr1 .rdi rfl).trans hS.rdi) ((hr1 .rdx rfl).trans hS.rdx) ((hr1 .r8 rfl).trans hS.r8)
      ((hr1 .r11 rfl).trans hS.r11)) fun _ h ↦ Or.inl h
  · simp only [hfound, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    -- `b3`: the next position.
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 (wf0 g hc1.frame) nofun
      (next_pc' b2_next hcnd) (match_reg hc1.frame) fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hr82, hr112⟩ := ok_b3
    obtain ⟨hc2, hd2, hr2⟩ := blkR g hc1 hm2 hok2
    have hsum : BinOp.apply .add .W64 (reg st1.data .rcx) (reg st1.data .r11) =
        BitVec.ofNat 64 (8 * (rows.positions.size - (j + 1))) := by
      rw [hr1 .rcx rfl, hS.rcx, hr1 .r11 rfl, hS.r11, add64,
        show 8 * rows.positions.size = 8 * (rows.positions.size - (j + 1)) + 8 * (j + 1) by omega,
        BitVec.ofNat_add, add_neg_cancel_right]
    have hcnd2 := pc_cond hpc2 (b := decide (j + 1 < rows.positions.size)) (by
      show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
        (BinOp.apply .add .W64 (reg st1.data .rcx) (reg st1.data .r11)))
        (BitVec.ofNat 64 18446744073709551608)) = _
      rw [hsum]
      by_cases hl : j + 1 < rows.positions.size
      · simp only [hl, decide_true]
        rw [show (18446744073709551608 : Nat) = 2 ^ 64 - 8 from rfl,
          negAdd_ofNat (by omega) (by omega), beq_ofNat (by omega) (by omega)]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        omega
      · simp only [hl, decide_false,
          show 8 * (rows.positions.size - (j + 1)) = 0 by omega]
        rfl)
    have hne : ∀ i (h : i < j + 1), rows.positions[i] ≠ UInt64.ofBitVec (reg m0 .rsi) :=
      fun i hi ↦ by
        rcases Nat.lt_or_ge i j with h | h
        · exact hS.hne i h
        · obtain rfl : i = j := by omega
          exact hfound
    have hr : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rax, .r9, .rcx], reg st2.data r = reg st.data r :=
      fun r h ↦ (hr2 r (by revert r h; decide)).trans (hr1 r rfl)
    by_cases hlt : j + 1 < rows.positions.size
    · simp only [hlt, decide_true, ↓reduceIte] at hcnd2
      refine .done _ (Or.inr ⟨rows.positions.size - (j + 1), by omega,
        hcnd2.trans (hp.label label_4_at), j + 1, rfl,
        ⟨hc2, (hr .rdi (by simp)).trans hS.rdi, (hr .rsi (by simp)).trans hS.rsi,
          (hr .rdx (by simp)).trans hS.rdx, (hr .rax (by simp)).trans hS.rax, ?_,
          (hr .r9 (by simp)).trans hS.r9, (hr .rcx (by simp)).trans hS.rcx, ?_, hlt, hne⟩⟩)
      · rw [show reg st2.data .r8 = _ from hm2.regs .r8 _ hr82]
        show BinOp.apply .add .W64 (reg st1.data .r8) (BitVec.ofNat 64 1) = _
        rw [hr1 .r8 rfl, hS.r8, add_ofNat]
      · rw [show reg st2.data .r11 = _ from hm2.regs .r11 _ hr112]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (reg st1.data .r11) = _
        rw [hr1 .r11 rfl, hS.r11, add64,
          show BitVec.ofNat 64 18446744073709551608 = -(BitVec.ofNat 64 8) by decide,
          Nat.mul_add 8 (j + 1), BitVec.ofNat_add, Nat.mul_one]
        ring
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd2
      -- `b4`: no position is RSI.
      refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 (wf0 g hc2.frame) nofun
        (next_pc' b3_next hcnd2) (match_reg hc2.frame) fun st3 hm3 hpc3 => ?_
      obtain ⟨hc3, hd3, hr3⟩ := blkR g hc2 hm3 ok_b4
      simp only [PcOk] at hpc3
      have hnone : rows.leaf (UInt64.ofBitVec (reg m0 .rsi)) = none := by
        unfold RowsW.leaf
        rw [findIdx_none fun i hi ↦ hne i (by omega)]
        rfl
      refine Eventually.mono (fin45 hp g (hpc3.trans (hp.label label_40_at)) hc3 ?_ ?_)
        fun _ h ↦ Or.inl h
      · rw [hnone, hr3 .rax rfl, hr .rax (by simp), hS.rax]; rfl
      · rw [hnone]; intro ws h; cases h

/-! ## The entry -/

omit [Host] in
theorem entryS_some : ∀ r ∈ allRegs, (entryS.reg r).isSome := by decide

/-- **`Rows::leaf` meets its contract.** -/
theorem rowsLeaf_spec (hp : Placed code c) (a : NativeRustcVm.Region) (q : BitVec 64)
    (rows : RowsW) :
    Spec (Labels.label entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows) := by
  intro m0 h
  have g := geo h
  obtain ⟨P, -, hw0, hw8, hB, hIn⟩ := g.rows.bytes
  have hw : Rw q rows m0 P := ⟨by rw [off_zero]; exact hw0, hw8, g.rows.positions_ptr,
    g.rows.positions_len, g.rows.width⟩
  have hn : rows.positions.size ≤ 223 := by
    have := g.rows.positions.1; simpa [queryCap] using this
  have cx : Ctx a q rows m0 P := ⟨g, hw, hn, g.rows.width_le, g.rows.bytes_len, hB, hIn,
    g.rows.positions.2⟩
  have hmR := hw.mapped
  have hwf0 : (frameEnv m0 m0 24 [(reg m0 .rdi, 40)]).WF :=
    frame_wf ⟨frame_mapped g.stk le_rfl, frame_nw g⟩
      (fun y hy ↦ by rw [List.mem_singleton] at hy; subst hy; exact ⟨hmR, g.nwR⟩)
      (List.pairwise_pair.mpr (Apart.symm' g.apR))
  have hm0 : Match (frameEnv m0 m0 24 [(reg m0 .rdi, 40)]) entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr rfl rfl, trivial⟩ trivial trivial
      trivial
  have hl24 : (frameEnv m0 m0 24 [(reg m0 .rdi, 40)]).load 1 24 8 =
      BitVec.ofNat 64 rows.positions.size := load_ofMachine rfl hw.w24
  unfold entryLabel
  rw [hp.label entry_at]
  -- `b0`: no positions?
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun rfl hm0
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hkeeps, hmem1, hrcx1, hk1⟩ := ok_b0
  have hd1 : st1.data.dmem = m0.dmem := hm1.dmem_eq hwf0 hmem1
  have hr1 : ∀ r, r ≠ .rcx → reg st1.data r = reg m0 r := fun r hr ↦
    keep_reg hm0 hm1 (hk1 r (mem_allRegs r) hr) (entryS_some r (mem_allRegs r))
  have hsv1 : Saved m0 st1.data := Match.saved hm0 hm1 hwf0 rfl hkeeps
  have hf1 : Frame m0 24 [] 24 st1.data :=
    Frame.of_saved hsv1 (hr1 .rsp (by decide)) fun j _ ↦ by rw [hd1]
  have hrcx1' : reg st1.data .rcx = BitVec.ofNat 64 rows.positions.size :=
    (show reg st1.data .rcx = _ from hm1.regs .rcx _ hrcx1).trans hl24
  have hcnd := pc_cond hpc1 (b := decide (rows.positions.size = 0)) (by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (Env.load _ 1 24 8) (Env.load _ 1 24 8))
      (BitVec.ofNat 64 0) = _
    rw [hl24, and_self_ofNat, beq_ofNat (by omega) (by omega)])
  have hok1 : (frameEnv m0 st1.data 24 []).WF :=
    frame_wf ⟨Mapped.keeps (frame_mapped g.stk le_rfl) hf1.kept, frame_nw g⟩ (by simp)
      (List.pairwise_singleton _ _)
  by_cases h0 : rows.positions.size = 0
  · -- `b5`: `None`.
    simp only [h0, decide_true, ↓reduceIte] at hcnd
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hok1 nofun
      (hcnd.trans (hp.label label_1_at))
      (match_ofMachine ⟨rfl, trivial⟩ ⟨hf1.rsp_eval, trivial⟩ trivial trivial trivial)
      fun st2 hm2 hpc2 => ?_
    obtain ⟨hepi, hmem2, hrax2⟩ := ok_b5
    obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf1 hok1 hm2 hepi
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hok1 hmem2
    have hnone : rows.leaf (UInt64.ofBitVec (reg m0 .rsi)) = none := by
      unfold RowsW.leaf
      rw [findIdx_none fun i hi ↦ absurd hi (by omega)]
      rfl
    simp only [PcOk] at hpc2
    refine .done _ ⟨by rw [hpc2]; exact hf1.load_ret g.stk le_rfl, hrsp, ?_, ?_, ?_, hsv⟩
    · rw [show reg st2.data .rax = _ from hm2.regs .rax _ hrax2, hnone]; rfl
    · rw [hnone]; intro ws h; cases h
    · intro p _; rw [hd2, hd1]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    -- `b1`: the prologue.
    have hwf1 : (frameEnv m0 st1.data 24 [(reg m0 .rdi, 40)]).WF :=
      frame_wf ⟨Mapped.keeps (frame_mapped g.stk le_rfl) hf1.kept, frame_nw g⟩
        (fun y hy ↦ by
          rw [List.mem_singleton] at hy; subst hy
          exact ⟨Mapped.keeps hmR hf1.kept, g.nwR⟩)
        (List.pairwise_pair.mpr (Apart.symm' g.apR))
    have hm1' : Match (frameEnv m0 st1.data 24 [(reg m0 .rdi, 40)]) entryS st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf1.rsp_eval, known_ptr rfl (hr1 .rdi (by decide)),
        trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf1 nofun
      (next_pc' b0_next hcnd) hm1' fun st2 hm2 hpc2 => ?_
    obtain ⟨hpro, hws2, hrax2, hrcx2, hr82, hr92, hr112, hrdi2, hrsi2, hrdx2⟩ := ok_b1
    have hf2 : Frame m0 24 slots 0 st2.data :=
      Frame.of_prologue hf1 hwf1 hm2 hpro slots_le slots_cs
    have hs2 : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
        (NativeRustcVm.InRange (stackBelow m0 24) 24) :=
      sameOutside_low hwf1 hm2 (r := 0) rfl (by decide) hws2
    have hc2 : Cm m0 st2.data := ⟨hf2, fun p hp' ↦ by
      rw [hs2 p fun h ↦ hp' (Or.inr h), hd1]⟩
    simp only [PcOk] at hpc2
    refine scan2 hp cx 0 (next_pc' b1_next hpc2)
      ⟨hc2, ?_, ?_, ?_, hm2.regs .rax _ hrax2, hm2.regs .r8 _ hr82, ?_, ?_, ?_, by omega,
        fun i hi ↦ absurd hi (by omega)⟩
    · rw [show reg st2.data .rdi = _ from hm2.regs .rdi _ hrdi2]; exact eval_ptr rfl
    · exact (show reg st2.data .rsi = _ from hm2.regs .rsi _ hrsi2).trans (hr1 .rsi (by decide))
    · exact (show reg st2.data .rdx = _ from hm2.regs .rdx _ hrdx2).trans (hr1 .rdx (by decide))
    · rw [show reg st2.data .r9 = _ from hm2.regs .r9 _ hr92]
      exact load_ofMachine (o := 16) rfl (by rw [hd1]; exact hw.w16)
    · rw [show reg st2.data .rcx = _ from hm2.regs .rcx _ hrcx2]
      show BinOp.apply .shl .W64 (reg st1.data .rcx) (BitVec.ofNat 64 3) = _
      rw [hrcx1', shl3 (by omega)]
    · rw [show reg st2.data .r11 = _ from hm2.regs .r11 _ hr112]
      exact show BitVec.ofNat 64 18446744073709551608 = -(BitVec.ofNat 64 (8 * (0 + 1))) by
        decide

end

end NativeRustcVmX64.Sumcheck.RowsLeaf
