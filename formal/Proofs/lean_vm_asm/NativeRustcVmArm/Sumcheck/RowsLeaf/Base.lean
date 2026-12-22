module

public import NativeRustcVmArm.Sumcheck.RowsLeaf.Exec
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVmArm.Transcript.Arith
public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVmArm.Sumcheck.Common
public import NativeRustcVm.Transcript.RowsLeaf
public import NativeRustcVm.Transcript.Bytes
public import NativeRustcVm.MemLemmas

/-!
# `Rows::leaf` on AArch64: what its blocks keep

The precondition as numbers (`Geo`); the `Rows`' words, the positions and the row's bytes (`Fd`).
What every state keeps (`Cm`): SP, the callee-saved registers and X30, every byte outside the
output. A block keeps it when it writes only the output (`Cm.step`); the words it reads, apart
from the output, are the entry's (`keepW`). The output's first `i` words, the leaf's (`Out`).
The registers' arithmetic (`lsl3`, `memExt3`, `ofNat_*`).
-/

namespace NativeRustcVmArm.Sumcheck.RowsLeaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Transcript.RowsLeaf

@[expose] public section

variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)

/-- The output: X2. -/
abbrev out : BitVec 64 := m0.regs.X2.toBitVec
/-- The `Rows`: X0. -/
abbrev rp : BitVec 64 := m0.regs.X0.toBitVec

/-- What every state keeps. -/
structure Cm (d : MachineData) : Prop where
  sv : Saved m0 d
  x30 : d.regs.X30 = m0.regs.X30
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (out m0) 512)

/-- The precondition, as numbers. -/
structure Geo : Prop where
  ra : RowsAt m0.dmem (rp m0) a q rows
  nwR : (rp m0).toNat + 48 ≤ 2 ^ 64
  nwQ : q.toNat + 1808 ≤ 2 ^ 64
  anw : a.addr.toNat + a.size ≤ 2 ^ 64
  mO : NativeRustcVm.Mapped m0.dmem (out m0) 512
  nwO : (out m0).toNat + 512 ≤ 2 ^ 64
  apOR : NativeRustcVm.Apart (out m0) 512 (rp m0) 48
  apOA : NativeRustcVm.Apart (out m0) 512 a.addr a.size
  apOQ : NativeRustcVm.Apart (out m0) 512 q 1808

/-- The goal: the return, the postcondition. -/
abbrev Goal [Host] (st : MachineState) : Prop := st.pc = retOf m0 ∧ RowsLeafPost rows m0 st.data

/-- The output's first `i` words: leaf `k`'s. -/
def Out (k i : Nat) (d : MachineData) : Prop :=
  ∀ j < i, NativeRustcVm.WordAt d.dmem (off (out m0) (8 * j)) (rows.leafWord k j)

/-- The `k`-th row's first byte. -/
abbrev start (k : Nat) : Nat := rows.bytes.length - (k + 1) * (8 * rows.row)

end

public section

variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)
variable {a q rows m0}

theorem geo [Kraken.Labels] (h : RowsLeafPre a q rows m0) : Geo a q rows m0 :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem Cm.entry : Cm m0 m0 := ⟨Saved.refl m0, rfl, fun _ _ ↦ rfl⟩

/-- A word apart from the output is the entry's. -/
theorem keepW (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {x : BitVec 64} {w : UInt64}
    (hnw : NativeRustcVm.NoWrap x 8) (hap : NativeRustcVm.Apart x 8 (out m0) 512)
    (h : NativeRustcVm.WordAt m0.dmem x w) : NativeRustcVm.WordAt d.dmem x w :=
  NativeRustcVm.BytesAt.of_sameOutside_apart h hc.same hap hnw g.nwO

theorem mapped_of_word {d : Mem 64} {x : BitVec 64} {w : UInt64}
    (h : NativeRustcVm.WordAt d x w) : NativeRustcVm.Mapped d x 8 := fun i hi ↦ by
  rw [h i (by rw [length_wordBytes]; exact hi)]
  rfl

/-- A word of the `Rows`, at `o`, kept. -/
theorem rowsW (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {o : Nat} {w : UInt64}
    (ho : o + 8 ≤ 48) (h : NativeRustcVm.WordAt m0.dmem (off (rp m0) o) w) :
    NativeRustcVm.WordAt d.dmem (off (rp m0) o) w := by
  have hnw := g.nwR
  have hx : (off (rp m0) o).toNat = (rp m0).toNat + o := toNat_off (by omega)
  refine keepW g hc (by unfold NativeRustcVm.NoWrap; omega) ?_ h
  have := g.apOR
  unfold NativeRustcVm.Apart at this ⊢; omega

/-- The `Rows`' 48 bytes, mapped. -/
theorem rows_mapped (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) :
    NativeRustcVm.Mapped d.dmem (rp m0) 48 := by
  obtain ⟨P, -, h0, h8, -, -⟩ := g.ra.bytes
  have hw : ∀ j < 6, ∃ w, NativeRustcVm.WordAt m0.dmem (off (rp m0) (8 * j)) w := by
    intro j hj
    interval_cases j
    · exact ⟨_, by rw [Nat.mul_zero, off_zero]; exact h0⟩
    · exact ⟨_, h8⟩
    · exact ⟨_, g.ra.positions_ptr⟩
    · exact ⟨_, g.ra.positions_len⟩
    · exact ⟨_, g.ra.row⟩
    · exact ⟨_, g.ra.zeros⟩
  intro i hi
  obtain ⟨w, hw⟩ := hw (i / 8) (by omega)
  have := mapped_of_word (rowsW g hc (by omega) hw) (i % 8) (by omega)
  rwa [off_add, show 8 * (i / 8) + i % 8 = i by omega] at this

section
variable [Kraken.Labels]

/-- **A block** writing only the output keeps `Cm`. -/
theorem Cm.step {d : MachineData} (hc : Cm m0 d) {rs : List (BitVec 64 × Nat)} {S S' : SState} {d' : MachineData}
    (hwf : (Env.ofMachine d rs).WF) (hm : Match (Env.ofMachine d rs) S d)
    (hm' : Match (Env.ofMachine d rs) S' d') (hok : Ok S S')
    (h30 : S.reg .X30 = some (.reg .X30))
    (hW : ∀ p, Written (Env.ofMachine d rs) S' p → NativeRustcVm.InRange (out m0) 512 p) :
    Cm m0 d' := by
  have hs := Match.saved hm hm' hwf rfl hok.1
  refine ⟨⟨fun r hr ↦ (hs.1 r hr).trans (hc.sv.1 r hr), hs.2.1.trans hc.sv.2.1,
    fun p hp ↦ hs.2.2 p (hc.sv.2.2 p hp)⟩,
    (Match.reg_eq hm hm' h30 hok.2).trans hc.x30, fun p hp ↦ ?_⟩
  rw [hm'.get?_mem0 hwf fun hw ↦ hp (hW p hw)]
  exact hc.same p hp

/-- A block writing nothing keeps `Cm`, and memory. -/
theorem Cm.step0 {d : MachineData} (hc : Cm m0 d) {rs : List (BitVec 64 × Nat)} {S S' : SState} {d' : MachineData}
    (hwf : (Env.ofMachine d rs).WF) (hm : Match (Env.ofMachine d rs) S d)
    (hm' : Match (Env.ofMachine d rs) S' d') (hok : Ok S S')
    (h30 : S.reg .X30 = some (.reg .X30)) (hmem : S'.mem = []) :
    Cm m0 d' ∧ d'.dmem = d.dmem := by
  refine ⟨hc.step hwf hm hm' hok h30 fun _ hw' ↦ ?_, hm'.dmem_eq hwf hmem⟩
  obtain ⟨w, hw, -⟩ := hw'
  rw [hmem] at hw
  cases hw

/-- Registers kept by a block. -/
theorem keepRegs {env : Env} {S S' : SState} {d d' : MachineData} (hm : Match env S d)
    (hm' : Match env S' d') {rs : List XReg} (hS : Keep S rs) (hS' : Keep S' rs) :
    ∀ r ∈ rs, d'.regs.getXReg r = d.regs.getXReg r :=
  fun r hr ↦ Match.reg_eq hm hm' (hS r hr) (hS' r hr)

end

end

/-! ## Arithmetic -/

public section

theorem lsl3 (x : BitVec 64) : UnOp.apply (.ubfm 61 60) .W64 x = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64]
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, toNat_take', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem memExt3 (v : BitVec 64) :
    UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64 v = BitVec.ofNat 64 (v.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [UnOp.apply, BitVec.apply_mem_extend, BitVec.unsigned, BitVec.toNat_ofInt,
    Int.shiftLeft_eq]
  omega

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply]
theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply]
theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ofNat_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem ofNat_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

theorem ofNat_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt ha, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_ofNat_lt ha,
    toNat_ofNat_lt hb]

theorem ofNat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, toNat_ofNat_lt ha, toNat_ofNat_lt hb]

theorem toBitVec_toUInt64 (n : Nat) : n.toUInt64.toBitVec = BitVec.ofNat 64 n := rfl

/-- `ofNat x - ofNat y + 8 = ofNat c` as numbers. -/
theorem sub_add8_beq {x y c : Nat} (hx : x + 8 < 2 ^ 64) (hc : c + y < 2 ^ 64) :
    (BitVec.ofNat 64 c == BitVec.ofNat 64 x - BitVec.ofNat 64 y + BitVec.ofNat 64 8) =
      decide (x + 8 = c + y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have h' : BitVec.ofNat 64 c + BitVec.ofNat 64 y = BitVec.ofNat 64 x + BitVec.ofNat 64 8 := by
      rw [h]; ring
    rw [ofNat_add, ofNat_add] at h'
    have := congrArg BitVec.toNat h'
    rw [toNat_ofNat_lt hc, toNat_ofNat_lt hx] at this
    omega
  · intro h
    have h' : BitVec.ofNat 64 x + BitVec.ofNat 64 8 = BitVec.ofNat 64 c + BitVec.ofNat 64 y := by
      rw [ofNat_add, ofNat_add, h]
    rw [show BitVec.ofNat 64 x - BitVec.ofNat 64 y + BitVec.ofNat 64 8 =
      (BitVec.ofNat 64 x + BitVec.ofNat 64 8) - BitVec.ofNat 64 y by ring, h']
    ring

end

end NativeRustcVmArm.Sumcheck.RowsLeaf
