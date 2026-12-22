module

public import NativeRustcVmArm.Sumcheck.RowsLeaf.Base
public meta import NativeRustcVmArm.Sumcheck.RowsLeaf.Exec

/-!
# `Rows::leaf` on AArch64: the copy

Where position `k` is found (`Fd`, the row's bytes at `P`): the copy's state at `b23` (`Lp i`:
X0 = `1`, X1 the width, X8 = `i`, X9 the zeros, X10 = `8 row`, X11 = `8 i - 8 zeros`, X12 the row's
first byte, the output's first `i` words the leaf's). `b23` tests `i` against the zeros: a zero
(`b22`), else `b24` (never past the row) and the row's word (`b25`); each goes on at `i + 1` or
returns at the width (`fin11`). `loop23`: from `Lp 0`, the return.
-/

namespace NativeRustcVmArm.Sumcheck.RowsLeaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RowsLeaf NativeRustcVmArm.Transcript
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Transcript.RowsLeaf

@[expose] public section

variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)

/-- **Position `k` found**, the row's bytes at `P`. -/
structure Fd (P : BitVec 64) (k : Nat) : Prop where
  g : Geo a q rows m0
  hk : k < rows.positions.size
  hn : rows.positions.size ≤ 226
  hW : rows.zeros + rows.row ≤ 64
  hlen : rows.bytes.length = 8 * rows.row * rows.positions.size
  hB : NativeRustcVm.BytesAt m0.dmem P rows.bytes
  hIn : InArea a P rows.bytes.length
  anw : a.addr.toNat + a.size ≤ 2 ^ 64
  hleaf : rows.leaf m0.regs.X1 = some (rows.leafAt k)

/-- The copy's state at `b23`. -/
structure Lp (P : BitVec 64) (k i : Nat) (d : MachineData) : Prop where
  cm : Cm m0 d
  x0 : d.regs.X0.toBitVec = BitVec.ofNat 64 1
  x1 : d.regs.X1.toBitVec = BitVec.ofNat 64 (rows.zeros + rows.row)
  x2 : d.regs.X2 = m0.regs.X2
  x8 : d.regs.X8.toBitVec = BitVec.ofNat 64 i
  x9 : d.regs.X9.toBitVec = BitVec.ofNat 64 rows.zeros
  x10 : d.regs.X10.toBitVec = BitVec.ofNat 64 (8 * rows.row)
  x11 : d.regs.X11.toBitVec = BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * rows.zeros)
  x12 : d.regs.X12.toBitVec = off P (start rows k)
  lt : i < rows.zeros + rows.row
  out : Out rows m0 k i d

end

public section

variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)
variable {a q rows m0} {P : BitVec 64} {k : Nat}

theorem Fd.len_le (fd : Fd a q rows m0 P k) : rows.bytes.length ≤ 115712 := by
  rw [fd.hlen]
  have : rows.zeros + rows.row ≤ 64 := fd.hW
  calc 8 * rows.row * rows.positions.size ≤ 8 * 64 * 226 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) fd.hn
    _ = 115712 := rfl

/-- **The row's word `j`**: not wrapping, apart from the output, the proof's bytes' word. -/
theorem rowW (fd : Fd a q rows m0 P k) {d : MachineData} (hc : Cm m0 d) {j : Nat}
    (hj : j < rows.row) :
    NativeRustcVm.NoWrap (off P (start rows k + 8 * j)) 8 ∧
      NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (out m0) 512 ∧
      NativeRustcVm.WordAt d.dmem (off P (start rows k + 8 * j))
        (wordAt rows.bytes (start rows k + 8 * j)) := by
  have hkk := rowEnd_le fd.hk fd.hlen
  rw [Nat.add_mul] at hkk
  have hL : 0 < rows.bytes.length := by omega
  obtain ⟨hA1, hA2⟩ := fd.hIn hL
  have hle : start rows k + 8 * j + 8 ≤ rows.bytes.length := by
    show rows.bytes.length - (k + 1) * (8 * rows.row) + 8 * j + 8 ≤ _
    rw [Nat.add_mul]; omega
  have han := fd.anw
  have hx : (off P (start rows k + 8 * j)).toNat = P.toNat + (start rows k + 8 * j) :=
    toNat_off (by omega)
  have hnw : NativeRustcVm.NoWrap (off P (start rows k + 8 * j)) 8 := by
    unfold NativeRustcVm.NoWrap; omega
  have hap : NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (out m0) 512 := by
    have := fd.g.apOA
    unfold NativeRustcVm.Apart at this ⊢; omega
  exact ⟨hnw, hap, keepW fd.g hc hnw hap (wordAt_of_bytesAt fd.hB hle)⟩

/-- **The output's word `i`**: mapped, not wrapping. -/
theorem outW (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {i : Nat} (hi : i < 64) :
    NativeRustcVm.Mapped d.dmem (off (out m0) (8 * i)) 8 ∧
      NativeRustcVm.NoWrap (off (out m0) (8 * i)) 8 := by
  have hnw := g.nwO
  have hx : (off (out m0) (8 * i)).toNat = (out m0).toNat + 8 * i := toNat_off (by omega)
  exact ⟨mapped_off (Mapped.keeps g.mO hc.sv.2.2) (by omega), by unfold NativeRustcVm.NoWrap; omega⟩

/-- **The leaf** is the output's words. -/
theorem out_full {d : MachineData} (hO : Out rows m0 k (rows.zeros + rows.row) d) :
    NativeRustcVm.WordsAt d.dmem (out m0) (rows.leafAt k).toList :=
  wordsAt_iff.mpr fun j hj ↦ by
    rw [Array.length_toList, leafAt_size] at hj
    rw [Array.getElem_toList, leafAt_getElem]
    exact hO j hj

/-- An output word written keeps the earlier ones. -/
theorem Out.snoc {i : Nat} {d d' : MachineData} (h : Out rows m0 k i d)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (out m0) (8 * i)) 8))
    (hnw : (out m0).toNat + 8 * i + 8 ≤ 2 ^ 64)
    (hw : NativeRustcVm.WordAt d'.dmem (off (out m0) (8 * i)) (rows.leafWord k i)) :
    Out rows m0 k (i + 1) d' := by
  intro j hj
  rcases Nat.lt_or_ge j i with hlt | hge
  · refine NativeRustcVm.BytesAt.of_sameOutside (h j hlt) hs fun t ht hq ↦ ?_
    have ht' : t < 8 := by simpa [length_wordBytes] using ht
    rw [off_add, inRange_off_iff (by omega) (by omega)] at hq
    omega
  · obtain rfl : j = i := by omega
    exact hw

/-- `memExtend` of `i`, `i < 2^60`. -/
theorem outAddr_eval [Labels] {env : Env} {i : Nat} (hi : i < 64) (h2 : env.regs .X2 = out m0)
    (h8 : env.regs .X8 = BitVec.ofNat 64 i) :
    outAddr.eval env = off (out m0) (8 * i) + BitVec.ofInt 64 0 := by
  simp only [outAddr, Sym.eval, h2, h8, memExt3, add64, toNat_ofNat_lt (show i < 2 ^ 64 by omega)]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off, Nat.mul_comm]

variable [Host] {c : Nat}

/-- **The return** (`b11`): the leaf, its width. -/
theorem fin11 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b11Offset)) (hc : Cm m0 st.data)
    (h0 : st.data.regs.X0.toBitVec = BitVec.ofNat 64 1)
    (h1 : st.data.regs.X1.toBitVec = BitVec.ofNat 64 (rows.zeros + rows.row))
    (hO : Out rows m0 k (rows.zeros + rows.row) st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hwf : (Env.ofMachine st.data []).WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match (Env.ofMachine st.data []) regS st.data :=
    match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11r hwf hpc hm fun st1 hm1 hpc1 => ?_
  obtain ⟨hok, hmem, hkeep⟩ := after_eq run_b11r ▸ ok_b11
  obtain ⟨hc1, hd1⟩ := hc.step0 hwf hm hm1 hok rfl hmem
  have hk := keepRegs hm hm1 (by native_decide) hkeep
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  refine .done _ ⟨by simp only [PcOk] at hpc1; rw [hpc1]; simp only [retOf, hc1.x30], ?_, ?_,
    hc1.same, hc1.sv⟩
  · rw [fd.hleaf, show st1.data.regs.X0 = st.data.regs.X0 from hk .X0 (by simp)]
    exact UInt64.toBitVec_inj.mp (h0.trans rfl)
  · intro ws hws
    rw [fd.hleaf] at hws
    cases hws
    refine ⟨?_, by rw [hd1]; exact out_full hO⟩
    rw [leafAt_size, ← UInt64.toNat_toBitVec,
      show st1.data.regs.X1 = st.data.regs.X1 from hk .X1 (by simp), h1,
      toNat_ofNat_lt (by omega)]


omit [Host] in
/-- `X11 + 8`. -/
theorem x11_next (i z : Nat) :
    BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * z) + BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (8 * (i + 1)) - BitVec.ofNat 64 (8 * z) := by
  rw [show 8 * (i + 1) = 8 * i + 8 by ring, ← ofNat_add]; ring

/-- **One word of the copy**, from `b23`: on at `i + 1`, or the return. -/
theorem step23 (hp : Placed code c) (fd : Fd a q rows m0 P k) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b23Offset)) (h : Lp rows m0 P k i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal rows m0 st' ∨
      (st'.pc = Host.addrOf (c + b23Offset) ∧ i + 1 < rows.zeros + rows.row ∧
        Lp rows m0 P k (i + 1) st'.data)) st := by
  have g := fd.g
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  have hi := h.lt
  have hwf0 : (Env.ofMachine st.data []).WF := Env.wf_of trivial List.Pairwise.nil
  have hm0 : Match (Env.ofMachine st.data []) regS st.data :=
    match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (infix_of b23_in_code (by simp [b23]) hp) run_b23 hwf0 hpc hm0
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hok1, hmem1, hkeep1⟩ := after_eq run_b23 ▸ ok_b23
  obtain ⟨hc1, hd1⟩ := h.cm.step0 hwf0 hm0 hm1 hok1 rfl hmem1
  have hk1 := keepRegs hm0 hm1 (by native_decide) hkeep1
  have r1 : ∀ r ∈ [XReg.X0, .X1, .X2, .X8, .X9, .X10, .X11, .X12],
      st1.data.regs.getXReg r = st.data.regs.getXReg r := hk1
  have hO1 : Out rows m0 k i st1.data := fun j hj ↦ by rw [hd1]; exact h.out j hj
  have L1 : Lp rows m0 P k i st1.data :=
    ⟨hc1, by rw [show st1.data.regs.X0 = _ from r1 .X0 (by simp)]; exact h.x0,
      by rw [show st1.data.regs.X1 = _ from r1 .X1 (by simp)]; exact h.x1,
      (r1 .X2 (by simp)).trans h.x2,
      by rw [show st1.data.regs.X8 = _ from r1 .X8 (by simp)]; exact h.x8,
      by rw [show st1.data.regs.X9 = _ from r1 .X9 (by simp)]; exact h.x9,
      by rw [show st1.data.regs.X10 = _ from r1 .X10 (by simp)]; exact h.x10,
      by rw [show st1.data.regs.X11 = _ from r1 .X11 (by simp)]; exact h.x11,
      by rw [show st1.data.regs.X12 = _ from r1 .X12 (by simp)]; exact h.x12, hi, hO1⟩
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  rw [show (st.data.regs.getXReg .X8).toBitVec = _ from h.x8,
    show (st.data.regs.getXReg .X9).toBitVec = _ from h.x9,
    ofNat_ult (by omega) (by omega)] at hpc1
  have hout := outW g L1.cm (i := i) (by omega)
  -- The word's store and its continuation, the same for a zero and a row's word.
  have after : ∀ {st2 : MachineState}, Cm m0 st2.data →
      NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
        (NativeRustcVm.InRange (off (out m0) (8 * i)) 8) →
      NativeRustcVm.WordAt st2.data.dmem (off (out m0) (8 * i)) (rows.leafWord k i) →
      (∀ r ∈ [XReg.X0, .X1, .X2, .X9, .X10, .X12], st2.data.regs.getXReg r = st1.data.regs.getXReg r) →
      st2.data.regs.X8.toBitVec = BitVec.ofNat 64 (i + 1) →
      st2.data.regs.X11.toBitVec = BitVec.ofNat 64 (8 * (i + 1)) - BitVec.ofNat 64 (8 * rows.zeros) →
      (i + 1 < rows.zeros + rows.row → st2.pc = Host.addrOf (c + b23Offset)) →
      (i + 1 = rows.zeros + rows.row → st2.pc = Host.addrOf (c + b11Offset)) →
      Eventually (step1 Host.exe) (fun st' ↦ Goal rows m0 st' ∨
        (st'.pc = Host.addrOf (c + b23Offset) ∧ i + 1 < rows.zeros + rows.row ∧
          Lp rows m0 P k (i + 1) st'.data)) st2 := by
    intro st2 hc2 hs2 hw2 hk2 h8 h11 hgo hend
    have hO2 : Out rows m0 k (i + 1) st2.data :=
      Out.snoc hO1 hs2 (by have := g.nwO; omega) hw2
    have hx0 : st2.data.regs.X0.toBitVec = BitVec.ofNat 64 1 := by
      rw [show st2.data.regs.X0 = _ from hk2 .X0 (by simp)]; exact L1.x0
    have hx1 : st2.data.regs.X1.toBitVec = BitVec.ofNat 64 (rows.zeros + rows.row) := by
      rw [show st2.data.regs.X1 = _ from hk2 .X1 (by simp)]; exact L1.x1
    by_cases hlast : i + 1 = rows.zeros + rows.row
    · exact Eventually.mono (fin11 hp fd (hend hlast) hc2 hx0 hx1 (hlast ▸ hO2))
        fun _ h ↦ Or.inl h
    · exact .done _ (Or.inr ⟨hgo (by omega), by omega,
        ⟨hc2, hx0, hx1, (hk2 .X2 (by simp)).trans L1.x2, h8,
          by rw [show st2.data.regs.X9 = _ from hk2 .X9 (by simp)]; exact L1.x9,
          by rw [show st2.data.regs.X10 = _ from hk2 .X10 (by simp)]; exact L1.x10, h11,
          by rw [show st2.data.regs.X12 = _ from hk2 .X12 (by simp)]; exact L1.x12,
          by omega, hO2⟩⟩)
  by_cases hz : i < rows.zeros
  · -- `b22`: a zero.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hwf : (Env.ofMachine st1.data [(off (out m0) (8 * i), 8)]).WF :=
      Env.wf_of ⟨hout, trivial⟩ (List.pairwise_singleton _ _)
    have hA : outAddr.eval (Env.ofMachine st1.data [(off (out m0) (8 * i), 8)]) =
        off (out m0) (8 * i) + BitVec.ofInt 64 0 :=
      outAddr_eval (i := i) (by omega) (by show st1.data.regs.X2.toBitVec = _; rw [L1.x2]) L1.x8
    have hm : Match (Env.ofMachine st1.data [(off (out m0) (8 * i), 8)]) zeroS st1.data :=
      match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨hA, trivial⟩
    refine exec_at (infix_of b22_in_code (by simp [b22]) hp) run_b22 hwf
      (hpc1.trans (hp.label (j := b22Offset) label_20_at)) hm fun st2 hm2 hpc2 => ?_
    obtain ⟨hok, hW0, hws, hx11, hx8, hkeep⟩ := after_eq run_b22 ▸ ok_b22
    have hs2 : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
        (NativeRustcVm.InRange (off (out m0) (8 * i)) 8) :=
      sameOutside_region hwf hm2 rfl (fun w hw ↦ ⟨(hws w hw).1, by omega, (hws w hw).2⟩)
    have hc2 : Cm m0 st2.data := L1.cm.step hwf hm hm2 hok rfl fun p hp ↦ by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hp
      obtain ⟨hr, hle⟩ := hws w hw
      rw [hr] at hb; cases hb
      rw [inRange_iff' (by have := g.nwO; unfold NativeRustcVm.NoWrap; omega)]
      have hx : (off (out m0) (8 * i)).toNat = (out m0).toNat + 8 * i := toNat_off (by
        have := g.nwO; omega)
      rw [hx] at h1 h2
      have := g.nwO
      omega
    have hk2 := keepRegs hm hm2 (by native_decide) hkeep
    have hw2 : NativeRustcVm.WordAt st2.data.dmem (off (out m0) (8 * i)) (rows.leafWord k i) := by
      have := Match.wordAt_write hm2 (r := 0) (o := 0) rfl (by omega) hW0
      rw [leafWord_zero hz]
      rw [BitVec.add_zero] at this
      exact this
    have e11 : (st1.data.regs.getXReg .X11).toBitVec + BitVec.ofNat 64 8 =
        BitVec.ofNat 64 (8 * (i + 1)) - BitVec.ofNat 64 (8 * rows.zeros) := by
      rw [show (st1.data.regs.getXReg .X11).toBitVec = _ from L1.x11, x11_next]
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs, add64] at hpc2
    rw [e11, show (st1.data.regs.getXReg .X10).toBitVec = _ from L1.x10, ← x11_next,
      sub_add8_beq (by omega) (by omega)] at hpc2
    have h8 : st2.data.regs.X8.toBitVec = BitVec.ofNat 64 (i + 1) := by
      rw [show st2.data.regs.X8.toBitVec = _ from hm2.regs .X8 _ hx8]
      simp only [Sym.eval, Env.ofMachine_regs, add64]
      rw [show (st1.data.regs.getXReg .X8).toBitVec = _ from L1.x8, ofNat_add]
    have h11 : st2.data.regs.X11.toBitVec =
        BitVec.ofNat 64 (8 * (i + 1)) - BitVec.ofNat 64 (8 * rows.zeros) := by
      rw [show st2.data.regs.X11.toBitVec = _ from hm2.regs .X11 _ hx11]
      simp only [Sym.eval, Env.ofMachine_regs, add64]
      exact e11
    refine after hc2 hs2 hw2 (fun r hr ↦ hk2 r hr) h8 h11 (fun hl ↦ ?_) (fun hl ↦ ?_)
    · rw [hpc2, ite_eq_right_of_eq_false _ _ (by simp; omega)]
      rw [Nat.add_assoc, b22_next]
    · rw [hpc2, ite_eq_left_of_eq_true _ _ (by simp; omega)]
      exact hp.label (j := b11Offset) label_10_at
  · -- `b24`, then `b25`: the row's word.
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hz' : rows.zeros ≤ i := by omega
    have hr : i - rows.zeros < rows.row := by omega
    have e11 : BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 (8 * rows.zeros) =
        BitVec.ofNat 64 (8 * (i - rows.zeros)) := by
      rw [ofNat_sub (by omega) (by omega)]; congr 1; omega
    have hwf1 : (Env.ofMachine st1.data []).WF := Env.wf_of trivial List.Pairwise.nil
    have hm1' : Match (Env.ofMachine st1.data []) regS st1.data :=
      match_ofMachine trivial rfl trivial trivial trivial trivial
    refine exec_at (infix_of b24_in_code (by simp [b24]) hp) run_b24 hwf1
      (hpc1.trans (by rw [Nat.add_assoc, b23_next])) hm1' fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hmem2, hkeep2⟩ := after_eq run_b24 ▸ ok_b24
    obtain ⟨hc2, hd2⟩ := L1.cm.step0 hwf1 hm1' hm2 hok2 rfl hmem2
    have hk2 := keepRegs hm1' hm2 (by native_decide) hkeep2
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc2
    rw [show (st1.data.regs.getXReg .X10).toBitVec = _ from L1.x10,
      show (st1.data.regs.getXReg .X11).toBitVec = _ from L1.x11, e11,
      ofNat_ult (by omega) (by omega), ofNat_beq (by omega) (by omega)] at hpc2
    simp only [show ¬ 8 * rows.row < 8 * (i - rows.zeros) by omega,
      show ¬ 8 * rows.row = 8 * (i - rows.zeros) by omega, decide_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte] at hpc2
    -- `b25`.
    obtain ⟨hsnw, hsap, hsw⟩ := rowW fd hc2 (j := i - rows.zeros) hr
    have hout2 := outW g hc2 (i := i) (by omega)
    set src := off P (start rows k + 8 * (i - rows.zeros)) with hsrc
    set dst := off (out m0) (8 * i) with hdst
    have hdn : dst.toNat = (out m0).toNat + 8 * i := toNat_off (by have := g.nwO; omega)
    have hwf : (Env.ofMachine st2.data [(src, 8), (dst, 8)]).WF :=
      Env.wf_of ⟨⟨mapped_of_word hsw, hsnw⟩, hout2, trivial⟩
        (List.pairwise_pair.mpr (by
          have := hsap; unfold NativeRustcVm.Apart at this
          show src.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 8 ≤ src.toNat
          rw [hdn]; omega))
    have r2 : ∀ r ∈ [XReg.X0, .X1, .X2, .X8, .X9, .X10, .X11, .X12],
        st2.data.regs.getXReg r = st1.data.regs.getXReg r := hk2
    have hA : outAddr.eval (Env.ofMachine st2.data [(src, 8), (dst, 8)]) = dst + BitVec.ofInt 64 0 :=
      outAddr_eval (i := i) (by omega)
        (by
          show (st2.data.regs.getXReg .X2).toBitVec = _
          rw [r2 .X2 (by simp)]; show st1.data.regs.X2.toBitVec = _; rw [L1.x2])
        (by
          show (st2.data.regs.getXReg .X8).toBitVec = _
          rw [r2 .X8 (by simp)]; exact L1.x8)
    have hS : srcAddr.eval (Env.ofMachine st2.data [(src, 8), (dst, 8)]) = src + BitVec.ofInt 64 0 := by
      simp only [srcAddr, Sym.eval, Env.ofMachine_regs, add64]
      rw [show st2.data.regs.getXReg .X12 = _ from r2 .X12 (by simp),
        show st2.data.regs.getXReg .X11 = _ from r2 .X11 (by simp),
        show (st1.data.regs.getXReg .X12).toBitVec = _ from L1.x12,
        show (st1.data.regs.getXReg .X11).toBitVec = _ from L1.x11, e11, hsrc,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off, off]
      rw [← ofNat_add, BitVec.add_assoc]
    have hm : Match (Env.ofMachine st2.data [(src, 8), (dst, 8)]) copyS st2.data :=
      match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl trivial trivial trivial
        ⟨hS, hA, trivial⟩
    refine exec_at (infix_of b25_in_code (by simp [b25]) hp) run_b25 hwf
      (hpc2.trans (by rw [Nat.add_assoc, b24_next])) hm fun st3 hm3 hpc3 => ?_
    obtain ⟨hok, hW0, hws, hx11, hx8, hkeep⟩ := after_eq run_b25 ▸ ok_b25
    have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem
        (NativeRustcVm.InRange dst 8) :=
      sameOutside_region hwf hm3 (r := 1) rfl (fun w hw ↦ ⟨(hws w hw).1, by omega, (hws w hw).2⟩)
    have hc3 : Cm m0 st3.data := hc2.step hwf hm hm3 hok rfl fun p hp ↦ by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hp
      obtain ⟨hr, hle⟩ := hws w hw
      rw [hr] at hb; cases hb
      rw [inRange_iff' (by have := g.nwO; unfold NativeRustcVm.NoWrap; omega)]
      rw [hdn] at h1 h2
      have := g.nwO
      omega
    have hk3 := keepRegs hm hm3 (by native_decide) hkeep
    have hw3 : NativeRustcVm.WordAt st3.data.dmem dst (rows.leafWord k i) := by
      have := Match.wordAt_write hm3 (r := 1) (o := 0) rfl (by omega) hW0
      rw [le8_ofMachine (r := 0) (o := 0) rfl (by rw [off_zero]; exact hsw),
        UInt64.ofBitVec_toBitVec, show dst + BitVec.ofNat 64 0 = dst from BitVec.add_zero _] at this
      rw [leafWord_row fd.hk fd.hlen hz' hi]
      exact this
    have r3 : ∀ r ∈ [XReg.X0, .X1, .X2, .X9, .X10, .X12],
        st3.data.regs.getXReg r = st1.data.regs.getXReg r := fun r hr ↦
      (hk3 r hr).trans (r2 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h | h | h <;> simp [h]))
    have hO3 : Out rows m0 k (i + 1) st3.data :=
      Out.snoc hO1 (fun p hp ↦ (hs3 p hp).trans (by rw [hd2])) (by have := g.nwO; omega) hw3
    have e8 : st3.data.regs.X8.toBitVec = BitVec.ofNat 64 (i + 1) := by
      rw [show st3.data.regs.X8.toBitVec = _ from hm3.regs .X8 _ hx8]
      simp only [Sym.eval, Env.ofMachine_regs, add64]
      rw [show st2.data.regs.getXReg .X8 = _ from r2 .X8 (by simp),
        show (st1.data.regs.getXReg .X8).toBitVec = _ from L1.x8, ofNat_add]
    have e11' : (st2.data.regs.getXReg .X11).toBitVec + BitVec.ofNat 64 8 =
        BitVec.ofNat 64 (8 * (i + 1)) - BitVec.ofNat 64 (8 * rows.zeros) := by
      rw [show st2.data.regs.getXReg .X11 = _ from r2 .X11 (by simp),
        show (st1.data.regs.getXReg .X11).toBitVec = _ from L1.x11, x11_next]
    have e11 : st3.data.regs.X11.toBitVec =
        BitVec.ofNat 64 (8 * (i + 1)) - BitVec.ofNat 64 (8 * rows.zeros) := by
      rw [show st3.data.regs.X11.toBitVec = _ from hm3.regs .X11 _ hx11]
      simp only [Sym.eval, Env.ofMachine_regs, add64]
      exact e11'
    have hx0 : st3.data.regs.X0.toBitVec = BitVec.ofNat 64 1 := by
      rw [show st3.data.regs.X0 = _ from r3 .X0 (by simp)]; exact L1.x0
    have hx1 : st3.data.regs.X1.toBitVec = BitVec.ofNat 64 (rows.zeros + rows.row) := by
      rw [show st3.data.regs.X1 = _ from r3 .X1 (by simp)]; exact L1.x1
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs, add64] at hpc3
    rw [e11', show st2.data.regs.getXReg .X10 = _ from r2 .X10 (by simp),
      show (st1.data.regs.getXReg .X10).toBitVec = _ from L1.x10, ← x11_next,
      sub_add8_beq (by omega) (by omega)] at hpc3
    by_cases hlast : i + 1 = rows.zeros + rows.row
    · simp only [show 8 * i + 8 = 8 * rows.row + 8 * rows.zeros by omega, decide_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
      have hwf4 : (Env.ofMachine st3.data []).WF := Env.wf_of trivial List.Pairwise.nil
      have hm4 : Match (Env.ofMachine st3.data []) regS st3.data :=
        match_ofMachine trivial rfl trivial trivial trivial trivial
      refine exec_at (infix_of b26_in_code (by simp [b26]) hp) run_b26 hwf4
        (hpc3.trans (by rw [Nat.add_assoc, b25_next])) hm4 fun st4 hm5 hpc4 => ?_
      obtain ⟨hok4, hmem4, hkeep4⟩ := after_eq run_b26 ▸ ok_b26
      obtain ⟨hc4, hd4⟩ := hc3.step0 hwf4 hm4 hm5 hok4 rfl hmem4
      have hk4 := keepRegs hm4 hm5 (by native_decide) hkeep4
      simp only [PcOk] at hpc4
      refine Eventually.mono (fin11 hp fd (hpc4.trans (hp.label (j := b11Offset) label_10_at)) hc4
        (by rw [show st4.data.regs.X0 = _ from hk4 .X0 (by simp)]; exact hx0)
        (by rw [show st4.data.regs.X1 = _ from hk4 .X1 (by simp)]; exact hx1)
        (fun j hj ↦ by rw [hd4]; exact hO3 j (by omega))) fun _ h ↦ Or.inl h
    · simp only [show ¬ 8 * i + 8 = 8 * rows.row + 8 * rows.zeros by omega, decide_false,
        Bool.not_false, ↓reduceIte] at hpc3
      exact .done _ (Or.inr ⟨hpc3.trans (hp.label (j := b23Offset) label_21_at), by omega,
        ⟨hc3, hx0, hx1,
          (r3 .X2 (by simp)).trans L1.x2, e8,
          by rw [show st3.data.regs.X9 = _ from r3 .X9 (by simp)]; exact L1.x9,
          by rw [show st3.data.regs.X10 = _ from r3 .X10 (by simp)]; exact L1.x10, e11,
          by rw [show st3.data.regs.X12 = _ from r3 .X12 (by simp)]; exact L1.x12,
          by omega, hO3⟩⟩)

/-- **The copy**: from `Lp 0` at `b23`, the return. -/
theorem loop23 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b23Offset)) (h : Lp rows m0 P k 0 st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  refine loop (I := fun n st ↦ ∃ i, n = rows.zeros + rows.row - i ∧
      st.pc = Host.addrOf (c + b23Offset) ∧ Lp rows m0 P k i st.data)
    (fun n st ⟨i, hn, hpc, hI⟩ ↦ Eventually.mono (step23 hp fd hpc hI) fun st' h' ↦ ?_)
    ⟨0, rfl, hpc, h⟩
  rcases h' with h' | ⟨hpc', hlt, hI'⟩
  · exact Or.inl h'
  · exact Or.inr ⟨_, by have := hI.lt; omega, i + 1, rfl, hpc', hI'⟩
