module

public import NativeRustcVmArm.Sumcheck.RowsLeaf.Base

/-!
# `Rows::leaf` on AArch64: the copy

Where position `k` is found (`Fd`, the leaf's bytes at `P`): the copy's state at `b23` (`Lp i`:
X0 = `1`, X1 the width, X8 = `8 i`, X9 = `8 width`, X10 the leaf's first byte, the output's first
`i` words the leaf's). `b23` goes on to `b22`, which copies word `i`, then back at `i + 1` or
returns at the width (`fin11`). `loop23`: from `Lp 0`, the return.
-/

namespace NativeRustcVmArm.Sumcheck.RowsLeaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RowsLeaf NativeRustcVmArm.Transcript
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Transcript.RowsLeaf

@[expose] public section

variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)

/-- **Position `k` found**, the leaf's bytes at `P`. -/
structure Fd (P : BitVec 64) (k : Nat) : Prop where
  g : Geo a q rows m0
  hk : k < rows.positions.size
  hn : rows.positions.size ≤ 223
  hW : rows.width ≤ 64
  hlen : rows.bytes.length = 8 * rows.width * rows.positions.size
  hB : NativeRustcVm.BytesAt m0.dmem P rows.bytes
  hIn : InArea a P rows.bytes.length
  anw : a.addr.toNat + a.size ≤ 2 ^ 64
  hleaf : rows.leaf m0.regs.X1 = some (rows.leafAt k)

/-- The copy's state at `b23`. -/
structure Lp (P : BitVec 64) (k i : Nat) (d : MachineData) : Prop where
  cm : Cm m0 d
  x0 : d.regs.X0.toBitVec = BitVec.ofNat 64 1
  x1 : d.regs.X1.toBitVec = BitVec.ofNat 64 rows.width
  x2 : d.regs.X2 = m0.regs.X2
  x8 : d.regs.X8.toBitVec = BitVec.ofNat 64 (8 * i)
  x9 : d.regs.X9.toBitVec = BitVec.ofNat 64 (8 * rows.width)
  x10 : d.regs.X10.toBitVec = off P (start rows k)
  lt : i < rows.width
  out : Out rows m0 k i d

end

public section

variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)
variable {a q rows m0} {P : BitVec 64} {k : Nat}

theorem Fd.len_le (fd : Fd a q rows m0 P k) : rows.bytes.length ≤ 114176 := by
  rw [fd.hlen]
  have : rows.width ≤ 64 := fd.hW
  calc 8 * rows.width * rows.positions.size ≤ 8 * 64 * 223 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) fd.hn
    _ = 114176 := rfl

/-- **The leaf's word `j`**: not wrapping, apart from the output, the proof's bytes' word. -/
theorem rowW (fd : Fd a q rows m0 P k) {d : MachineData} (hc : Cm m0 d) {j : Nat}
    (hj : j < rows.width) :
    NativeRustcVm.NoWrap (off P (start rows k + 8 * j)) 8 ∧
      NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (out m0) 512 ∧
      NativeRustcVm.WordAt d.dmem (off P (start rows k + 8 * j))
        (wordAt rows.bytes (start rows k + 8 * j)) := by
  have hkk := rowEnd_le fd.hk fd.hlen
  rw [Nat.add_mul] at hkk
  have hL : 0 < rows.bytes.length := by omega
  obtain ⟨hA1, hA2⟩ := fd.hIn hL
  have hle : start rows k + 8 * j + 8 ≤ rows.bytes.length := by
    show rows.bytes.length - (k + 1) * (8 * rows.width) + 8 * j + 8 ≤ _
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
theorem out_full {d : MachineData} (hO : Out rows m0 k rows.width d) :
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

theorem memExt0 (v : BitVec 64) : UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64 v = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BitVec.apply_mem_extend, BitVec.unsigned, BitVec.toNat_ofInt]
  omega

/-- The output word `i`'s address. -/
theorem outAddr_eval [Labels] {env : Env} {i : Nat} (h2 : env.regs .X2 = out m0)
    (h8 : env.regs .X8 = BitVec.ofNat 64 (8 * i)) :
    outAddr.eval env = off (out m0) (8 * i) + BitVec.ofInt 64 0 := by
  simp only [outAddr, Sym.eval, h2, h8, memExt0, add64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off]

variable [Host] {c : Nat}

/-- **The return** (`b11`): the leaf, its width. -/
theorem fin11 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b11Offset)) (hc : Cm m0 st.data)
    (h0 : st.data.regs.X0.toBitVec = BitVec.ofNat 64 1)
    (h1 : st.data.regs.X1.toBitVec = BitVec.ofNat 64 rows.width)
    (hO : Out rows m0 k rows.width st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hwf : (Env.ofMachine st.data []).WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match (Env.ofMachine st.data []) regS st.data :=
    match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11r hwf hpc hm fun st1 hm1 hpc1 => ?_
  obtain ⟨hok, hmem, hkeep⟩ := after_eq run_b11r ▸ ok_b11
  obtain ⟨hc1, hd1⟩ := hc.step0 hwf hm hm1 hok rfl hmem
  have hk := keepRegs hm hm1 (by decide) hkeep
  have hW : rows.width ≤ 64 := fd.hW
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


/-- **One word of the copy**, from `b23`: on at `i + 1`, or the return. -/
theorem step23 (hp : Placed code c) (fd : Fd a q rows m0 P k) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b23Offset)) (h : Lp rows m0 P k i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal rows m0 st' ∨
      (st'.pc = Host.addrOf (c + b23Offset) ∧ i + 1 < rows.width ∧
        Lp rows m0 P k (i + 1) st'.data)) st := by
  have g := fd.g
  have hW : rows.width ≤ 64 := fd.hW
  have hi := h.lt
  have hwf0 : (Env.ofMachine st.data []).WF := Env.wf_of trivial List.Pairwise.nil
  have hm0 : Match (Env.ofMachine st.data []) regS st.data :=
    match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (infix_of b23_in_code (by simp [b23]) hp) exit_b23 hwf0 hpc hm0
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hok1, hmem1, hkeep1⟩ := ok_b23
  obtain ⟨hc1, hd1⟩ := h.cm.step0 hwf0 hm0 hm1 hok1 rfl hmem1
  have r1 : ∀ r ∈ [XReg.X0, .X1, .X2, .X8, .X9, .X10],
      st1.data.regs.getXReg r = st.data.regs.getXReg r := keepRegs hm0 hm1 (by decide) hkeep1
  have hO1 : Out rows m0 k i st1.data := fun j hj ↦ by rw [hd1]; exact h.out j hj
  have L1 : Lp rows m0 P k i st1.data :=
    ⟨hc1, by rw [show st1.data.regs.X0 = _ from r1 .X0 (by simp)]; exact h.x0,
      by rw [show st1.data.regs.X1 = _ from r1 .X1 (by simp)]; exact h.x1,
      (r1 .X2 (by simp)).trans h.x2,
      by rw [show st1.data.regs.X8 = _ from r1 .X8 (by simp)]; exact h.x8,
      by rw [show st1.data.regs.X9 = _ from r1 .X9 (by simp)]; exact h.x9,
      by rw [show st1.data.regs.X10 = _ from r1 .X10 (by simp)]; exact h.x10, hi, hO1⟩
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  rw [show (st.data.regs.getXReg .X8).toBitVec = _ from h.x8,
    show (st.data.regs.getXReg .X9).toBitVec = _ from h.x9,
    ofNat_ult (by omega) (by omega), ofNat_beq (by omega) (by omega)] at hpc1
  simp only [show ¬ 8 * rows.width < 8 * i by omega, show ¬ 8 * rows.width = 8 * i by omega,
    decide_false, Bool.not_false, Bool.and_self, ↓reduceIte] at hpc1
  have hp22 : st1.pc = Host.addrOf (c + b22Offset) := hpc1.trans (hp.label (j := b22Offset) label_20_at)
  -- `b22`: the leaf's word.
  obtain ⟨hsnw, hsap, hsw⟩ := rowW fd L1.cm (j := i) hi
  have hout := outW g L1.cm (i := i) (by omega)
  set src := off P (start rows k + 8 * i) with hsrc
  set dst := off (out m0) (8 * i) with hdst
  have hdn : dst.toNat = (out m0).toNat + 8 * i := toNat_off (by have := g.nwO; omega)
  have hwf : (Env.ofMachine st1.data [(src, 8), (dst, 8)]).WF :=
    Env.wf_of ⟨⟨mapped_of_word hsw, hsnw⟩, hout, trivial⟩
      (List.pairwise_pair.mpr (by
        have := hsap; unfold NativeRustcVm.Apart at this
        show src.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 8 ≤ src.toNat
        rw [hdn]; omega))
  have hA : outAddr.eval (Env.ofMachine st1.data [(src, 8), (dst, 8)]) = dst + BitVec.ofInt 64 0 :=
    outAddr_eval (i := i) (by show st1.data.regs.X2.toBitVec = _; rw [L1.x2]) L1.x8
  have hS : srcAddr.eval (Env.ofMachine st1.data [(src, 8), (dst, 8)]) = src + BitVec.ofInt 64 0 := by
    simp only [srcAddr, Sym.eval, Env.ofMachine_regs, add64]
    rw [show (st1.data.regs.getXReg .X10).toBitVec = _ from L1.x10,
      show (st1.data.regs.getXReg .X8).toBitVec = _ from L1.x8, hsrc,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off, off, ← ofNat_add,
      BitVec.add_assoc]
  have hm : Match (Env.ofMachine st1.data [(src, 8), (dst, 8)]) copyS st1.data :=
    match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl trivial trivial trivial
      ⟨hS, hA, trivial⟩
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) exit_b22 hwf hp22 hm
    fun st3 hm3 hpc3 => ?_
  obtain ⟨hok, hW0, hws, hx8, hkeep⟩ := ok_b22
  have hs3 : NativeRustcVm.SameOutside st1.data.dmem st3.data.dmem (NativeRustcVm.InRange dst 8) :=
    sameOutside_region hwf hm3 (r := 1) rfl (fun w hw ↦ ⟨(hws w hw).1, by omega, (hws w hw).2⟩)
  have hc3 : Cm m0 st3.data := L1.cm.step hwf hm hm3 hok rfl fun p hp ↦ by
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hp
    obtain ⟨hr, hle⟩ := hws w hw
    rw [hr] at hb; cases hb
    rw [inRange_iff' (by have := g.nwO; unfold NativeRustcVm.NoWrap; omega)]
    rw [hdn] at h1 h2
    have := g.nwO
    omega
  have r3 := keepRegs hm hm3 (by decide) hkeep
  have hw3 : NativeRustcVm.WordAt st3.data.dmem dst (rows.leafWord k i) := by
    have := Match.wordAt_write hm3 (r := 1) (o := 0) rfl (by omega) hW0
    rw [le8_ofMachine (r := 0) (o := 0) rfl (by rw [off_zero]; exact hsw),
      UInt64.ofBitVec_toBitVec, show dst + BitVec.ofNat 64 0 = dst from BitVec.add_zero _] at this
    rw [leafWord_row fd.hk fd.hlen hi]
    exact this
  have hO3 : Out rows m0 k (i + 1) st3.data := Out.snoc hO1 hs3 (by have := g.nwO; omega) hw3
  have e8 : (st1.data.regs.getXReg .X8).toBitVec + BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [show (st1.data.regs.getXReg .X8).toBitVec = _ from L1.x8, ofNat_add,
      show 8 * (i + 1) = 8 * i + 8 by ring]
  have h8 : st3.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [show st3.data.regs.X8.toBitVec = _ from hm3.regs .X8 _ hx8]
    simp only [Sym.eval, Env.ofMachine_regs, add64]
    exact e8
  have hx0 : st3.data.regs.X0.toBitVec = BitVec.ofNat 64 1 := by
    rw [show st3.data.regs.X0 = _ from r3 .X0 (by simp)]; exact L1.x0
  have hx1 : st3.data.regs.X1.toBitVec = BitVec.ofNat 64 rows.width := by
    rw [show st3.data.regs.X1 = _ from r3 .X1 (by simp)]; exact L1.x1
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs, add64] at hpc3
  rw [e8, show (st1.data.regs.getXReg .X9).toBitVec = _ from L1.x9,
    ofNat_beq (by omega) (by omega)] at hpc3
  by_cases hlast : i + 1 = rows.width
  · simp only [show 8 * rows.width = 8 * (i + 1) by omega, decide_true, ↓reduceIte] at hpc3
    exact Eventually.mono (fin11 hp fd (hpc3.trans (hp.label (j := b11Offset) label_10_at)) hc3
      hx0 hx1 (hlast ▸ hO3)) fun _ h ↦ Or.inl h
  · simp only [show ¬ 8 * rows.width = 8 * (i + 1) by omega, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hpc3
    exact .done _ (Or.inr ⟨by rw [hpc3, Nat.add_assoc, b22_next], by omega,
      ⟨hc3, hx0, hx1, (r3 .X2 (by simp)).trans L1.x2, h8,
        by rw [show st3.data.regs.X9 = _ from r3 .X9 (by simp)]; exact L1.x9,
        by rw [show st3.data.regs.X10 = _ from r3 .X10 (by simp)]; exact L1.x10,
        by omega, hO3⟩⟩)

/-- **The copy**: from `Lp 0` at `b23`, the return. -/
theorem loop23 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b23Offset)) (h : Lp rows m0 P k 0 st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  refine loop (I := fun n st ↦ ∃ i, n = rows.width - i ∧
      st.pc = Host.addrOf (c + b23Offset) ∧ Lp rows m0 P k i st.data)
    (fun n st ⟨i, hn, hpc, hI⟩ ↦ Eventually.mono (step23 hp fd hpc hI) fun st' h' ↦ ?_)
    ⟨0, rfl, hpc, h⟩
  rcases h' with h' | ⟨hpc', hlt, hI'⟩
  · exact Or.inl h'
  · exact Or.inr ⟨_, by have := hI.lt; omega, i + 1, rfl, hpc', hI'⟩

end

end NativeRustcVmArm.Sumcheck.RowsLeaf
