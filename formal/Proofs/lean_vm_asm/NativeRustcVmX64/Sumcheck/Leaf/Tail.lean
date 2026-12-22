module

public import NativeRustcVmX64.Sumcheck.Leaf.Last

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: the padding, the last permutation, the
output

From `b29` with the last block's words XORed (`LB … 17`): `b29a` computes the padding word `1`
and the padded lane's offset `8 W % 136`, `b29b` XORs the word into that lane, `b29c` flips lane
16's top bit and calls `keccak_f` (`fin29`); `b30` stores the first four lanes at the output and
returns (`fin30`). From `b28` (`At28`): `b28` finds the row whole, `b31` starts the last block's
lane loop (`tail28`).
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks padLane finalState)
open NativeRustcVmX64.Sumcheck.RowsLeaf (ult_ofNat beq_ofNat add_ofNat mul_ofNat toBitVec_toUInt64)
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

/-! ## The lanes before the last permutation -/

/-- The padded lanes, as the code leaves them, are `finalState`'s argument. -/
theorem padded_eq (A : KeccakState) (w : Nat → UInt64) (n len : Nat) (hl : len % 8 = 0) :
    (Vector.ofFn fun i : Fin 25 ↦
      (fun j ↦ if j = 16 then
          (fun j ↦ if j = len % 136 / 8 then pre A w (17 * n) 17 (len % 136 / 8) ^^^ 1
            else pre A w (17 * n) 17 j) 16 ^^^ 0x8000000000000000
        else (fun j ↦ if j = len % 136 / 8 then pre A w (17 * n) 17 (len % 136 / 8) ^^^ 1
            else pre A w (17 * n) 17 j) j) i.val) =
      Native.Keccak.Proof.xorRate A fun k ↦ w (17 * n + k) ^^^ padLane len k := by
  rw [← ofFn_lane (Native.Keccak.Proof.xorRate A _)]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  rw [← last_lane A w n len hl hi]
  by_cases h16 : i = 16
  · subst h16
    by_cases ht : 16 = len % 136 / 8
    · simp only [↓reduceIte, ← ht]
    · simp [ht]
  · by_cases ht : i = len % 136 / 8
    · subst ht; simp [h16]
    · simp [h16, ht]

end

/-! ## The output -/

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

/-- Four lanes' words. -/
theorem words4 {d : Mem 64} {x : BitVec 64} {F : KeccakState}
    (hw : ∀ j (_ : j < 4), NativeRustcVm.WordAt d (off x (8 * j)) (Keccak.lane F j)) :
    NativeRustcVm.WordsAt d x [Keccak.lane F 0, Keccak.lane F 1, Keccak.lane F 2,
      Keccak.lane F 3] := by
  refine wordsAt_iff.mpr fun i hi ↦ ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact hw 0 (by omega)
  · exact hw 1 (by omega)
  · exact hw 2 (by omega)
  · exact hw 3 (by omega)

theorem outS_some : ∀ r ∈ allRegs, (outS.reg r).isSome := by native_decide

variable [Host] {c0 : Nat}

/-- **`b30`**: the first four lanes at the output; the return. -/
theorem fin30 (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c0 + b30Offset)) (hc : Cm m0 8 st.data)
    (hr12 : reg st.data .r12 = reg m0 .rdi)
    (hl : LanesAt st.data.dmem (fb m0)
      (Keccak.lane (finalState (wv rows (kk m0)) (8 * wid rows)))) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hwf : (frameEnv m0 st.data 336 [(reg m0 .rdi, 32)]).WF :=
    frame_wf ⟨Mapped.keeps (frame_mapped g.stk (by native_decide)) hc.fr.kept, g.fnw⟩
      (fun y hy ↦ by
        rw [List.mem_singleton] at hy; rw [hy]; exact ⟨Mapped.keeps g.mO hc.fr.kept, g.nwO⟩)
      (List.pairwise_pair.mpr (Apart.symm' (apart_frame g.apO g.stk.1 (by native_decide))))
  have hm : Match (frameEnv m0 st.data 336 [(reg m0 .rdi, 32)]) outS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.fr.rsp_eval, known_ptr rfl hr12, trivial⟩ trivial
      trivial trivial
  refine exec_at (infix_of b30_in_code (by simp [b30]) hp) exit_b30 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hepi, hmem⟩ := ok_b30
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hc.fr hwf hm' hepi
  have hso : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
      (NativeRustcVm.InRange (reg m0 .rdi) 32) :=
    sameOutside_region hwf hm' (r := 1) rfl (by rw [hmem]; native_decide)
  have hlane : ∀ j < 4, (frameEnv m0 st.data 336 [(reg m0 .rdi, 32)]).load 0 (88 + 8 * j) 8 =
      (Keccak.lane (finalState (wv rows (kk m0)) (8 * wid rows)) j).toBitVec := fun j hj ↦
    load_ofMachine rfl (hl j (by omega))
  have hw : ∀ j (hj : j < 4), NativeRustcVm.WordAt st'.data.dmem (off (reg m0 .rdi) (8 * j))
      (Keccak.lane (finalState (wv rows (kk m0)) (8 * wid rows)) j) := fun j hj ↦ by
    have := wordAt_write hm' (r := 1) (o := 8 * j) rfl (by omega)
      (v := .load 0 (88 + 8 * j) 8) (by
        rw [hmem]; intro i hi
        interval_cases j <;> interval_cases i <;> rfl)
    rw [Sym.eval, hlane j hj, UInt64.ofBitVec_toBitVec] at this
    exact this
  simp only [PcOk] at hpc'
  refine .done _ ⟨by rw [hpc']; exact hc.fr.load_ret g.stk (by native_decide), hrsp, ?_, ?_, hsv⟩
  · rw [NativeRustcVm.Keccak.hashWords_leafAt, NativeRustcVm.Keccak.keccak256Words_toList]
    exact words4 hw
  · intro q hq
    exact (hso q fun h ↦ hq (Or.inl h)).trans (hc.so q fun h ↦ hq (Or.inr h))

/-! ## The padding and the last permutation -/

theorem b29_parts (hp : Placed code c0) :
    b29a.IsInfixAt Host.prog (c0 + b29Offset) ∧
      b29b.IsInfixAt Host.prog (c0 + b29Offset + 13) ∧
      b29c.IsInfixAt Host.prog (c0 + b29Offset + 13 + 1) := by
  have h := infix_of b29_in_code (by simp [b29]) hp
  rw [← List.take_append_drop 13 b29, ← List.take_append_drop 1 (b29.drop 13)] at h
  have h1 := h.append
  have h2 := h1.2.append
  have hl : 14 ≤ b29.length := by simp [b29]
  have e1 : min 13 b29.length = 13 := by omega
  have e2 : min 1 (b29.length - 13) = 1 := by omega
  refine ⟨h1.1, ?_, ?_⟩
  · simpa [b29b, e1] using h2.1
  · simpa [b29c, List.drop_drop, e1, e2] using h2.2

/-- **`b29`**: the padding, the last permutation, then `b30`. -/
theorem fin29 (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b29Offset))
    (h : LB rows m0 P 17 st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hW : wid rows ≤ 64 := g.hW
  have hnw := g.fnw
  have hhb := b29_parts hp
  -- `b29a`: the padding word and the padded lane's offset.
  refine exec_at hhb.1 exit_b29a (h.cm.wf0 g) nofun hpc h.cm.match0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hok1, hrax1, hr141⟩ := ok_b29a
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok1
  obtain ⟨hpv1, hpv2⟩ := pad_val (wid rows) (by omega)
  have hrax1' : reg st1.data .rax = BitVec.ofNat 64 1 := by
    rw [show reg st1.data .rax = _ from hm1.regs .rax _ hrax1]
    show raxF (reg st.data .r14) = _
    rw [h.r14, hpv1]
  have hr141' : reg st1.data .r14 = BitVec.ofNat 64 (8 * wid rows % 136) := by
    rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ hr141]
    show r14F (reg st.data .r14) = _
    rw [h.r14, hpv2]
  simp only [PcOk, show b29a.length = 13 from rfl] at hpc1
  -- `b29b`: the padding word into lane `c`.
  have hcl : 8 * wid rows % 136 / 8 < 17 := by omega
  have h8c : 8 * (8 * wid rows % 136 / 8) = 8 * wid rows % 136 := by omega
  have hmx : NativeRustcVm.Mapped st1.data.dmem (off (fb m0) (88 + 8 * (8 * wid rows % 136 / 8))) 8 :=
    mapped_off (Mapped.keeps (frame_mapped g.stk (by native_decide)) hc1.fr.kept) (by omega)
  have hx : NativeRustcVm.NoWrap (off (fb m0) (88 + 8 * (8 * wid rows % 136 / 8))) 8 := by
    have := g.off_toNat (j := 88 + 8 * (8 * wid rows % 136 / 8)) (by omega)
    unfold NativeRustcVm.NoWrap at hnw ⊢; omega
  have hwf2 : (Env.ofMachine st1.data [(off (fb m0) (88 + 8 * (8 * wid rows % 136 / 8)), 8)]).WF :=
    Env.wf_of ⟨⟨hmx, hx⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match (Env.ofMachine st1.data [(off (fb m0) (88 + 8 * (8 * wid rows % 136 / 8)), 8)])
      (laneS l29) st1.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st1.data .rsp) (reg st1.data .r14))
        (BitVec.ofNat 64 80) = off (fb m0) (88 + 8 * (8 * wid rows % 136 / 8)) + BitVec.ofInt 64 0
      rw [show reg st1.data .rsp = off (fb m0) 8 from hc1.fr.sp, hr141', add64, add64, h8c]
      simp only [off, BitVec.ofNat_add, show BitVec.ofInt 64 0 = 0 from rfl,
        show (8#64 : BitVec 64) = 8 from rfl, show (80#64 : BitVec 64) = 80 from rfl,
        show (88#64 : BitVec 64) = 88 from rfl]
      ring, trivial⟩
  refine exec_at hhb.2.1 exit_b29b hwf2 nofun hpc1 hm2 fun st2 hm2' hpc2 => ?_
  obtain ⟨hk2, hmem2⟩ := ok_b29b
  have hr2 := keepR hm2 hm2' hk2 (laneS_some _)
  obtain ⟨hc2, hln2, -⟩ := lane_blk g (by omega) hc1 hm2' hmem2 (hr2 .rsp rfl)
    (cs_keep hr2 (cs_of (by native_decide))) (by rw [hd1]; exact h.ln)
  rw [hrax1', show UInt64.ofBitVec (BitVec.ofNat 64 1) = 1 from rfl] at hln2
  simp only [PcOk, show b29b.length = 1 from rfl] at hpc2
  -- `b29c`: `PAD_LAST`, then `keccak_f`.
  have hwf3 := hc2.wf0 g (ret := (Host.addrOf (c0 + b29Offset + 13 + 1 + b29c.length)).toBitVec)
  refine exec_at hhb.2.2 exit_b29c hwf3 (fun _ _ ↦ rfl) hpc2 (hc2.match0 (ret := _))
    fun st3 hm3 hpc3 => ?_
  obtain ⟨hmid3, hmem3, hk3, hrdi3⟩ := ok_b29c
  have hr3 := keepR (hc2.match0 (ret := _)) hm3 hk3 bodyS_some
  have hfr3 : Frame m0 336 slots 0 st3.data := Frame.of_block hc2.fr hwf3 hm3 hmid3 slots_le
  have hso3 := sameOutside_low hwf3 hm3 (r := 0) rfl (hi := 224) (by omega)
    (by rw [hmem3]; native_decide)
  have hc3 : Cm m0 0 st3.data := ⟨hfr3, fun q hq ↦ by
    exact (hso3 q fun h' ↦ hq (g.stk_in (inRange_mono h' (by omega)))).trans (hc2.so q hq)⟩
  have hin3 : writesIn (after b29c bodyS) = true := by
    simp only [MidOk, Bool.and_eq_true] at hmid3; exact hmid3.1.1.2
  have hln3 : LanesAt st3.data.dmem (fb m0) (fun j ↦ if j = 16 then
      (fun j ↦ if j = 8 * wid rows % 136 / 8 then
        pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) 17
          (8 * wid rows % 136 / 8) ^^^ 1
        else pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) 17 j)
        16 ^^^ 0x8000000000000000
      else (fun j ↦ if j = 8 * wid rows % 136 / 8 then
        pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) 17
          (8 * wid rows % 136 / 8) ^^^ 1
        else pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) 17 j)
        j) := by
    intro j hj
    by_cases h16 : j = 16
    · subst h16
      simp only [↓reduceIte]
      exact lane16_xorb hm3 rfl hmem3 (hln2 16 (by omega))
    · simp only [h16, ↓reduceIte]
      refine word_keep (fun i h1 h2 ↦ bytes_keep hwf3 hm3 hin3 (lo := 88 + 8 * j)
        (hi := 88 + 8 * j + 8) (by omega) (fun w hw hr ↦ ?_) i h1 h2) (hln2 j hj)
      rw [hmem3] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · left; show 0 + 8 ≤ 88 + 8 * j; omega
      · show 223 + 1 ≤ 88 + 8 * j ∨ 88 + 8 * j + 8 ≤ 223; omega
  have hrdi3' : reg st3.data .rdi = off (fb m0) 88 :=
    (hm3.regs .rdi _ hrdi3).trans (eval_ptr0 88)
  refine callKf g hkf hpc3 hc3 hrdi3' hln3 fun st4 hpc4 hc4 hln4 hcs4 _ ↦ ?_
  rw [padded_eq _ _ _ _ (by omega)] at hln4
  have hr12 : reg st4.data .r12 = reg m0 .rdi := by
    rw [hcs4 .r12 rfl, hr3 .r12 rfl, hr2 .r12 rfl, hr1 .r12 rfl, h.r12]
  refine fin30 hp g ?_ hc4 hr12 hln4
  rw [hpc4]
  simp only [show b29c.length = b29.length - 14 by simp [b29c]]
  exact congrArg Host.addrOf (by have := b29_next; simp [b29] at this ⊢; omega)

/-- **From `b28`**: the row whole, the last block's lane loop, the padding, the output. -/
theorem tail28 (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b28Offset))
    (h : At28 rows m0 P st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hW : wid rows ≤ 64 := g.hW
  have hkk := g.rowEnd
  have hll := g.len_le
  have hnb : nbk rows ≤ 3 := by simp only [nbk]; omega
  have hst : stop rows (kk m0) ≤ rows.bytes.length := Nat.sub_le _ _
  have hrow : rows.row ≤ 64 := by simp only [wid] at hW; omega
  -- `b28`: the row's end past a row.
  refine exec_at (infix_of b28_in_code (by simp [b28]) hp) exit_b28 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 ok_b28
  have hcnd := pcc hpc1 (b := true) (by
    show (!CmpOp.apply .ult .W64 (reg st.data .rdx) (reg st.data .r8)) = true
    rw [h.rdx, h.r8, ult_ofNat (by omega) (by omega)]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_lt]
    simp only [stop, Nat.add_mul, Nat.one_mul] at hkk ⊢
    omega)
  simp only [↓reduceIte] at hcnd
  -- `b31`: the last block's start.
  refine exec_at (infix_of b31_in_code (by simp [b31]) hp) exit_b31 (hc1.wf0 g) nofun
    (hcnd.trans (hp.label label_24_at)) hc1.match0 fun st2 hm2 hpc2 => ?_
  obtain ⟨hok2, hrax2, hrcx2, hrdx2, hr92⟩ := ok_b31
  obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 hok2
  have hnbS : (frameEnv m0 st1.data 336 []).load 0 16 8 = BitVec.ofNat 64 (nbk rows) :=
    load_ofMachine rfl (by rw [hd1]; exact h.nb)
  have hr : ∀ r, [Reg64.rax, .rcx, .rdx, .r9].contains r = false →
      reg st2.data r = reg st.data r := fun r hr' ↦ (hr2 r hr').trans (hr1 r rfl)
  simp only [PcOk] at hpc2
  refine loopB hp g 0 (hpc2.trans (hp.label label_27_at)) (by omega)
    ⟨hc2, ?_, ?_, ?_, ?_, ?_, (hr .r8 rfl).trans h.r8, (hr .r15 rfl).trans h.r15,
      (hr .rbx rfl).trans h.rbx, (hr .r12 rfl).trans h.r12, (hr .r14 rfl).trans h.r14,
      by omega⟩ |>.bind fun st3 ⟨hpc3, h3⟩ ↦ fin29 hp g hkf hpc3 h3
  · rw [pre_zero, hd2, hd1]; exact h.ln
  · rw [show reg st2.data .rax = _ from hm2.regs .rax _ hrax2]
    show n17F ((frameEnv m0 st1.data 336 []).load 0 16 8) = _
    rw [hnbS, n17_val _ (by omega)]
  · rw [show reg st2.data .rdx = _ from hm2.regs .rdx _ hrdx2]; rfl
  · rw [show reg st2.data .rcx = _ from hm2.regs .rcx _ hrcx2]
    show BinOp.apply .sub .W64 (n136F ((frameEnv m0 st1.data 336 []).load 0 16 8))
      (BinOp.apply .mul .W64 (reg st1.data .rbx) (BitVec.ofNat 64 8)) = _
    rw [hnbS, n136_val _ (by omega), hr1 .rbx rfl, h.rbx, mul_ofNat, Nat.mul_zero,
      Nat.add_zero, Nat.mul_comm rows.zeros]
    rfl
  · rw [show reg st2.data .r9 = _ from hm2.regs .r9 _ hr92]
    show BinOp.apply .add .W64 (reg st1.data .rdi) (reg st1.data .r9) = _
    rw [hr1 .rdi rfl, hr1 .r9 rfl, h.rdi, h.r9, add64, BitVec.add_comm]

end

end NativeRustcVmX64.Sumcheck.Leaf
