module

public import NativeRustcVmX64.Sumcheck.Leaf.Paths

/-! Absorb and permute each complete block, then reload the saved row cursors. -/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks)
open NativeRustcVmX64.Sumcheck (low8_merge)
open NativeRustcVmX64.Sumcheck.RowsLeaf (add_ofNat beq_ofNat ult_ofNat toBitVec_toUInt64)
open NativeRustcVmX64.Sumcheck.InsD (add64)

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}
variable [Host] {c0 : Nat}

private theorem lanesA (hp : Placed code c0) (g : Geo a rows m0 P) {b : Nat} :
    ∀ c {st : MachineState}, st.pc = Host.addrOf (c0 + b22Offset) → c < 17 → LA rows m0 P b c st.data →
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b16Offset) ∧
      LA rows m0 P b 17 s.data) st := by
  intro c st hpc hc h
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (c0 + b22Offset) ∧
    ∃ c, 17 - c = n ∧ c < 17 ∧ LA rows m0 P b c st.data) (fun n st ⟨hpc, c, _, hc, h⟩ ↦ ?_)
    ⟨hpc, c, rfl, hc, h⟩
  refine Eventually.mono (stepA hp g hpc h hc) fun s ⟨hpc', h'⟩ ↦ ?_
  by_cases he : c + 1 = 17
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inl ⟨hpc', he ▸ h'⟩
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inr ⟨17 - (c + 1), by omega, hpc', c + 1, rfl, by omega, h'⟩

omit [Host] in
private theorem absorb_eq (A : KeccakState) (w : Nat → UInt64) (b : Nat) :
    (Vector.ofFn fun i : Fin 25 ↦ pre A w (17 * b) 17 i) =
      Native.Keccak.Proof.xorRate A (fun i ↦ w (17 * b + i)) := rfl

omit [Host] in
private theorem advance (p x : BitVec 64) (b s : Nat) :
    (136#64 + (p + x - BitVec.ofNat 64 s + BitVec.ofNat 64 (136 * b)) =
      p + x - BitVec.ofNat 64 s + BitVec.ofNat 64 (136 * (b + 1))) ∧
    (136#64 + (BitVec.ofNat 64 (136 * b) - BitVec.ofNat 64 s) =
      BitVec.ofNat 64 (136 * (b + 1)) - BitVec.ofNat 64 s) := by
  simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  constructor <;> ring

/-- Advance one complete block, exiting the loop when exactly `nbk rows` blocks have been hashed. -/
private theorem stepWhole (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} {b : Nat} (hpc : st.pc = Host.addrOf (c0 + b18Offset))
    (h : Whole rows m0 P b st.data) (hb : b < nbk rows) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf
      (c0 + if b + 1 = nbk rows then b25Offset else b18Offset) ∧ Whole rows m0 P (b + 1) s.data) st := by
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) exit_b18 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun s0 hm0 hpc0 ↦ ?_
  obtain ⟨hok0, ha0, hcx0⟩ := ok_b18
  obtain ⟨hc0, hd0, hr0⟩ := blkB g h.cm hm0 hok0
  have hLA : LA rows m0 P b 0 s0.data := by
    refine ⟨hc0, by rw [hd0]; exact h.sl, ?_, hm0.regs .rcx _ hcx0,
      (hr0 .r14 rfl).trans h.r14, (hr0 .r13 rfl).trans h.r13, ?_, (hr0 .rbp rfl).trans h.rbp,
      (hr0 .r15 rfl).trans h.r15, (hr0 .rbx rfl).trans h.rbx, (hr0 .r8 rfl).trans h.r8,
      (hr0 .r12 rfl).trans h.r12, hb, by decide⟩
    · rw [pre_zero, hd0]; exact h.ln
    · simpa only [Nat.mul_zero, Nat.add_zero] using (hm0.regs .rax _ ha0).trans h.r13
  refine (lanesA hp g 0 (hpc0.trans (hp.label label_15_at)) (by native_decide) hLA).bind
    fun s ⟨hpcs, hs⟩ ↦ ?_
  let ret := (Host.addrOf (c0 + b16Offset + b16.length)).toBitVec
  have hwf := hs.cm.wf0 g (ret := ret)
  have hm := hs.cm.match0 (ret := ret)
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) exit_b16 hwf (fun _ _ ↦ rfl) hpcs hm
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hk, hdi, h12⟩ := ok_b16
  have hso := sameOutside_low hwf hm1 (r := 0) rfl (hi := 8) (by native_decide) hmem
  have hc1 : Cm m0 0 s1.data := ⟨Frame.of_block hs.cm.fr hwf hm1 hmid slots_le,
    fun q hq ↦ (hso q (fun h' ↦ hq (g.stk_in (inRange_mono h' (by native_decide))))).trans (hs.cm.so q hq)⟩
  have hkeep : ∀ j, 8 ≤ j → j < 288 → s1.data.dmem.get? (off (fb m0) j) =
      s.data.dmem.get? (off (fb m0) j) := by
    intro j hj hj'
    apply hso
    rw [show stackBelow m0 336 = off (fb m0) 0 from (off_zero _).symm,
      inRange_off_iff (by omega) (by native_decide)]
    omega
  have hl1 := lanes_keep (fun j hj hj' ↦ hkeep j (by omega) hj') hs.ln
  have hr1 := keepR hm hm1 hk bodyS_some
  have h12' : reg s1.data .r12 = BitVec.ofNat 64 (b + 1) := by
    rw [show reg s1.data .r12 = _ from hm1.regs .r12 _ h12]
    show BinOp.apply .add .W64 (reg s.data .r12) 1#64 = _
    rw [hs.r12, add_ofNat]
  refine callKf g hkf hpc1 hc1 ((hm1.regs .rdi _ hdi).trans (eval_ptr0 88)) hl1
    fun s2 hpc2 hc2 hl2 hcs hkeep2 ↦ ?_
  have hsl2 := hs.sl.keep (fun j hj hj' ↦ (hkeep2 j (by omega) hj').trans (hkeep j (by omega) (by omega)))
  rw [absorb_eq] at hl2
  have hr2 : ∀ r, calleeSaved r = true → [.rdi, .rsp, .r12].contains r = false →
      reg s2.data r = reg s.data r := fun r h1 h2 ↦ (hcs r h1).trans (hr1 r h2)
  have hr12 : reg s2.data .r12 = BitVec.ofNat 64 (b + 1) := (hcs .r12 rfl).trans h12'
  have hpc2' := next_pc b16_next hpc2
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exit_b17 (hc2.wf0 g) nofun hpc2'
    hc2.match0 fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨hok3, hbp3, h83, h133, h143⟩ := ok_b17
  obtain ⟨hc3, hd3, hr3⟩ := blkB g hc2 hm3 hok3
  have hlNB : (frameEnv m0 s2.data 336 []).load 0 16 8 = BitVec.ofNat 64 (nbk rows) :=
    load_ofMachine rfl hsl2.nb
  have hW := g.hW
  have hnb : nbk rows ≤ 3 := by simp only [nbk]; omega
  have ht := pcc hpc3 (b := decide (b + 1 = nbk rows)) (by
    show CmpOp.apply .eq .W64 (reg s2.data .r12) ((frameEnv m0 s2.data 336 []).load 0 16 8) = _
    rw [hr12, hlNB, beq_ofNat (by omega) (by omega)])
  refine .done _ ⟨?_, ⟨hc3, by rw [hd3]; exact hsl2, by rw [hd3]; exact hl2, ?_, ?_, ?_,
    (hr3 .r15 rfl).trans ((hr2 .r15 rfl rfl).trans hs.r15),
    (hr3 .rbx rfl).trans ((hr2 .rbx rfl rfl).trans hs.rbx),
    (hm3.regs .r8 _ h83).trans (load_ofMachine rfl hsl2.r8), (hr3 .r12 rfl).trans hr12⟩⟩
  · by_cases he : b + 1 = nbk rows
    · simp [he] at ht ⊢
      exact ht.trans (hp.label label_19_at)
    · simp [he] at ht ⊢
      exact next_pc b17_next ht
  · rw [show reg s3.data .r14 = _ from hm3.regs .r14 _ h143]
    show BinOp.apply .add .W64 17#64 (reg s2.data .r14) = _
    rw [hr2 .r14 rfl rfl, hs.r14, add64, BitVec.add_comm, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  · rw [show reg s3.data .r13 = _ from hm3.regs .r13 _ h133]
    show BinOp.apply .add .W64 136#64 (reg s2.data .r13) = _
    rw [hr2 .r13 rfl rfl, hs.r13, add64]
    exact (advance P (BitVec.ofNat 64 (start rows (kk m0))) b (8 * rows.zeros)).2
  · rw [show reg s3.data .rbp = _ from hm3.regs .rbp _ hbp3]
    show BinOp.apply .add .W64 136#64 (reg s2.data .rbp) = _
    rw [hr2 .rbp rfl rfl, hs.rbp, add64]
    exact (advance P _ b _).1

/-- Execute all complete blocks and reach the slot reloads. -/
private theorem wholeLoop (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b18Offset))
    (h : Whole rows m0 P 0 st.data) (hn : nbk rows ≠ 0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b25Offset) ∧
      Whole rows m0 P (nbk rows) s.data) st := by
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (c0 + b18Offset) ∧
    ∃ b, nbk rows - b = n ∧ b < nbk rows ∧ Whole rows m0 P b s.data)
    (fun n s ⟨hpc, b, _, hb, h⟩ ↦ ?_) ⟨hpc, 0, Nat.sub_zero _, by omega, h⟩
  refine Eventually.mono (stepWhole hp g hkf hpc h hb) fun s' ⟨hpc', h'⟩ ↦ ?_
  by_cases he : b + 1 = nbk rows
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inl ⟨hpc', he ▸ h'⟩
  · simp only [he, ↓reduceIte] at hpc'
    exact Or.inr ⟨nbk rows - (b + 1), by omega, hpc', b + 1, rfl, by omega, h'⟩

/-- Restore the output pointer, width and row bounds for the padded last block. -/
private theorem reload (hp : Placed code c0) (g : Geo a rows m0 P)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b25Offset))
    (h : Whole rows m0 P (nbk rows) st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b28Offset) ∧ At28 rows m0 P s.data) st := by
  refine exec_at (infix_of b25_in_code (by simp [b25]) hp) exit_b25 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hok1, hout1, hlen1⟩ := ok_b25
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 hok1
  refine exec_at (infix_of b26_in_code (by simp [b26]) hp) exit_b26 (hc1.wf0 g) nofun
    (next_pc b25_next hpc1) hc1.match0 fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hok2, hp2⟩ := ok_b26
  obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 hok2
  refine exec_at (infix_of b27_in_code (by simp [b27]) hp) exit_b27 (hc2.wf0 g) nofun
    (next_pc b26_next hpc2) hc2.match0 fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨hok3, hstop3, hstart3⟩ := ok_b27
  obtain ⟨hc3, hd3, hr3⟩ := blkB g hc2 hm3 hok3
  have hsl1 : Sl rows m0 P s1.data.dmem := by rw [hd1]; exact h.sl
  have hsl2 : Sl rows m0 P s2.data.dmem := by rw [hd2]; exact hsl1
  let e := frameEnv m0 s2.data 336 []
  have hL : e.load 0 56 8 = BitVec.ofNat 64 rows.bytes.length := load_ofMachine rfl hsl2.bl
  have hk : e.load 0 48 8 = BitVec.ofNat 64 (kk m0 * (8 * rows.row)) := load_ofMachine rfl hsl2.kr
  have hbyte : e.load 0 15 1 = 0#64 := by
    have hb : BytesAt e.mem0 (e.base 0 + BitVec.ofNat 64 15) [0] := by
      intro i hi
      have : i = 0 := by simpa using hi
      subst i
      change s2.data.dmem.get? (off (off (fb m0) 15) 0) = some 0
      rw [off_zero]
      exact hsl2.ovf
    rw [Env.load_of_bytesAt (n := 1) rfl hb]
    native_decide
  have htest : CmpOp.apply .ult .W64 (e.load 0 56 8) (e.load 0 48 8) = false := by
    have hL' := g.len_le
    have hle := g.rowEnd
    simp only [Nat.add_mul, Nat.one_mul] at hle
    rw [hL, hk, ult_ofNat (by omega) (by omega), decide_eq_false_iff_not]
    omega
  have hcond : flag27.eval e = false := by
    show (!(CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8
      (e.load 0 48 8) (if CmpOp.apply .ult .W64 (e.load 0 56 8) (e.load 0 48 8)
        then 1#64 else 0#64)) (UnOp.apply (.zext .W8) .W32 (e.load 0 15 1))) 0#64)) = false
    rw [htest, hbyte]
    simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.apply, BinOp.apply, low8_merge, low_ext]
    native_decide
  have ht := pcc hpc3 hcond
  simp only [Bool.false_eq_true, ↓reduceIte] at ht
  refine .done _ ⟨next_pc b27_next ht, ⟨hc3, by rw [hd3]; exact hsl2.nb,
    by rw [hd3, hd2, hd1]; exact h.ln,
    (hr3 .r8 rfl).trans ((hr2 .r8 rfl).trans ((hr1 .r8 rfl).trans h.r8)),
    (hm3.regs .rdx _ hstop3).trans (load_ofMachine rfl hsl2.stp),
    (hm3.regs .rdi _ hstart3).trans (load_ofMachine rfl hsl2.sta),
    (hr3 .r9 rfl).trans ((hm2.regs .r9 _ hp2).trans (load_ofMachine rfl hsl1.p)),
    (hr3 .r12 rfl).trans ((hr2 .r12 rfl).trans ((hm1.regs .r12 _ hout1).trans (load_ofMachine rfl h.sl.out))),
    (hr3 .r14 rfl).trans ((hr2 .r14 rfl).trans ((hm1.regs .r14 _ hlen1).trans (load_ofMachine rfl h.sl.len))),
    (hr3 .r15 rfl).trans ((hr2 .r15 rfl).trans ((hr1 .r15 rfl).trans h.r15)),
    (hr3 .rbx rfl).trans ((hr2 .rbx rfl).trans ((hr1 .rbx rfl).trans h.rbx))⟩⟩

/-- The nonempty whole-block path, ending at the same tail as the short path. -/
theorem fullPath (hp : Placed code c0) (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c0 + b4Offset))
    (h : Dimensions rows m0 st.data) (hn : nbk rows ≠ 0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (c0 + b28Offset) ∧ At28 rows m0 P s.data) st :=
  (fullSetup hp g hpc h).bind fun _ ⟨hp', h'⟩ ↦
    (wholeLoop hp g hkf hp' h' hn).bind fun _ ⟨hp'', h''⟩ ↦ reload hp g hp'' h''

end
end NativeRustcVmX64.Sumcheck.Leaf
