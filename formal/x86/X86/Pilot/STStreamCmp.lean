module

public import X86.Pilot.STStreamBytes
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: one byte compared

`turnB`: from the byte read at `j < n`, the string's and the name's bytes `j` compared: equal, the byte loop's head
at `j + 1`; else the next element's head or the miss.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Code.F.Stream_8ace1ff9

@[expose] public section

variable [AllocModel]

/-- The byte's environment: the frame, the string's byte `j`, the name's. -/
abbrev EB (d m : MachineData) (i j : Nat) : Env :=
  Env.ofMachine d [(B m, 72), (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j, 1), (nmOf m + BitVec.ofNat 64 j, 1)]
    (fun _ => 0) 0

/-- The bytes' places as numbers. -/
theorem byteNums {m : MachineData} (hpre : Pre m) {d : MachineData} {i j : Nat} (hI : I m d i j) (hj : j < nOf m) :
    Mapped m.dmem (sPtr m.dmem (ptrM m) i) (nOf m) ∧ (sPtr m.dmem (ptrM m) i).toNat + nOf m ≤ 2 ^ 64 ∧
      (nmOf m).toNat + nOf m ≤ 2 ^ 64 ∧
      ((sPtr m.dmem (ptrM m) i).toNat + nOf m ≤ (B m).toNat ∨ (B m).toNat + 72 ≤ (sPtr m.dmem (ptrM m) i).toNat) ∧
      ((nmOf m).toNat + nOf m ≤ (B m).toNat ∨ (B m).toNat + 72 ≤ (nmOf m).toNat) ∧
      ((sPtr m.dmem (ptrM m) i).toNat + nOf m ≤ (nmOf m).toNat ∨
        (nmOf m).toNat + nOf m ≤ (sPtr m.dmem (ptrM m) i).toNat) := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  have hn0 : nOf m ≠ 0 := by omega
  obtain ⟨sMm, sNw, sW, sN⟩ := hpre.sM i hI.h.lt hI.len hn0
  have nN := hpre.nN
  have nW := hpre.nW hn0
  unfold NoWrap at sNw nN
  unfold Apart at sW sN nW
  exact ⟨sMm, sNw, nN, by omega_only [sW, hB, hW, h0], by omega_only [nW, hB, hW, h0], sN⟩

variable [XHostV]

/-- **One byte compared**: equal, the next byte; else the next element or the miss. -/
theorem turnB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 29)) (hI : I m st.data i j) (hj : j < nOf m) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 26) ∧ I m st'.data i (j + 1)) ∨
      (st'.pc = Host.addrOf (k + 21) ∧ H m st'.data (i + 1)) ∨ (st'.pc = Host.addrOf (k + 38) ∧ N m st'.data)) st := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  obtain ⟨sMm, n1, n2, n3, n4, n5⟩ := byteNums hpre hI hj
  have hH := hI.h
  have hA := hH.a
  have hBm : Mapped st.data.dmem (B m) 72 := (frame_ok hpre).1.of_kept hA.cf.kept
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have es : (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j).toNat = (sPtr m.dmem (ptrM m) i).toNat + j :=
    toNat_add_ofNat _ _ (by omega)
  have en : (nmOf m + BitVec.ofNat 64 j).toNat = (nmOf m).toNat + j := toNat_add_ofNat _ _ (by omega)
  obtain ⟨sbM, sbN⟩ := part_ok sMm (by unfold NoWrap; exact n1) hA.cf.kept
    (b := sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j) (n := 1) (by omega) (by omega)
  obtain ⟨nbM, nbN⟩ := part_ok hpre.nM (by unfold NoWrap; exact n2) hA.cf.kept
    (b := nmOf m + BitVec.ofNat 64 j) (n := 1) (by omega) (by omega)
  have sbN' := sbN
  have nbN' := nbN
  unfold NoWrap at sbN' nbN'
  have a1 : (B m).toNat + 72 ≤ (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j).toNat ∨
      (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j).toNat + 1 ≤ (B m).toNat := by omega_only [n3, es, hj]
  have a2 : (B m).toNat + 72 ≤ (nmOf m + BitVec.ofNat 64 j).toNat ∨
      (nmOf m + BitVec.ofNat 64 j).toNat + 1 ≤ (B m).toNat := by omega_only [n4, en, hj]
  have a3 : (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j).toNat + 1 ≤ (nmOf m + BitVec.ofNat 64 j).toNat ∨
      (nmOf m + BitVec.ofNat 64 j).toNat + 1 ≤ (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j).toNat := by
    omega_only [n5, es, en, hj]
  have hwf : (EB st.data m i j).WF := by
    env_with [⟨hBm, hBn⟩, ⟨sbM, sbN⟩, ⟨nbM, nbN⟩] [hBn', sbN', nbN', a1, a2, a3]
  have hrsp := hA.rsp
  have hsi : st.data.regs.get64 .rsi = sPtr m.dmem (ptrM m) i := hI.rsi
  have hdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j := hI.rdi
  have h15 : st.data.regs.get64 .r15 = nmOf m := hA.r15
  have hm : Match (EB st.data m i j) SB st.data := by
    match_with using [SB, sbS, nbS] [hrsp] []
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .rdi) = _
      rw [hsi, hdi, Env.base_eq (b := sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j) (n := 1) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rdi) = _
      rw [h15, hdi, Env.base_eq (b := nmOf m + BitVec.ofNat 64 j) (n := 1) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  ok_split wB_ok with di0 sp0 k0 m0 ax1 dx1 sp1 k1 m1
  -- the bytes, the entry's
  have gs : st.data.dmem.get? (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j) =
      m.dmem.get? (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j) :=
    hA.fr _ fun h => by
      rw [inRange_iff (by omega_only [hB, h0, w0]), es] at h
      omega_only [h, n3, hj]
  have gn : st.data.dmem.get? (nmOf m + BitVec.ofNat 64 j) = m.dmem.get? (nmOf m + BitVec.ofNat 64 j) :=
    hA.fr _ fun h => by
      rw [inRange_iff (by omega_only [hB, h0, w0]), en] at h
      omega_only [h, n4, hj]
  have tB : (SBool.cmp .eq .W8 (.bin .merge .W8 (.reg .r8) (.un .trunc .W8 (.load 1 0 1))) (.load 2 0 1)).eval
      (EB st.data m i j) = decide ((m.dmem.get? (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j)).getD 0 =
        (m.dmem.get? (nmOf m + BitVec.ofNat 64 j)).getD 0) := by
    show CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (st.data.regs.get64 .r8) (UnOp.apply .trunc .W8
      ((Sym.load 1 0 1).eval (EB st.data m i j)))) ((Sym.load 2 0 1).eval (EB st.data m i j)) = _
    rw [eval_load1 (r := 1) (b := sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j) (sz := 1) rfl 0,
      eval_load1 (r := 2) (b := nmOf m + BitVec.ofNat 64 j) (sz := 1) rfl 0, BitVec.add_zero, BitVec.add_zero, gs, gn,
      byteCmp]
  have hcap := hpre.vec.capOk
  have hle := hpre.vec.le
  have hdx : st.data.regs.get64 .rdx = ptrM m + BitVec.ofNat 64 (48 * i) := hH.rdx
  have hcx : st.data.regs.get64 .rcx = ptrM m + BitVec.ofNat 64 (48 * lenM m) := hH.rcx
  have hlt := hH.lt
  have tE : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 48) (.reg .rdx)) (.reg .rcx))).eval
      (EB st.data m i j) = !decide (i + 1 = lenM m) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .rdx))
      (st.data.regs.get64 .rcx)) = _
    rw [hdx, hcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold lenM at hlt ⊢
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, eqN, addL_eq _ (by omega) (by omega)]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_not, decide_eq_decide]
    omega
  have hrx : st.data.regs.get64 .rax = BitVec.ofNat 64 i := hH.rax
  have hmiss := hH.miss
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have e : (m.dmem.get? (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j)).getD 0 =
        (m.dmem.get? (nmOf m + BitVec.ofNat 64 j)).getD 0 := by
      have h := hc'.1
      dsimp only at h
      rw [tB] at h
      simpa using h
    have hd := hm'.dmem_eq hwf m0
    have hk : ∀ r ∈ [Reg64.rax, .rdx, .rsi] ++ srch, reg st'.data r = reg st.data r := fun r hr => reg_all hm' k0 hr
    refine .done _ (.inl ⟨hpc', hH.same hd hm'.df ((reg_of hm' sp0).trans ((eval_ptr rfl 8).trans hrsp.symm))
      fun r hr => hk r (by simp only [srch, List.mem_cons, List.mem_append] at hr ⊢; rcases hr with h | h | h | h | h |
        h | h | h | h <;> simp_all), hI.len, by omega, fun t ht => ?_, (hk .rsi (by simp)).trans hI.rsi, ?_⟩)
    · rcases Nat.lt_or_ge t j with h | h
      · exact hI.eq t h
      · rw [show t = j by omega]; exact e
    · refine (reg_of hm' di0).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
      rw [hdi, addN]
  · have e1 : i + 1 ≠ lenM m := by
      have h := hc'.1
      dsimp only at h
      rw [tE] at h
      simpa using h
    have e2 : (m.dmem.get? (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j)).getD 0 ≠
        (m.dmem.get? (nmOf m + BitVec.ofNat 64 j)).getD 0 := by
      have h := hc'.2.1
      dsimp only at h
      rw [tB] at h
      simpa using h
    have hd := hm'.dmem_eq hwf m1
    have hA' : A m st'.data := hA.same hd hm'.df ((reg_of hm' sp1).trans ((eval_ptr rfl 8).trans hrsp.symm))
      fun r hr => reg_all hm' k1 (by simp only [srch, List.mem_cons] at hr ⊢; rcases hr with h | h | h | h | h | h | h
        <;> simp_all)
    refine .done _ (.inr (.inl ⟨hpc', hA', by omega, fun j' hj' => ?_, ?_, ?_, ?_⟩))
    · rcases Nat.lt_or_ge j' i with h | h
      · exact hmiss j' h
      · rw [show j' = i by omega]; exact hit_byte hj e2
    · refine (reg_of hm' ax1).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hrx, addN]
    · refine (reg_of hm' dx1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .rdx) = _
      rw [hdx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    · exact (reg_all hm' k1 (by simp [srch])).trans hcx
  · have e1 : i + 1 = lenM m := by
      have h := hc'.1
      dsimp only at h
      rw [tE] at h
      simpa using h
    have e2 : (m.dmem.get? (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 j)).getD 0 ≠
        (m.dmem.get? (nmOf m + BitVec.ofNat 64 j)).getD 0 := by
      have h := hc'.2.1
      dsimp only at h
      rw [tB] at h
      simpa using h
    have hd := hm'.dmem_eq hwf m1
    have hA' : A m st'.data := hA.same hd hm'.df ((reg_of hm' sp1).trans ((eval_ptr rfl 8).trans hrsp.symm))
      fun r hr => reg_all hm' k1 (by simp only [srch, List.mem_cons] at hr ⊢; rcases hr with h | h | h | h | h | h | h
        <;> simp_all)
    refine .done _ (.inr (.inr ⟨hpc', hA', idx_none fun j' hj' => ?_⟩))
    rcases Nat.lt_or_ge j' i with h | h
    · exact hmiss j' h
    · rw [show j' = i by omega]; exact hit_byte hj e2

end

end X86.Pilot.STStream
