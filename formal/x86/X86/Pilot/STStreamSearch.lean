module

public import X86.Pilot.STStreamHead
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: the search's element test

The hit lemmas (`hit_len`, `hit_all`, `hit_byte`, `idx_none`, `idx_some`), the element's geometry (`elNums`), and
`turnH`: from the head at element `i`, its length tested, to the next element, the miss or the byte loop.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Code.F.Stream_8ace1ff9

@[expose] public section

theorem hit_len {d : DataMem} {p nm : BitVec 64} {n i : Nat} (h : sLen d p i ≠ n) : hitAt d p nm n i = false := by
  simp [hitAt, h]

theorem hit_all {d : DataMem} {p nm : BitVec 64} {n i : Nat} (h : sLen d p i = n)
    (he : ∀ t < n, (d.get? (sPtr d p i + BitVec.ofNat 64 t)).getD 0 = (d.get? (nm + BitVec.ofNat 64 t)).getD 0) :
    hitAt d p nm n i = true := by
  have hb : bytesOf d (sPtr d p i) n = bytesOf d nm n :=
    List.map_congr_left fun t ht => he t (List.mem_range.mp ht)
  simp [hitAt, h, hb]

theorem hit_byte {d : DataMem} {p nm : BitVec 64} {n i j : Nat} (hj : j < n)
    (he : (d.get? (sPtr d p i + BitVec.ofNat 64 j)).getD 0 ≠ (d.get? (nm + BitVec.ofNat 64 j)).getD 0) :
    hitAt d p nm n i = false := by
  have hb : bytesOf d (sPtr d p i) n ≠ bytesOf d nm n := fun h => by
    have := congrArg (·[j]?) h
    simp only [bytesOf, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at this
    exact he this
  simp [hitAt, hb]

theorem idx_none {d : DataMem} {p nm : BitVec 64} {n len : Nat} (h : ∀ j < len, hitAt d p nm n j = false) :
    idxIn d p nm n len = none := find_none h

theorem idx_some {d : DataMem} {p nm : BitVec 64} {n len i : Nat} (hi : i < len) (ht : hitAt d p nm n i = true)
    (h : ∀ j < i, hitAt d p nm n j = false) : idxIn d p nm n len = some i := find_some ht h hi

theorem addL_eq (p : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    decide ((p + BitVec.ofNat 64 x).toNat = (p + BitVec.ofNat 64 y).toNat) = decide (x = y) := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_decide]
  have := p.isLt
  constructor
  · intro h; omega
  · intro h; rw [h]

variable [AllocModel]

/-- Element `i`'s place as numbers: the block's capacity nonzero, its bytes not wrapping, apart from the stack; the
element's address. -/
theorem elNums {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < lenM m) :
    capM m ≠ 0 ∧ (ptrM m).toNat + capM m * 48 ≤ 2 ^ 64 ∧ 48 * i + 48 ≤ capM m * 48 ∧
      ((ptrM m).toNat + capM m * 48 ≤ (W m).toNat ∨ (W m).toNat + (stack + 288) ≤ (ptrM m).toNat) ∧
      (ptrM m + BitVec.ofNat 64 (48 * i)).toNat = (ptrM m).toNat + 48 * i ∧ Mapped m.dmem (ptrM m) (capM m * 48) := by
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  obtain ⟨-, -, o3, o4, -, -⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  unfold NoWrap at o4
  unfold Apart at bW
  unfold capM ptrM lenM at *
  exact ⟨hc, o4, by omega, bW, toNat_add_ofNat _ _ (by omega), o3⟩

/-- A byte apart from the stack window misses the frame's first 64. -/
theorem notB {m : MachineData} (hpre : Pre m) {a : BitVec 64}
    (h : (W m).toNat + (stack + 288) ≤ a.toNat ∨ a.toNat < (W m).toNat) : ¬InRange (B m) 64 a := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  intro hin
  rw [inRange_iff (by omega_only [hB, h0, w0])] at hin
  omega_only [hin, h, hB, hW, h0]

omit [AllocModel] in
theorem A.same {m d d' : MachineData} (h : A m d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hsp : rspOf d' = rspOf d) (hk : ∀ r ∈ [Reg64.rbx, .r15, .r14, .r13, .rbp, .r12], reg d' r = reg d r) : A m d' :=
  ⟨hsp.trans h.rsp, (hk _ (by simp)).trans h.rbx, (hk _ (by simp)).trans h.r15, (hk _ (by simp)).trans h.r14,
    (hk _ (by simp)).trans h.r13, (hk _ (by simp)).trans h.rbp, (hk _ (by simp)).trans h.r12,
    ⟨by rw [hd]; exact h.cf.words, hdf.trans h.cf.df, by rw [hd]; exact h.cf.kept⟩, by rw [hd]; exact h.fr⟩

/-- Element `i`'s environment: the frame, the element. -/
abbrev EH (d m : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(B m, 72), (ptrM m + BitVec.ofNat 64 (48 * i), 48)] (fun _ => 0) 0

/-- The element's words at the head are the entry's. -/
theorem el_word {m d : MachineData} (hpre : Pre m) (hA : A m d) {i o : Nat} (hi : i < lenM m) (ho : o + 8 ≤ 48) :
    word d.dmem (ptrM m + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o) =
      word m.dmem (ptrM m + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o) := by
  obtain ⟨hc, n1, n2, n3, n4, -⟩ := elNums hpre hi
  refine hA.fr.word fun t ht => notB hpre ?_
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    toNat_add_ofNat _ _ (by omega_only [n1, n2, ho, ht])]
  omega_only [n3, n2, ho, ht]

variable [XHostV]

/-- **The element's length test**: to the next element's head, the miss, or the byte loop's head. -/
theorem turnH {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 21)) (hH : H m st.data i) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 21) ∧ H m st'.data (i + 1)) ∨
      (st'.pc = Host.addrOf (k + 38) ∧ N m st'.data) ∨ (st'.pc = Host.addrOf (k + 26) ∧ I m st'.data i 0)) st := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, o3⟩ := elNums hpre hH.lt
  have hA := hH.a
  have hBm : Mapped st.data.dmem (B m) 72 := (frame_ok hpre).1.of_kept hA.cf.kept
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  obtain ⟨heM, heN⟩ := part_ok o3 (by unfold NoWrap; exact n1) hA.cf.kept (b := ptrM m + BitVec.ofNat 64 (48 * i))
    (n := 48) (by omega_only [n4]) (by omega_only [n4, n2])
  have heN' := heN
  unfold NoWrap at heN'
  have be : (B m).toNat + 72 ≤ (ptrM m + BitVec.ofNat 64 (48 * i)).toNat ∨
      (ptrM m + BitVec.ofNat 64 (48 * i)).toNat + 48 ≤ (B m).toNat := by
    omega_only [n3, n4, n2, hB, hW, h0]
  have hrsp := hA.rsp
  have hdx := hH.rdx
  have hwf : (EH st.data m i).WF := by env_with [⟨hBm, hBn⟩, ⟨heM, heN⟩] [be, hBn', heN']
  have hm : Match (EH st.data m i) SH st.data := by match_with using [SH] [hrsp, hdx] []
  ok_split wH_ok with a0 d0 s0 k0 m0 d2 si2 di2 s2 k2 m2
  have l16 : (EH st.data m i).load 1 16 8 = BitVec.ofNat 64 (sLen m.dmem (ptrM m) i) := by
    rw [load_eq (r := 1) rfl heM (by decide), el_word hpre hA hH.lt (by decide)]
    unfold sLen
    rw [ofNat_toNat]
  have l8 : (EH st.data m i).load 1 8 8 = sPtr m.dmem (ptrM m) i := by
    rw [load_eq (r := 1) rfl heM (by decide), el_word hpre hA hH.lt (by decide)]
    rfl
  have hn := hpre.n63
  have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (nOf m) := hA.r14.trans (ofNat_toNat _).symm
  have hcx : st.data.regs.get64 .rcx = ptrM m + BitVec.ofNat 64 (48 * lenM m) := hH.rcx
  have hle := hpre.vec.le
  have hsl : sLen m.dmem (ptrM m) i < 2 ^ 64 := BitVec.isLt _
  have tL : (SBool.not (SBool.cmp .eq .W64 (.load 1 16 8) (.reg .r14))).eval (EH st.data m i) =
      !decide (sLen m.dmem (ptrM m) i = nOf m) := by
    show (!CmpOp.apply .eq .W64 ((EH st.data m i).load 1 16 8) (st.data.regs.get64 .r14)) = _
    rw [l16, h14, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl,
      Nat.mod_eq_of_lt (by omega)]
  have tE : (SBool.not (SBool.cmp .eq .W64 (.ptr 1 48) (.reg .rcx))).eval (EH st.data m i) =
      !decide (i + 1 = lenM m) := by
    show (!CmpOp.apply .eq .W64 ((Sym.ptr 1 ((48 : Nat) : Int)).eval (EH st.data m i)) (st.data.regs.get64 .rcx)) = _
    have hcap := hpre.vec.capOk
    unfold lenM capM at *
    rw [eval_ptr rfl 48, hcx, eqN, BitVec.add_assoc, ← BitVec.ofNat_add, addL_eq _ (by omega) (by omega)]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_not, decide_eq_decide]
    omega
  have hmiss := hH.miss
  refine walk_then hp wH hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have e1 : i + 1 ≠ lenM m := by
      have h := hc'.1
      dsimp only at h
      rw [tE] at h
      simpa using h
    have e2 : sLen m.dmem (ptrM m) i ≠ nOf m := by
      have h := hc'.2.1
      dsimp only at h
      rw [tL] at h
      simpa using h
    have hd := hm'.dmem_eq hwf m0
    have hA' : A m st'.data := hA.same hd hm'.df ((reg_of hm' s0).trans ((eval_ptr rfl 8).trans hA.rsp.symm))
      fun r hr =>
      reg_all hm' k0 (by simp only [srch, List.mem_cons] at hr ⊢; rcases hr with h | h | h | h | h | h | h <;> simp_all)
    refine .done _ (.inl ⟨hpc', hA', by have := hH.lt; omega, fun j hj => ?_, ?_, ?_, ?_⟩)
    · rcases Nat.lt_or_ge j i with h | h
      · exact hmiss j h
      · rw [show j = i by omega]; exact hit_len e2
    · refine (reg_of hm' a0).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      have hrx : st.data.regs.get64 .rax = BitVec.ofNat 64 i := hH.rax
      rw [hrx, addN]
    · refine (reg_of hm' d0).trans ((eval_ptr rfl 48).trans ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    · exact (reg_all hm' k0 (by simp [srch])).trans hcx
  · have e1 : i + 1 = lenM m := by
      have h := hc'.1
      dsimp only at h
      rw [tE] at h
      simpa using h
    have e2 : sLen m.dmem (ptrM m) i ≠ nOf m := by
      have h := hc'.2.1
      dsimp only at h
      rw [tL] at h
      simpa using h
    have hd := hm'.dmem_eq hwf m0
    have hA' : A m st'.data := hA.same hd hm'.df ((reg_of hm' s0).trans ((eval_ptr rfl 8).trans hA.rsp.symm))
      fun r hr =>
      reg_all hm' k0 (by simp only [srch, List.mem_cons] at hr ⊢; rcases hr with h | h | h | h | h | h | h <;> simp_all)
    refine .done _ (.inr (.inl ⟨hpc', hA', idx_none fun j hj => ?_⟩))
    rcases Nat.lt_or_ge j i with h | h
    · exact hmiss j h
    · rw [show j = i by omega]; exact hit_len e2
  · have e2 : sLen m.dmem (ptrM m) i = nOf m := by
      have h := hc'.1
      dsimp only at h
      rw [tL] at h
      simpa using h
    have hd := hm'.dmem_eq hwf m2
    have hA' : A m st'.data := hA.same hd hm'.df ((reg_of hm' s2).trans ((eval_ptr rfl 8).trans hA.rsp.symm))
      fun r hr =>
      reg_all hm' k2 (by simp only [srch, List.mem_cons] at hr ⊢; rcases hr with h | h | h | h | h | h | h <;> simp_all)
    refine .done _ (.inr (.inr ⟨hpc', ⟨⟨hA', hH.lt, hmiss, (reg_all hm' k2 (by simp [srch])).trans hH.rax,
      (reg_of hm' d2).trans ((ptr0 rfl).trans rfl), (reg_all hm' k2 (by simp [srch])).trans hcx⟩, e2,
      Nat.zero_le _, fun t ht => absurd ht (by omega), (reg_of hm' si2).trans l8, reg_of hm' di2⟩⟩))

end

end X86.Pilot.STStream
