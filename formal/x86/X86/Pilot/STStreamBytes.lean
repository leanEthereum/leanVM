module

public import X86.Pilot.STStreamSearch
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: the byte loop

`turnI`: from the byte loop's head, the count tested: the hit's return (`retHit`) or the byte read (29). `turnB`: the
bytes compared, to the next byte, the next element or the miss.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Code.F.Stream_8ace1ff9

@[expose] public section

/-- `MOVB` then `CMPB`: the two bytes equal. -/
theorem byteCmp (r8 : BitVec 64) (a b : UInt8) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 r8 (UnOp.apply .trunc .W8 (BitVec.ofNat 64 a.toNat)))
      (BitVec.ofNat 64 b.toNat) = decide (a = b) := by
  have e : low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 a.toNat))) = BitVec.ofNat 8 a.toNat := by
    have := a.toNat_lt
    apply BitVec.eq_of_toNat_eq
    simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e2 : low .W8 (BitVec.ofNat 64 b.toNat) = BitVec.ofNat 8 b.toNat := by
    have := b.toNat_lt
    apply BitVec.eq_of_toNat_eq
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  show (low .W8 ((r8).replaceLow (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 a.toNat))))) ==
    low .W8 (BitVec.ofNat 64 b.toNat)) = _
  rw [Gf2.low8_replaceLow, e, e2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  constructor
  · intro h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    exact UInt8.toNat_inj.mp (by omega)
  · intro h'
    rw [h']

variable [AllocModel]

omit [AllocModel] in
theorem H.same {m d d' : MachineData} {i : Nat} (h : H m d i) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hsp : rspOf d' = rspOf d)
    (hk : ∀ r ∈ [Reg64.rax, .rdx, .rcx, .rbx, .r15, .r14, .r13, .rbp, .r12], reg d' r = reg d r) : H m d' i :=
  ⟨h.a.same hd hdf hsp fun r hr => hk r (by simp only [List.mem_cons] at hr ⊢; rcases hr with h | h | h | h | h | h | h
    <;> simp_all), h.lt, h.miss, (hk _ (by simp)).trans h.rax, (hk _ (by simp)).trans h.rdx,
    (hk _ (by simp)).trans h.rcx⟩

/-- The frame's environment. -/
abbrev EI (d m : MachineData) : Env := Env.ofMachine d [(B m, 72)] (fun _ => 0) 0

variable [XHostV]

/-- **The hit's return**: element `i` is the first hit; the postcondition. -/
theorem retHit {m : MachineData} (hpre : Pre m) {i : Nat} {d : MachineData} (hA : A m d) (hlt : i < lenM m)
    (hrax : reg d .rax = BitVec.ofNat 64 i) (hidx : idxOf m = some i) (hwf : (EI d m).WF) {st' : MachineState}
    (hm' : Match (EI d m) wI.S0 st'.data) (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (EI d m))) :
    Ret m st' := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -⟩ := geo hpre
  have hBm : Mapped d.dmem (B m) 72 := (frame_ok hpre).1.of_kept hA.cf.kept
  ok_split wI_ok with spop ssp sax smem s1sp s1k s1mem
  have hd : st'.data.dmem = d.dmem := hm'.dmem_eq hwf smem
  refine ⟨exit_ret (r := 0) rfl hBm (o := 64) (by decide) (hA.cf.words (64, word m.dmem (rspOf m)) (by simp [ws])) hpc',
    exit_rsp hm' rfl ssp (k := 72) (B_ret8 m), ?_⟩
  unfold Post
  refine ⟨⟨exit_saved hm' (r := 0) rfl hBm spop (fun p hp => ?_) fun r hr hn => ?_,
    fun a _ hs => by rw [hd]; exact hA.cf.kept a hs, hm'.df.trans hA.cf.df⟩, ?_⟩
  · have hm6 : p ∈ pushes := hp
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hA.cf.words (16, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (24, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (32, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (40, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (48, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (56, reg m .rbp) (by simp [ws])⟩
  · have hm6 := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn
  rw [hidx]
  have hl := lenM_lt hpre
  refine ⟨(reg_of hm' sax).trans ?_, by rw [hd]; exact hA.fr.mono fun q h => B_in hpre h,
    by rw [hd]; exact hA.cf.kept, fun a => ?_⟩
  · have h13 : d.regs.get64 .r13 = ptrM m := hA.r13
    have hrx : d.regs.get64 .rax = BitVec.ofNat 64 i := hrax
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (d.regs.get64 .r13)
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (d.regs.get64 .rax) (BinOp.apply .mul .W64 (d.regs.get64 .rax)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4))) = _
    rw [m48_eval, h13, hrx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hd]
    refine MallocKit.live_eq hA.fr (fun t ht h => ?_) a
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, ht])] at h
    omega_only [h, wG, hB, hW, h0, ht]

/-- **The count's test**: the hit's return, or the byte read. -/
theorem turnI {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 26)) (hI : I m st.data i j) :
    Eventually (stepX) (fun st' => Ret m st' ∨ (st'.pc = Host.addrOf (k + 29) ∧ I m st'.data i j ∧ j < nOf m)) st := by
  have hH := hI.h
  have hA := hH.a
  have hBm : Mapped st.data.dmem (B m) 72 := (frame_ok hpre).1.of_kept hA.cf.kept
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hrsp := hA.rsp
  have hwf : (EI st.data m).WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match (EI st.data m) SI st.data := by match_with using [SI] [hrsp] []
  ok_split wI_ok with spop ssp sax smem s1sp s1k s1mem
  have hn := hpre.n63
  have hle := hI.le
  have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (nOf m) := hA.r14.trans (ofNat_toNat _).symm
  have hdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j := hI.rdi
  have tC : (SBool.cmp .eq .W64 (.reg .r14) (.reg .rdi)).eval (EI st.data m) = decide (nOf m = j) := by
    show CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rdi) = _
    rw [h14, hdi, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine walk_then hp wI hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have e : nOf m = j := by
      have h := hc'.1
      dsimp only at h
      rw [tC] at h
      simpa using h
    have hit := hit_all hI.len fun t ht => hI.eq t (by omega)
    exact .done _ (.inl (retHit hpre hA hH.lt hH.rax (idx_some hH.lt hit hH.miss) hwf hm' hpc'))
  · have e : nOf m ≠ j := by
      have h := hc'.1
      dsimp only at h
      rw [tC] at h
      simpa using h
    have hd := hm'.dmem_eq hwf s1mem
    have hk : ∀ r ∈ [Reg64.rax, .rdx, .rsi, .rdi] ++ srch, reg st'.data r = reg st.data r := fun r hr =>
      reg_all hm' s1k hr
    refine .done _ (.inr ⟨hpc', ⟨hH.same hd hm'.df ((reg_of hm' s1sp).trans ((eval_ptr rfl 8).trans hrsp.symm))
      fun r hr => hk r (by simp only [srch, List.mem_cons, List.mem_append] at hr ⊢; rcases hr with h | h | h | h | h |
        h | h | h | h <;> simp_all), hI.len, hI.le, hI.eq, (hk .rsi (by simp)).trans hI.rsi,
      (hk .rdi (by simp)).trans hI.rdi⟩, by omega⟩)

end

end X86.Pilot.STStream
