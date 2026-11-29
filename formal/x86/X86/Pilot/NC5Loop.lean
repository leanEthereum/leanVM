module

public import X86.Pilot.NC5Calls
public import X86.Pilot.NC5Trans

/-!
# `keccak_gkr::open::slices`' pool task: the fold chunk and instance loops

`s83`: a fold chunk's head saves its index, words and fold, to instance 0; `s96`: an instance's head, to word 0;
`s90`: an instance's latch, to the next instance, the next fold chunk, or the slot's latch past the last.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

theorem wa_cons {d : DataMem} {B v : BitVec 64} {o : Nat} {ws : List (Nat × BitVec 64)}
    (h1 : word d (B + BitVec.ofNat 64 o) = v) (h2 : WordsAt d B ws) : WordsAt d B ((o, v) :: ws) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h1
  · exact h2 p hp

theorem CallFrame.sub {m0 d : MachineData} {B : BitVec 64} {ws ws' : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) (hs : ∀ p ∈ ws', p ∈ ws) : CallFrame m0 B ws' d :=
  ⟨fun p hp => h.words p (hs p hp), h.df, h.kept⟩

theorem sJ_C {m : MachineData} {j c : Nat} : ∀ p ∈ wsJ m j, p ∈ wsC m j c := fun _ hp =>
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
theorem sS_J {m : MachineData} {j : Nat} : ∀ p ∈ wsS m j, p ∈ wsJ m j := fun _ hp =>
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
theorem sK_S {m : MachineData} {j : Nat} : ∀ p ∈ wsK m, p ∈ wsS m j := fun _ hp => List.mem_cons_of_mem _ hp

section
variable [Host]

/-- **A step writing only the stack**: the slots done, the frame, slot `j`'s progress kept. -/
theorem stk_after {m : MachineData} (hpre : Pre m) {j : Nat} (hge : sOf m ≤ j) (hlt : j < eOf m) {d d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → (T m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1200) :
    (DoneS m d j → DoneS m d' j) ∧ (∀ n, SameOutside m.dmem d (Wr m n) → SameOutside m.dmem d' (Wr m n)) ∧
      ∀ c i r, Cur m d j c i r → Cur m d' j c i r := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have o1 := hpre.oNw
  have o2 := hpre.oK
  unfold NoWrap at o1
  unfold Apart at o2
  have hm16 : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have h0 := oS_nat hpre hge hlt (o := 0) (by omega)
  rw [BitVec.add_zero] at h0
  refine ⟨fun hD => DoneS.keep hpre (by omega) hD hf fun p hp => by have := hX p hp; omega,
    fun n hW => (hW.trans hf).mono fun p hp => hp.elim id fun hp => .inr (by
      have := hX p hp
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega),
    fun c i r hC => Cur.keep hpre hge hlt hC hf fun p hp => by have := hX p hp; omega⟩

/-- **A fold chunk's head**: its index, words and fold saved, instance 0. -/
theorem s83 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c : Nat} (st : MachineState)
    (hP : P83 k m j c st) : Eventually (step1 Host.exe) (P96 k m j c 0) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hP.cf.kept
  unfold NoWrap at hnF
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w83_ok with hkp hbp hsp h112 h96 h104 hww hrg
  refine walk_then hp w83 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl (by unfold NoWrap; omega)
    rfl) (by omega) (by simp)
  simp only [List.mem_singleton, exists_eq_left] at hf1
  obtain ⟨hD, hW, hC⟩ := stk_after hpre hP.ge hP.lt hf1 fun p hp => by omega
  have hcfJ : CallFrame m (Fb m) (wsJ m j) st1.data := CallFrame.walk1 hP.cf hm1 hwf hww (r := 0) rfl rfl rfl
  have hwd : ∀ o, o + 8 ≤ 1256 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) = (loadSym w83.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1256) (by rw [hrg]; rfl) rfl ho
  have hcf : CallFrame m (Fb m) (wsC m j c) st1.data :=
    ⟨wa_cons ((hwd 104 (by decide)).trans (by rw [h104]; exact hP.r13))
      (wa_cons ((hwd 96 (by decide)).trans (by rw [h96]; exact hP.r15))
        (wa_cons ((hwd 112 (by decide)).trans (by rw [h112]; exact hP.r14)) hcfJ.words)), hcfJ.df, hcfJ.kept⟩
  have h88 : word st.data.dmem (Fb m + BitVec.ofNat 64 88) = oS m j :=
    hP.cf.word_at (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), ⟨(hkr .rbx (by simp)).trans hP.rbx, hP.ge, hP.lt, hP.hc,
    by decide, hcf, ?_, ?_, ?_, hD hP.done, hW _ hP.frame⟩, hC _ _ _ hP.cur⟩
  · rw [hm1.regs .rbp _ hbp, Nat.mul_zero, BitVec.add_zero]
    show E.load 0 88 8 = _
    rw [load_eq (r := 0) rfl hmF (by decide), h88]
  · rw [(hkr .r13 (by simp)).trans hP.r13, Nat.add_zero]
  · rw [(hkr .r15 (by simp)).trans hP.r15, show 8 * (1024 * c + 0) = 8192 * c by omega]

/-- **An instance's head**: word 0's head. -/
theorem s96 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState)
    (hP : P96 k m j c i st) : Eventually (step1 Host.exe) (P111 k m j c i 0) st := by
  have hI := hP.inn
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w96_ok with hkp hax hcx hdx hsp hmem hrg
  refine walk_then hp w96 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  have hcf : CallFrame m (Fb m) (wsC m j c) st1.data := hI.cf.keep (SameOutside.of_eq hd (fun _ => False))
    (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)
  obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
    (hkr .r15 (by simp)) (SameOutside.of_eq hd (fun _ => False)) fun p hp => hp.elim
  refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, by decide, hm1.regs .rdx _ hdx,
    ?_, ?_, fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
  · rw [hm1.regs .rax _ hax, Nat.mul_zero, Nat.add_zero]
    exact hI.r13
  · rw [hm1.regs .rcx _ hcx, Nat.mul_zero, Nat.add_zero]
    exact hI.r15

end

end

end X86.Pilot.NC5Model
