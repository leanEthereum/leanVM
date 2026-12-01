module

public import X86.Pilot.NC4BodySteps12
public import X86.Pilot.NC4BodyTurnsT

/-!
# `skip::sums`' fold body (`New_call_4`), stage 5: a turn's sums

Turn `t` from its head (381): row `t`'s sums stored as `AtS::eval`'s words, on to the byte loop (442) or, with no
tables, to the product (460) (`tstep`). Its `ud2` leaf is refuted by `j < tasks.len` (`trap_false`).
-/

namespace X86.Pilot.NC4BodySteps13

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyStage2
open X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5
open X86.Pilot.NC4BodyWalks4 X86.Pilot.NC4BodySteps11 X86.Pilot.NC4BodySteps12 X86.Pilot.NC4BodyEval2

@[expose] public section

theorem noCall_ret [XHostV] {s : Stop} (h : noCall s = true) (E : Env) (k : Nat) : s.RetOk E k := by
  cases s <;> simp_all [noCall, Stop.RetOk]

section
variable [Labels]

theorem cU_true (E : Env) {m : MachineData} {j : Nat} (h13 : E.regs .r13 = BitVec.ofNat 64 j)
    (hax : E.regs .rax = tkN m) (hj : j < (tkN m).toNat) : cU.eval E = true := by
  simp only [cU, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h13, hax, BitVec.ult, BitVec.toNat_ofNat,
    decide_eq_true_eq]
  have := (tkN m).isLt
  rw [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- A `ud2` leaf of the check `j < tasks.len` cannot be reached when it holds. -/
theorem trap_false {E : Env} {cs : List (SBool × Bool)} (hc : CondsOk E cs) (h : cs.any trapC = true)
    (hu : cU.eval E = true) : False := by
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp h
  unfold trapC at ht
  rcases Bool.or_eq_true_iff.mp ht with h1 | h1 <;> rw [beq_iff_eq.mp h1] at hp
  · have h2 := hc.of_mem hp
    simp only [SBool.eval, hu, Bool.not_true] at h2
    exact Bool.false_ne_true h2
  · have h2 := hc.of_mem hp
    rw [hu] at h2
    exact absurd h2 (by decide)

theorem zC_eval (E : Env) {x : BitVec 64} (h : E.regs .rdx = x) : zC.eval E = (x == 0) := by
  simp only [zC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h, BitVec.and_self]
  rfl

end

section
variable [XHostV]

/-- The turns' regions. -/
abbrev RT (m : MachineData) : List (BitVec 64 × Nat) := [(F m, 92032), (SA m, 56), (tab2, 2080)]

/-- **A turn's environment and starting `Match`.** -/
theorem t_match {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m) {k i j t : Nat} {st : MachineState}
    (hH : H381 k c m i j t st) :
    (Env.ofMachine st.data (RT m) (fun _ => 0) 0).WF ∧
      Match (Env.ofMachine st.data (RT m) (fun _ => 0) 0) (ST t) st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.k8.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmB : BytesAt st.data.dmem tab2 mixB := fun o ho =>
    (rdB hpre hle hI.dn.frame hb.mNw hb.mK hb.mO (o := o) (by rw [mixB_len] at ho; exact ho)).trans (hb.mAt o ho)
  have hmM : Mapped st.data.dmem tab2 2080 := by have := Mapped.of_bytesAt hmB; rwa [mixB_len] at this
  have mN := hb.mNw
  have mK := hb.mK
  rw [NoWrap] at hnF hnS mN
  unfold Apart at mK
  pre_facts hpre
  have hwf : (Env.ofMachine st.data (RT m) (fun _ => 0) 0).WF := by env_auto
  refine ⟨hwf, ?_⟩
  have h0 : Match (Env.ofMachine st.data (RT m) (fun _ => 0) 0) (init [92032, 56, 2080] [(.rsp, .ptr 0 32),
      (.rbp, .ptr 1 40), (.r8, .lit t)] [(lab2, 2)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
      hI.fx.rbp.trans (eval_ptr rfl 40).symm, hH.r8, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  exact (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withKnownTable (r := 2) (bs := mixB)
    hmB mixB_known

/-- **What a turn's leaf gives.** -/
theorem tpost {c : Cf} {m : MachineData} (hpre : Pre m) {k i j t : Nat} {st st' : MachineState}
    (hH : H381 k c m i j t st) {E : Env} (hE : E = Env.ofMachine st.data (RT m) (fun _ => 0) 0) (hwf : E.WF)
    {S : SState} (hm' : Match E S st'.data) (hok : tMem t S = true) :
    K8 c m i j st' ∧ G8 m j st' ∧ st'.data.regs.get64 .r8 = BitVec.ofNat 64 t ∧
      st'.data.regs.get64 .r9 = BitVec.ofNat 64 (mpP t) ∧ st'.data.regs.get64 .r10 = 0 ∧
      st'.data.regs.get64 .r11 = 0 ∧ (∀ q < 3, fw m st'.data.dmem (6752 + 8 * q) = evW (rowAcc m j 40) t q) ∧
      AccT c m i j t st'.data.dmem := by
  subst hE
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.k8
  have hI := hK.it
  have hG := hH.g8
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.fx.cf.kept
  unfold tMem at hok
  ok_split hok with hreg hfr hkp h8 h9 h10 h11 hww hwd
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  unfold kp at hkp
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hkp
  obtain ⟨hax, hcx, hdx, hsi, hdi, h12, h13⟩ := hkp
  have hf1 := frW hm' hwf hww (m := m) (sz := 92032) rfl (by decide)
  have hX : ∀ p, limF m [(0, 6752, 6896)] p →
      (F m).toNat + 6752 ≤ p.toNat ∧ p.toNat < (F m).toNat + 6896 := by
    rintro p ⟨q, hq, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨a, b⟩
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym S.mem 0 o 8).eval
      (Env.ofMachine st.data (RT m) (fun _ => 0) 0) :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [hreg]; rfl) rfl ho
  have hrow : ∀ w < 32, (Env.ofMachine st.data (RT m) (fun _ => 0) 0).load 0 (58592 + 256 * t + 8 * w) 8 =
      rowAcc m j 40 t w := fun w hw => (load_eq rfl hmF (by have := hH.lt; omega)).trans (hK.rows t hH.lt w hw)
  refine ⟨k8_keep hpre hK hf1 (fun p hp => by have := hX p hp; unfold W8 Lo Cs; omega)
    (by rw [← rsp_fold, reg_of hm' hsp]; exact eval_ptr rfl 32) (by rw [reg_of hm' h12]; exact hI.r12)
    (by rw [reg_of hm' hbp, hI.fx.rbp]; exact eval_ptr rfl 40) hm'.df (hm'.kept hwf),
    ⟨by rw [reg_of hm' hax]; exact hG.rax, by rw [reg_of hm' hcx]; exact hG.rcx, by rw [reg_of hm' hdx]; exact hG.rdx,
      by rw [reg_of hm' hsi]; exact hG.rsi, by rw [reg_of hm' hdi]; exact hG.rdi,
      by rw [reg_of hm' h13]; exact hG.r13⟩,
    by rw [reg_of hm' h8]; rfl, by rw [reg_of hm' h9]; rfl, by rw [reg_of hm' h10]; rfl,
    by rw [reg_of hm' h11]; rfl, fun q hq => ?_,
    accT_keep hpre hH.acc hf1 fun p hp => by have := hX p hp; omega⟩
  rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hwd q (List.mem_range.mpr hq))]
  exact evS_eval _ t _ hrow hq

/-- **A turn's sums**: on to the byte loop, or with no tables to the product. -/
theorem tstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb4 : BP4 m) {i j t : Nat}
    (ht5 : TP5 m j) (st : MachineState) (hH : H381 k c m i j t st) :
    Eventually (stepX) (fun st' => H442 k c m i j t 0 st' ∨ H460 k c m i j t st') st := by
  have hG := hH.g8
  obtain ⟨hwf, hm⟩ := t_match hpre hb4 hH
  obtain ⟨lv, hlv, hall⟩ := wT_some hH.lt
  refine walk_cases hp hlv hwf (fun lf hlf => noCall_ret (Bool.and_eq_true_iff.mp (hall lf hlf)).1 _ k) hH.pc hm
    fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
  obtain ⟨-, hL⟩ := Bool.and_eq_true_iff.mp (hall lf hlf)
  rcases Bool.or_eq_true_iff.mp hL with hL | hL
  · exact (trap_false hc (Bool.and_eq_true_iff.mp hL).2 (cU_true _ hG.r13 hG.rax ht5.jlt)).elim
  obtain ⟨hmem, hst⟩ := Bool.and_eq_true_iff.mp hL
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := tpost hpre hH rfl hwf hm' hmem
  have hz := zC_eval (Env.ofMachine st.data (RT m) (fun _ => 0) 0) hG.rdx
  rcases Bool.or_eq_true_iff.mp hst with h4 | h6
  · ok_split h4 with hs hbx h14 hcz
    rw [hs] at hpc'
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
    have hzf : zC.eval (Env.ofMachine st.data (RT m) (fun _ => 0) 0) = false := by
      rcases Bool.or_eq_true_iff.mp hq' with h | h <;> rw [beq_iff_eq.mp h] at hq
      · exact hc.of_mem hq
      · have := hc.of_mem hq
        simp only [SBool.eval, Bool.not_eq_true'] at this
        exact this
    rw [hz] at hzf
    have hn : 0 < nbN m := by
      have : tbL m ≠ 0 := by simpa using hzf
      have : (tbL m).toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq h)
      unfold nbN
      omega
    refine .done _ (.inl ⟨hpc', p1, p2, hH.lt, hn, p3, p4, ?_, ?_, p5, p6, p7, p8⟩)
    · rw [reg_of hm' hbx, Nat.mul_zero, BitVec.add_zero]
      exact hG.rcx
    · rw [reg_of hm' h14]
      rfl
  · ok_split h6 with hs hcz
    rw [hs] at hpc'
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
    rw [beq_iff_eq.mp hq'] at hq
    have hzt := hc.of_mem hq
    rw [hz] at hzt
    have hn : nbN m = 0 := by
      have : tbL m = 0 := by simpa using hzt
      unfold nbN
      rw [this]
      rfl
    refine .done _ (.inr ⟨hpc', p1, p2, hH.lt, p3, p4, ?_, ?_, p8⟩)
    · rw [p5]
      unfold ev
      rw [hn]
      rfl
    · rw [p6]
      unfold ev
      rw [hn]
      rfl

end

end

end X86.Pilot.NC4BodySteps13
