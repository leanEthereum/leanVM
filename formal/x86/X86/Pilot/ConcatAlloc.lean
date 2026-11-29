module

public import X86.Pilot.ConcatSumTurn

/-!
# `concat`: the allocation, the sum loop

`leafAlloc`: `malloc(16 size)` with a nonnull result, then the block after it (`AtB`). `sumTurn` is a turn of the sum
loop, `toB` the entry and the loop.
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

section
variable [AllocModel] [Host]

/-- **The allocation**: `malloc`'s nonnull block. -/
theorem leafAlloc {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {j : Nat} {st st1 : MachineState} (hS : AtS k m j st)
    (hwf : (ES k m j st.data).WF) (hm1 : Match (ES k m j st.data) wS.S2 st1.data)
    (hpc : Stop.Ok (ES k m j st.data) k st1 (.call "malloc" 37)) (hjn : j + 1 = nOf m) (hT : T m ≠ 0) :
    Eventually (step1 Host.exe) (fun st' => ∃ b, AtB k m b st') st1 := by
  ok_split wS_ok with k0 a0 sp0 r0 ww0 k1 a1 sp1 r1 w1 ww1 rg1 k2 di2 sp2 r2 w2 ww2 rg2
  have hs := hpre.stk
  have hRG := hs.frameG
  obtain ⟨hRm, hRn⟩ := hs.frame
  obtain ⟨hR, hW, hsp, hWn, ha, htot⟩ := hpre.nums
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 96 m) 96) :=
    (hS.fr.trans (frame96 hpre hm1 hwf ww2 rfl (by decide))).mono fun q h => h.elim id id
  have hk1 : Kept m.dmem st1.data.dmem := hS.cf.kept.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = R 96 m := by reg_auto []
  have hdf1 : st1.data.df = m.df := hm1.df.trans hS.cf.df
  have hT' : 16 * pre m.dmem (srcOf m) (nOf m) < 2 ^ 64 := by unfold T at htot; omega
  have hdi : (st1.data.regs.get64 .rdi).toNat = 16 * T m := by
    rw [reg_of hm1 di2, s16_eval hpre hS, hjn, lt64 hT']
    rfl
  have hcf1 : CallFrame m (R 96 m) (ws m) st1.data := CallFrame.walk1 hS.cf hm1 hwf ww2 (r := 0) rfl rfl rfl
  refine call_leaf hpc hmal (mallocPre hs hsp1 hk1 hdf1) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1 hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 96 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp i hi hx => by
    have ho : 48 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      have w0 := hs.wNw
      unfold NoWrap at w0
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  have hsp2' : rspOf st2.data = R 96 m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hRm2 : Mapped st2.data.dmem (R 96 m) 104 := hRm.of_kept hk2
  let EM := Env.ofMachine st2.data [(R 96 m, 104)] (fun _ => 0) 0
  have hwfM : EM.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmM : Match EM S8 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wM_ok with km spm wwm
  refine walk_then hp wM hwfM (by walk_ret) hpc2 hmM
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨st2.data.regs.get64 .rax, ?_⟩, fun st3 ⟨_, hc, _⟩ => ?_, trivial⟩
  · dsimp only at hm3 hpc3
    have hfM : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwfM wwm).mono fun q ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
    have hblk : Blk m (st2.data.regs.get64 .rax) st2.data.dmem := ⟨fun h => absurd h hT, fun _ => ⟨hp0, h16, hF, hadd⟩⟩
    refine ⟨hpc3, by reg_auto [], reg_all hm3 km (q := .rax) (by simp),
      (reg_all hm3 km (q := .r12) (by simp)).trans ((hsv.1 .r12 rfl).trans ((reg_of hm1 r2).trans
        ((sum_eval hpre hS).trans (by rw [hjn]; rfl)))),
      (reg_all hm3 km (q := .r14) (by simp)).trans ((hsv.1 .r14 rfl).trans
        ((reg_all hm1 k2 (q := .r14) (by simp)).trans hS.r14)),
      (reg_all hm3 km (q := .r15) (by simp)).trans ((hsv.1 .r15 rfl).trans
        ((reg_all hm1 k2 (q := .r15) (by simp)).trans hS.r15)), ?_,
      CallFrame.walk1 hcf2 hm3 hwfM wwm (r := 0) rfl rfl rfl,
      hblk.keep hfM (fun _ _ h => h) (hm3.kept hwfM), (hfr.trans hfM).mono fun q hq => ?_⟩
    · rw [hfM.word fun _ _ h => h]
      have e : word st2.data.dmem (R 96 m + BitVec.ofNat 64 40) = word st1.data.dmem (R 96 m + BitVec.ofNat 64 40) :=
        hfr1.word fun i hi hx => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
          rcases hx with hx | hx | hx
          · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
          · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
          · revert hx
            have w0 := hs.wNw
            unfold NoWrap at w0
            rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
            range_omega
      rw [e, hm1.word hwf (r := 0) (sz := 104) (by rw [rg2]; rfl) rfl (by decide), w2]
      exact hS.rbx
    · rcases hq with (hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact hq.elim
  · exfalso
    have h0 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax)
        (st2.data.regs.get64 .rax)) (BitVec.ofNat 64 0)) = false := hc.1
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
        (BitVec.ofNat 64 0) = true := by
      rw [Bool.not_eq_false'] at h0
      exact h0
    rw [andZ, eqN] at h
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.zero_mod] at h
    exact hp0 (BitVec.eq_of_toNat_eq h)

/-- **A turn of the sum loop.** -/
theorem sumTurn {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hS : AtS k m j st) :
    Eventually (step1 Host.exe) (fun st' => (∃ b, AtB k m b st') ∨ AtS k m (j + 1) st') st := by
  obtain ⟨hR, hW, hsp, hWn, ha, htot⟩ := hpre.nums
  have hj := hS.jl
  have hk := hS.cf.kept
  have hRm : Mapped st.data.dmem (R 96 m) 104 := hpre.stk.frame.1.of_kept hk
  have hRn := hpre.stk.frame.2
  have hAj := refAt hpre hj
  have hAm : Mapped st.data.dmem (srcOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    (hpre.aMap.shift (by omega)).of_kept hk
  have aW := hpre.aW
  unfold Apart at aW
  unfold NoWrap at hRn
  have hwf : (ES k m j st.data).WF := by env_auto
  have hm : Match (ES k m j st.data) SS st.data := by match_auto using [SS] [hS.r15, hS.rax, hS.rsp]
  have h16 := s16_eval hpre hS
  have hpm := pre_mono m.dmem (srcOf m) (show j + 1 ≤ nOf m by omega)
  have hT' : 16 * pre m.dmem (srcOf m) (nOf m) < 2 ^ 64 := by unfold T at htot; omega
  have hr14 := hS.r14
  have hrax := hS.rax
  refine walk_then hp wS hwf (by walk_ret) hS.pc hm ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro st1 ⟨hm1, hc, hpc⟩
    dsimp only at hm1 hc hpc
    have hj1 : j + 1 < nOf m := by leaf_nat hc.1 [hr14, hrax, addN]
    exact .done _ (.inr (leafBack hpre hS hwf hm1 hpc hj1))
  · intro st1 ⟨hm1, hc, hpc⟩
    dsimp only at hm1 hc hpc
    have hjn : j + 1 = nOf m := by leaf_nat hc.2.2.1 [hr14, hrax, addN]
    have hT : T m = 0 := by
      have c : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (s16.eval (ES k m j st.data))
          (s16.eval (ES k m j st.data))) (BitVec.ofNat 64 0) = true := hc.1
      rw [andZ, h16, eqN, hjn, lt64 hT', show (BitVec.ofNat 64 0).toNat = 0 from rfl] at c
      simp only [decide_eq_true_eq] at c
      unfold T
      omega
    exact .done _ (.inl ⟨_, leafZero hpre hS hwf hm1 hpc hT⟩)
  · intro st1 ⟨hm1, hc, hpc⟩
    dsimp only at hm1 hc
    have hjn : j + 1 = nOf m := by leaf_nat hc.2.2.1 [hr14, hrax, addN]
    have hT : T m ≠ 0 := by
      have c : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (s16.eval (ES k m j st.data))
          (s16.eval (ES k m j st.data))) (BitVec.ofNat 64 0) = false := hc.1
      rw [andZ, h16, eqN, hjn, lt64 hT', show (BitVec.ofNat 64 0).toNat = 0 from rfl] at c
      simp only [decide_eq_false_iff_not] at c
      unfold T
      omega
    exact Eventually.mono (leafAlloc hp hmal hpre hS hwf hm1 hpc hjn hT) fun _ h => .inl h
  · intro st1 ⟨_, hc, _⟩
    exfalso
    have c : (ovf sumS).eval (ES k m j st.data) = false := hc.1
    have hl : pre m.dmem (srcOf m) (j + 1) < 2 ^ 64 := by unfold T at htot; omega
    rw [ovf_true (by rw [sum_eval hpre hS, lt64 hl]; unfold T at htot; omega)] at c
    exact absurd c (by decide)

/-- **The entry and the sum loop**: the block after the allocation. -/
theorem toB {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => ∃ b, AtB k m b st) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.bind (entry hp hpre) fun st hS => ?_
  refine Sym.loop (fun μ st => ∃ j, j + μ = nOf m ∧ AtS k m j st) (fun μ st ⟨j, hj, hS⟩ => ?_)
    (n := nOf m) ⟨0, by omega, hS⟩
  refine Eventually.mono (sumTurn hp hmal hpre hS) fun st' h => ?_
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨μ - 1, by have := hS.jl; omega, j + 1, by have := h.jl; omega, h⟩

end

end

end X86.Pilot.Concat
