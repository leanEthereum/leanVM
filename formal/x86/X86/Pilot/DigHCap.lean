module

public import X86.Pilot.DigHPush

/-!
# `hints::digit_hints`: the capacity's walk

`turnG`: from `P32`, the walk `wG` to the store (`St`) or `grow_one` (`growStep`), then `wR` to the store.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem cap_t [Labels] (E : Env) {a : Nat} (x : BitVec 64) (ha : a < 2 ^ 64) (h1 : E.regs .rbx = BitVec.ofNat 64 a)
    (h2 : E.load 0 8 8 = x) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 8 8))).eval E = !decide (a = x.toNat) := by
  show (!CmpOp.apply .eq .W64 (E.regs .rbx) (E.load 0 8 8)) = _
  rw [h1, h2, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-- **The capacity's walk**: the store's point, through `grow_one` when full. -/
theorem turnG {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) {m : MachineData} (hpre : Pre m)
    {g : Nat} {st : MachineState} (hA : P32 k m g st) : Eventually stepX (St k m g) st := by
  have hP := hA.pt
  obtain ⟨hwf, hm⟩ := E1_ok hpre hP (Host.addrOf (k + 37)).toBitVec
  obtain ⟨hBm, hBn⟩ := B_ok hpre hP.mem.kept
  ok_split wG_ok with sks sbp ssp smem sks1 sdi1 sbp1 ssp1 sret1 sww1 srg1
  have hg64 : g < 2 ^ 64 := by
    have := (ng_iff hpre.s1 g).mp hP.lt; have := len_lt m
    have : g ≤ g * szOf m := Nat.le_mul_of_pos_right _ hpre.s1
    omega
  have hct := cap_t (E1 m st.data (Host.addrOf (k + 37)).toBitVec) (word st.data.dmem (hv m)) hg64 hP.rbx
    (load_eq (r := 0) rfl hBm (by decide))
  have hlen := hP.mem.len
  have hle := hP.mem.vr.vec.le
  refine walk_then hp DigHWalks.wG hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have h1 := hc'.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem
    have h12 : reg st'.data .r12 = ptrAt st'.data.dmem (hv m) := by
      rw [hd]; exact (reg_all hm' sks (by simp)).trans hP.r12
    refine ⟨hpc', ⟨hP.lt, (reg_all hm' sks (by simp)).trans hP.rbx, h12, (reg_all hm' sks (by simp)).trans hP.r15,
      (reg_of hm' ssp).trans (eval_ptr rfl 8), by rw [hd]; exact hP.words, hm'.df.trans hP.df,
      by rw [hd]; exact hP.mem⟩, (reg_of hm' sbp).trans hA.rax, (reg_all hm' sks (by simp)).trans hA.r14,
      (reg_all hm' sks (by simp)).trans hA.r13, ?_⟩
    rw [hd]
    unfold capAt
    unfold lenAt at hlen hle
    unfold capAt at hle
    omega
  · have h1 := hc1.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
      have h := hm1.sameOutside_range hwf sww1 (r := 0) (sz := 104) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hBn' := hBn
    unfold NoWrap at hBn'
    have hout8 : ∀ o, 8 ≤ o → o < 104 → ¬InRange (B m) 8 (B m + BitVec.ofNat 64 o) := fun o h1 h2 hq => by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
      omega
    have hM1 := hP.mem.slot hpre hf1 (hm1.kept hwf)
    have hw1 : WordsAt st1.data.dmem (B m) (ws m) := hP.words.keep hf1 fun p hp i hi hq => by
      have hle : 32 ≤ p.1 ∧ p.1 ≤ 96 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
      exact hout8 _ (by omega) (by omega) hq
    have hcap1 : capAt st1.data.dmem (hv m) = g := by
      have := hf1.word (a := hv m) fun i hi => by
        unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hout8 _ (by omega) (by omega)
      unfold capAt; rw [this, ← h1]
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 ssp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdi : reg st1.data .rdi = hv m := (reg_of hm1 sdi1).trans (eval_ptr rfl 8)
    have hdf1 : st1.data.df = false := hm1.df.trans (hP.df.trans hpre.stk.df)
    obtain ⟨hpre1, hpost⟩ := growStep hpre hM1 hw1 hdi hsp1 hdf1 hP.lt hcap1
    refine call_leaf hpc1 hgr hpre1 fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hM2, hw2, hroom, hS⟩ := hpost _ hq
    have hrsp2 : rspOf st2.data = B m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
    obtain ⟨hBm2, hBn2⟩ := B_ok hpre hM2.kept
    have hwf2 : (E1 m st2.data 0).WF := Env.wf_of ⟨⟨hBm2, hBn2⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm2 : Match (E1 m st2.data 0) SL st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    ok_split wR_ok with rks rsp r12 rmem
    refine walk_then hp wR hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 rmem
    have hks : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st3.data q = reg st1.data q := fun q hq => by
      rw [show reg st3.data q = _ from reg_all hm3 rks hq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hS.1 .rbx rfl
      · exact hS.1 .rbp rfl
      · exact hS.1 .r13 rfl
      · exact hS.1 .r14 rfl
      · exact hS.1 .r15 rfl
    refine ⟨hpc3, ⟨hP.lt, (hks .rbx (by simp)).trans ((reg_all hm1 sks1 (by simp)).trans hP.rbx), ?_,
      (hks .r15 (by simp)).trans ((reg_all hm1 sks1 (by simp)).trans hP.r15),
      (reg_of hm3 rsp).trans (eval_ptr rfl 8), by rw [hd]; exact hw2, hm3.df.trans (hS.2.2.trans (hm1.df.trans
      hP.df)), by rw [hd]; exact hM2⟩, (hks .rbp (by simp)).trans ((reg_of hm1 sbp1).trans hA.rax),
      (hks .r14 (by simp)).trans ((reg_all hm1 sks1 (by simp)).trans hA.r14),
      (hks .r13 (by simp)).trans ((reg_all hm1 sks1 (by simp)).trans hA.r13), by rw [hd]; exact hroom⟩
    rw [show reg st3.data .r12 = _ from reg_of hm3 r12, hd]
    show (E1 m st2.data 0).load 0 16 8 = _
    rw [load_eq (r := 0) rfl hBm2 (by decide)]
    unfold ptrAt hv
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

end X86.Pilot.DigH
