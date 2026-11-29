module

public import X86.Pilot.NC5Gather2

/-!
# `keccak_gkr::open::slices`' pool task: the last gathered word

`sAL`: word 63's head, its read or a zero then the first copy; `sBL`: its read, then the first copy.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

/-- The last walk's writes: the return address and word 63. -/
theorem lastL : ∀ q ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 632, 640)],
    q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ (q.2.1 = 128 + 8 * 63 ∧ q.2.2 = 136 + 8 * 63)) := by decide

section
variable [Host]

/-- **Word 63's head**: its read, or a zero gathered and the first copy. -/
theorem sAL {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P111 k m j c i 63 st) :
    Eventually (step1 Host.exe) (fun st' => P102 k m j c i 63 st' ∨ P123 k m j c i st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA_some (t := 63) (by decide)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok, hl1⟩ := hok
  unfold callLeaf at hl1
  ok_split hok with s0 c0 c1 k0 dx0 sp0 m0 r0 r1
  ok_split hl1 with s1 k1 di1 si1 dx1 sp1 h14 ra1 v1 ww1
  have hI := hP.inn
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  have hx := idx_lt hpre hI.hc hI.hi hP.ht
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) (Host.addrOf (k + 123)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E (SA 63) st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
  have hlt := lt_eval (E := E) hx hP.rax hI.rbx
  refine walk_then hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk]; exact ⟨trivial, rfl, trivial⟩) hP.pc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · rw [c0] at hc
    rw [s0] at hpc1
    have hin : 1024 * c + i + 16 * 63 < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = true := hc.1
      rw [hlt] at h
      exact of_decide_eq_true h
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m0
    have hkr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rbp, .r12, .r13, .r14, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp k0 q hq))
    have hcf : CallFrame m (Fb m) (wsC m j c) st1.data := hI.cf.keep (SameOutside.of_eq hd (fun _ => False))
      (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)
    obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
      (hkr .r15 (by simp)) (SameOutside.of_eq hd (fun _ => False)) fun p hp => hp.elim
    exact ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, hP.ht, hin,
      hm1.regs .rdx _ dx0, (hkr .rax (by simp)).trans hP.rax, (hkr .rcx (by simp)).trans hP.rcx, hd ▸ hP.gath⟩
  · rw [c1] at hc
    rw [s1] at hpc1
    have hout : ¬1024 * c + i + 16 * 63 < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = false := hc.1
      rw [hlt] at h
      exact of_decide_eq_false h
    have hz : gw m j c i 63 = 0 := by
      unfold gw nN
      simp only [show ¬16 * (64 * c + 63) + i < (word m.dmem (cw m 16)).toNat by omega, ↓reduceIte]
    obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [r1]; rfl) hm1 ww1 rfl lastL
      (by simp only [kept] at k1 ⊢; simp_all) (by rw [v1, hz]; rfl)
    exact Eventually.mono (gcall hmc hpre hcf hI1 (hC1 _ _ _ hP.cur) hg1 hpc1 ((hm1.regs .rsp _ sp1).trans (ptr0 rfl))
      ((hm1.regs .rdi _ di1).trans (eval_ptr rfl 688)) ((hm1.regs .rsi _ si1).trans (eval_ptr rfl 128))
      (hm1.regs .rdx _ dx1) ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 688))) fun _ h => .inr h

/-- **Word 63's read**, then the first copy. -/
theorem sBL {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P102 k m j c i 63 st) :
    Eventually (step1 Host.exe) (P123 k m j c i) st := by
  obtain ⟨l0, hw, hok⟩ := wB_some (t := 63) (by decide)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨r0, hl1⟩ := hok
  unfold callLeaf at hl1
  ok_split hl1 with s1 k1 di1 si1 dx1 sp1 h14 ra1 v1 ww1
  have hI := hP.inn
  have hk := hI.cf.kept
  have hge := hI.ge
  have hlt := hI.lt
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hin := hP.hin
  obtain ⟨he1, he2, he3⟩ := elemW hpre hge hlt hin
  have w1 := hpre.wNw
  have w2 := hpre.wK
  have w3 := hpre.wO
  have o1 := hpre.oNw
  unfold NoWrap at w1 o1 hnF
  unfold Apart at w2 w3
  have hmE : Mapped st.data.dmem (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * 63))) 8 :=
    (mapped_sub hpre.wMap hpre.wNw (by omega) (by omega)).of_kept hk
  let E := Env.ofMachine st.data [(Fb m, 1256), (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * 63)), 8)]
    (fun _ => 0) (Host.addrOf (k + 123)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SB 63) st.data := by
    have h0 : Match E (init [1256, 8] [(.rsp, .ptr 0 8), (.rdx, .lit 63)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .reg .rcx) (r := 1) (o := 0) (by
      show st.data.regs.get64 .rcx = _
      rw [hP.rcx, Env.base_eq (n := 8) rfl]
      simp)
  have hv : E.load 1 0 8 = gw m j c i 63 := by
    rw [load_eq (r := 1) rfl hmE (by decide), BitVec.add_zero, he3]
    exact keepRd hpre (j := j + 1) (by omega) hI.frame (by unfold NoWrap; omega) (by unfold Apart; omega)
      (by unfold Apart; omega)
  refine walk_then hp hw hwf (by simp only [AllOf, s1, Stop.RetOk]; exact ⟨rfl, trivial⟩) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [s1] at hpc1
  obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [beq_iff_eq.mp r0]; rfl) hm1 ww1 rfl
    lastL (by simp only [kept] at k1 ⊢; simp_all) (by rw [v1]; exact hv)
  exact gcall hmc hpre hcf hI1 (hC1 _ _ _ hP.cur) hg1 hpc1 ((hm1.regs .rsp _ sp1).trans (ptr0 rfl))
    ((hm1.regs .rdi _ di1).trans (eval_ptr rfl 688)) ((hm1.regs .rsi _ si1).trans (eval_ptr rfl 128))
    (hm1.regs .rdx _ dx1) ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 688))

end

end

end X86.Pilot.NC5Model
