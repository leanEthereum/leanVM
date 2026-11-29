module

public import X86.Pilot.NC33S2c

/-!
# `Lanes::fold`'s pool task, the `F64` arm: `G`'s loop's turns and the chunk's end
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks

@[expose] public section

section
variable [Host]

theorem wfA4 {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hB : Bs m i st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) ret).WF := wfA2 hpre hB ret

/-- **A turn of `G`'s loop over `F64`.** -/
theorem sA4 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P245 k m i j st) :
    Eventually (step1 Host.exe) (fun st' => P245 k m i (j + 1) st' ∨ P249 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA4_some hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  unfold a4Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 kp0 wa0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 cx1 sp1 kp1 m1
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA4 hpre hP.as.bs 0
  have hm : Match E (SA4 j) st.data := matchA4 hpre hP.as hP.rax hP.rdx 0
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl8 m i).2) hP.r15
  refine walk_then hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · rw [c0] at hcs
    rw [s0] at hpc1
    have hz := g8_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rdx, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 736 + 8 * j, 744 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (736 + 8 * j) (744 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax0, (hkr .rdx (by simp)).trans hP.rdx,
      (hkr .r8 (by simp)).trans hP.r8,
      fun e he c hc => (keepF hpre hf1 (o := 480 + (16 * e + 8 * c)) (by omega) fun p hp => by
        have := hX1 p hp; unfold FR at this; omega).trans (hP.rd e he c hc),
      ws_succ (ws_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
    rw [hw1 _ (by omega), wa0, hz]; rfl
  · rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (gl8 m i).2.toNat := by
      have h : (ncS j .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hk3 : ∀ q ∈ [Reg64.rdx, .r8], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h3 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ h2, (hk3 .rdx (by simp)).trans hP.rdx,
      (hk3 .r8 (by simp)).trans hP.r8, (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **A read of `G` over `F64`.** -/
theorem sB4 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P249 k m i j st) : Eventually (step1 Host.exe) (P245 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB4_some hj
  unfold b4Leaf at hok
  ok_split hok with s0 rg sp ax kp w0 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8),
    (outE m i, 128)] (fun _ => 0) 0
  obtain ⟨hwf, hm, e0⟩ := envB4 hpre hP 0
  refine walk_then hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rdx, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 736 + 8 * j, 744 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (736 + 8 * j) (744 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax, (hkr .rdx (by simp)).trans hP.rdx,
    (hkr .r8 (by simp)).trans hP.r8,
    fun e he c hc => (keepF hpre hf1 (o := 480 + (16 * e + 8 * c)) (by omega) fun p hp => by
      have := hX1 p hp; unfold FR at this; omega).trans (hP.rd e he c hc),
    ws_succ (ws_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
  rw [hw1 _ (by omega), w0, e0]

/-- **The last turn of `G`'s loop over `F64`**: past the lane's end, the store; else to the read. -/
theorem sA4L {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P245 k m i 7 st) :
    Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st' ∨ P249 k m i 7 st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA4 hpre hP.as.bs 0
  have hm : Match E (SA4 7) st.data := matchA4 hpre hP.as hP.rax hP.rdx 0
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl8 m i).2) hP.r15
  have h0 := wA4L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  ok_split wA4L_2 with cx1 sp1 ax1 kp1 m1 rg1
  refine walk_then hp wA4L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inl ?_)), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have hz := g8_oor (hnc.mp hcs.2.1)
    exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl)).1 hpc1 hcs.1
  · have hz := g8_oor (hnc.mp hcs.2.1)
    exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl)).2 hpc1 hcs.1
  · have hin : cI m i + 7 < (gl8 m i).2.toNat := by
      have h : (ncS 7 .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rdx, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax1, (hkr .rdx (by simp)).trans hP.rdx,
      (hkr .r8 (by simp)).trans hP.r8, (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **The last read of `G` over `F64`**, the store. -/
theorem sB4L {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P249 k m i 7 st) : Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + 7)), 8),
    (outE m i, 128)] (fun _ => 0) 0
  obtain ⟨hwf, hm, e0⟩ := envB4 hpre hP 0
  have h0 := wB4L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  refine walk_then hp wB4L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0).1 hpc1 hcs.1
  · exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0).2 hpc1 hcs.1

end

end

end X86.Pilot.NC33Model
