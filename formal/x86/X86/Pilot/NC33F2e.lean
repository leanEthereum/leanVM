module

public import X86.Pilot.NC33F2d

/-!
# `Lanes::fold`'s pool task, the `F128` arm: `G`'s loop's turns and the chunk's end

`sA2`, `sB2`: a turn of `G`'s loop at `j < 7`; `sA2L`, `sB2L`: the last turn and the store (`tail2`), to the next
chunk's head or the exit.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks

@[expose] public section

section
variable [Host]

/-- The task loop's test: chunk `i + 1` is not the end. -/
theorem tc_iff {m : MachineData} {i : Nat} (hi : i < eOf m) {E : Env} {x : Sym}
    (hx : x.eval E = BitVec.ofNat 64 i) (h208 : (Sym.load 0 208 8).eval E = m.regs.get64 .rdx) :
    (tcS x).eval E = true ↔ i + 1 ≠ eOf m := by
  have h64 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  unfold tcS
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne]
  show BinOp.apply .add .W64 (x.eval E) (BitVec.ofNat 64 1) ≠ (Sym.load 0 208 8).eval E ↔ _
  rw [hx, h208, lit_add1]
  unfold eOf at *
  constructor
  · intro h he
    refine h (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact he
  · intro h he
    rw [← he] at h
    simp only [BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    exact h rfl

/-- **The `F128` chunk's store**: from a store leaf, the next head or the exit. -/
theorem tail2 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hA : AF m i st)
    (hrd : RD m i st.data.dmem) (hgs : GS m i 7 st.data.dmem) (hr8 : st.data.regs.get64 .r8 = lnP m)
    {R : List (BitVec 64 × Nat)} {o : Nat} (hR0 : R[0]? = some (Fb m, 1280)) (hRo : R[o]? = some (outE m i, 128))
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) {S : SState}
    (hm : Match (Env.ofMachine st.data R (fun _ => 0) 0) S st'.data) {v0 v1 : Sym}
    (hok : storeOk S o (.load 0 184 8) (out2 v0 v1) = true) (hww : writesWithin S [(0, 336, 352), (o, 0, 128)] = true)
    (hrg : S.regions[o]? = some 128) (hv0 : v0.eval (Env.ofMachine st.data R (fun _ => 0) 0) = (gE m i 7).1)
    (hv1 : v1.eval (Env.ofMachine st.data R (fun _ => 0) 0) = (gE m i 7).2) :
    (st'.pc = Host.addrOf (k + 23) → (tcS (.load 0 184 8)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = true →
      H23 k m (i + 1) st') ∧
    (st'.pc = Host.addrOf (k + 285) → (tcS (.load 0 184 8)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = false →
      EX k m st') := by
  obtain ⟨hmF, -⟩ := mapF hpre hA.bs.fix.kept
  obtain ⟨-, -, hnw⟩ := outC hpre hA.bs.ge hA.bs.lt
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (Env.ofMachine st.data R (fun _ => 0) 0) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) hR0 hmF ho
  unfold storeOk at hok
  ok_split hok with hsp hsi hkp hout
  have hf : SameOutside st.data.dmem st'.data.dmem (fun a => FR m 336 352 a ∨ InRange (outE m i) 128 a) :=
    (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ =>
      fr_out hR0 hRo hnw ⟨p, hp, b, sz, by simpa only [Env.ofMachine_regions] using hb, h1, h2⟩
  have hv : ∀ e < 8, ∀ c < 2, word st'.data.dmem (outE m i + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i e c :=
    outVal2 hA.nstk (fun w hw => by
      rw [hm.word hwf (r := o) (sz := 128) hrg hRo (by omega)]
      exact congrArg _ (beq_iff_eq.mp (List.all_eq_true.mp hout w (List.mem_range.mpr hw)))) hl hrd hgs hv0 hv1
  have hkr : ∀ q ∈ [Reg64.rbp, .r8], st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  obtain ⟨hF, hC, hD, hW⟩ := close hpre hA.bs hf (fun p hp => hp.imp (fun h => by unfold FR at *; omega) id)
    (hkr .rbp (by simp)) hm.df (hm.kept hwf) hv
  have h184 := (hl 184 (by decide)).trans hA.bs.w184
  have h208 := (hl 208 (by decide)).trans hA.bs.cst.c208
  have htc := tc_iff hA.bs.lt h184 h208
  constructor
  · intro hpc hc
    have hne := htc.mp hc
    have hlt := hA.bs.lt
    refine ⟨hpc, by have := hA.bs.ge; omega, by omega, ?_, (hkr .r8 (by simp)).trans hr8,
      (hm.regs .rsp _ hsp).trans (eval_ptr hR0 128), hF, hC, hD, hW⟩
    rw [hm.regs .rsi _ hsi]
    show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval _) (BitVec.ofNat 64 1) = _
    rw [h184, lit_add1]
  · intro hpc hc
    have he : i + 1 = eOf m := by
      have := mt htc.mpr (by rw [hc]; decide)
      omega
    exact ⟨hpc, hF, he ▸ hD, he ▸ hW⟩

/-- **A turn of `G`'s loop**: past the lane's end, a zero coefficient; else to the read. -/
theorem sA2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P130 k m i j st) :
    Eventually (step1 Host.exe) (fun st' => P130 k m i (j + 1) st' ∨ P134 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA2_some hj
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hok
  unfold a2Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 cx0 kp0 wa0 wb0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 si1 sp1 kp1 m1
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA2 hpre hP.af.bs 0
  have hm : Match E (SA2 j) st.data := matchA2 hpre hP.af hP.rax hP.rcx 0
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl m i).2) hP.r15
  refine walk_then hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · rw [c0] at hcs
    rw [s0] at hpc1
    have hz := gE_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 224 + 16 * j, 240 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (224 + 16 * j) (240 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax0, hm1.regs .rcx _ cx0, (hkr .r8 (by simp)).trans hP.r8,
      rd_keep hpre hP.rd hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
      gs_succ (gs_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
    · rw [hw1 _ (by omega), wa0, hz]; rfl
    · rw [hw1 _ (by omega), wb0, hz]; rfl
  · rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (gl m i).2.toNat := by
      have h : (ncS j .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    simp only [beq_iff_eq] at h2 h3
    refine ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ h2, hm1.regs .rcx _ h3,
      (hm1.regs .r8 _ (beq_iff_eq.mp (List.all_eq_true.mp h4 .r8 (by simp)))).trans hP.r8,
      (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **A read of `G`.** -/
theorem sB2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P134 k m i j st) : Eventually (step1 Host.exe) (P130 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB2_some hj
  unfold b2Leaf at hok
  ok_split hok with s0 rg sp ax cx kp w0 w1 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16),
    (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfB2 hpre hP.af.bs hP.af.nstk hP.hin 0
  have hm : Match E (SB2 j) st.data := matchB2 hpre hP.af hP.rbx hP.rsi hP.rax hP.rcx 0
  obtain ⟨e0, e1⟩ := elemWG hpre hP.af hP.hin 0
  refine walk_then hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 224 + 16 * j, 240 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (224 + 16 * j) (240 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax, hm1.regs .rcx _ cx, (hkr .r8 (by simp)).trans hP.r8,
    rd_keep hpre hP.rd hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
    gs_succ (gs_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
  · rw [hw1 _ (by omega), w0, e0]
  · rw [hw1 _ (by omega), w1, e1]

/-- **The last turn of `G`'s loop**: past the lane's end, the store; else to the read. -/
theorem sA2L {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P130 k m i 7 st) :
    Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st' ∨ P134 k m i 7 st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA2 hpre hP.af.bs 0
  have hm : Match E (SA2 7) st.data := matchA2 hpre hP.af hP.rax hP.rcx 0
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl m i).2) hP.r15
  have h0 := wA2L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  ok_split wA2L_2 with si1 cx1 ax1 sp1 kp1 m1 rg1
  refine walk_then hp wA2L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inl ?_)), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have hz := gE_oor (hnc.mp hcs.2.1)
    exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl) (by rw [hz]; rfl)).1 hpc1 hcs.1
  · have hz := gE_oor (hnc.mp hcs.2.1)
    exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl) (by rw [hz]; rfl)).2 hpc1 hcs.1
  · have hin : cI m i + 7 < (gl m i).2.toNat := by
      have h : (ncS 7 .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax1, hm1.regs .rcx _ cx1, (hkr .r8 (by simp)).trans hP.r8,
      (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **The last read of `G`**, the store. -/
theorem sB2L {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P134 k m i 7 st) : Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + 7)), 16),
    (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfB2 hpre hP.af.bs hP.af.nstk hP.hin 0
  have hm : Match E (SB2 7) st.data := matchB2 hpre hP.af hP.rbx hP.rsi hP.rax hP.rcx 0
  obtain ⟨e0, e1⟩ := elemWG hpre hP.af hP.hin 0
  have h0 := wB2L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  refine walk_then hp wB2L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0 e1).1 hpc1 hcs.1
  · exact (tail2 hpre hP.af hP.rd hP.gs hP.r8 rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0 e1).2 hpc1 hcs.1

end

end

end X86.Pilot.NC33Model
