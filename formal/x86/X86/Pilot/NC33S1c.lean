module

public import X86.Pilot.NC33S1b

/-!
# `Lanes::fold`'s pool task, the `F64` arm: `F`'s last turn and the second `row`
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks

@[expose] public section

section
variable [Host]

omit [Host] in
theorem lastFr8 {m : MachineData} {p : BitVec 64}
    (h : ∃ q ∈ [((0 : Nat), 120, 128), (0, 1176, 1184)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) : FR m 120 128 p ∨ FR m 1176 1184 p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

theorem r15_add1 {E : Env} {m : MachineData} {i : Nat}
    (h : (Sym.reg .r15).eval E = BitVec.ofNat 64 (2 * mI m i)) :
    (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval E = BitVec.ofNat 64 (2 * mI m i + 1) := by
  show BinOp.apply .add .W64 ((Sym.reg .r15).eval E) (BitVec.ofNat 64 1) = _
  rw [h, lit_add1]

/-- **The last turn of `F`'s loop over `F64`**: past the lane's end to `row`, or to the read. -/
theorem sA3L {k : Nat} (hp : Placed code k) (hrow8 : Spec (Labels.label row8L) WhirRow8.Pre WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P182 k m i 7 st) :
    Eventually (step1 Host.exe) (fun st' => P201 k m i st' ∨ P186 k m i 7 st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 201)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 201)).toBitVec
  have hm : Match E (SA3 7) st.data := envJ hpre hP.as.rsp _ ⟨hP.rax, trivial⟩
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl8 m i).2) hP.r12
  have hrc := wA3L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold row8Call at hrc
  ok_split hrc with sp0 cx0 r150 dx0 si0 di0 kp0 w0 ww0
  ok_split wA3L_1 with cx1 sp1 ax1 kp1 m1 rg1
  refine walk_then hp wA3L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hz := f8_oor (hnc.mp hc1.1)
    have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
    have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wA3L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
    refine Eventually.mono (row8Tail hrow8 hpre hP.as hP.xs hP.fs (hf1.mono fun p h => lastFr8 h) ?_ hpc1
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
      (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 152 (by decide)).trans hP.as.w152))
      ((hm1.regs .rsi _ si0).trans ((hl 144 (by decide)).trans hP.as.w144))
      ((hm1.regs .rdx _ dx0).trans ((hl 136 (by decide)).trans hP.as.w136))
      ((hm1.regs .rcx _ cx0).trans (r15_add1 hP.r15))) fun _ h => .inl h
    rw [hw _ (by decide), w0, hz]; rfl
  · have hin : cI m i + 7 < (fl8 m i).2.toNat := by
      have h : (ncS 7 .r12).eval E = false := hc1.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax1,
      (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.xs, hd ▸ hP.fs⟩

/-- **The last read of `F` over `F64`**, then `row`. -/
theorem sB3L {k : Nat} (hp : Placed code k) (hrow8 : Spec (Labels.label row8L) WhirRow8.Pre WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P186 k m i 7 st) :
    Eventually (step1 Host.exe) (P201 k m i) st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + 7)), 8)]
    (fun _ => 0) (Host.addrOf (k + 201)).toBitVec
  obtain ⟨hwf, hm, e0⟩ := envB3 hpre hP (Host.addrOf (k + 201)).toBitVec
  obtain ⟨hmF, -⟩ := mapF hpre hP.as.bs.fix.kept
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word st.data.dmem (Fb m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hrc := wB3L_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold row8Call at hrc
  ok_split hrc with sp0 cx0 r150 dx0 si0 di0 kp0 w0 ww0
  refine walk_then hp wB3L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
  have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wB3L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine row8Tail hrow8 hpre hP.as hP.xs hP.fs (hf1.mono fun p h => lastFr8 h) ?_ hpc1
    ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
    (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 152 (by decide)).trans hP.as.w152))
    ((hm1.regs .rsi _ si0).trans ((hl 144 (by decide)).trans hP.as.w144))
    ((hm1.regs .rdx _ dx0).trans ((hl 136 (by decide)).trans hP.as.w136))
    ((hm1.regs .rcx _ cx0).trans (r15_add1 hP.r15))
  rw [hw _ (by decide), w0, e0]

end

end

end X86.Pilot.NC33Model
