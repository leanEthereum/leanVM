module

public import X86.Pilot.StackOpenHead155Kit
public import X86.Pilot.StackOpenWalksJ

/-!
# `stack_open::open`'s head: a stage's head (`h179`)

Walks `StackOpenWalksJ.w179z` (stage 0) and `w179o` (stage 1): the descriptor's pointer and length (null and empty
refuted by `DescAt`), the end at frame 56, the flag at 72, the squarings in R13, the accumulator 0: `At195 w s 0`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksJ X86.Code.F.Stack_open_open

@[expose] public section

theorem end128 (x : BitVec 64) : BinOp.apply .add .W64 x (BinOp.apply .shl .W64 (BitVec.ofNat 64 8)
    (BitVec.ofNat 64 4)) = x + BitVec.ofNat 64 128 := rfl

section
variable [XHost] [AllocModel]

/-- **Stage 0's head.** -/
theorem h179z {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ ch w st, At179 C K k m ch w 0 st → Eventually stepX (At195 C K k m ch w 0 0) st := by
  intro m hpre ch w st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224 := fx.r14.trans (aG hpre 192)
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 720 := fx.rbx.trans (aG hpre 688)
  have hrdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 3368 := a.rdx.trans (aG hpre 3336)
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 0 := a.rax
  have hm : Match E S179z st.data := by
    match_with using [S179z] [hrsp, hr14, hrbx, hrdx, hrax] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5424 → E.load 0 (32 + o) 8 = word st.data.dmem (at' (B m) o) := fun o ho => by
    rw [aG hpre]; exact load_eq rfl (gM.of_kept hk) (by omega)
  have hp9 : E.load 0 3368 8 = at' (B m) 432 := (ld 3336 (by decide)).trans a.desc.p0
  have hl9 : E.load 0 3376 8 = BitVec.ofNat 64 8 := (ld (3344) (by decide)).trans a.desc.l0
  walk_keep hp w179z hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    rw [hp9] at hc1
    have := atG hpre (o := 432) (by decide)
    omega
  · exfalso
    rw [hl9] at hc1
    exact absurd hc1.1 (by decide)
  have ok := w179z_ok
  simp only [ok179, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨kp, ax⟩, bx⟩, dx⟩, sp⟩, di⟩, r8⟩, r9⟩, r13⟩, r14⟩, m88⟩, m104⟩, ww⟩, rg⟩ :=
    ok
  have hfa := soG hm1 hwf ww rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hfa.mono (stk_ofG hpre (by decide))
  have hsp1 : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have hcf1 := cf_keepG hpre fx.bd.cf hfa (by decide) hm1.df hk1
  have kw : ∀ o, o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 72 ∨ 80 ≤ o ∧ o + 8 ≤ 5424 →
      word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o ho => word_keepG hfa (atG hpre (by omega)) (by omega) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega)
  have wd : ∀ o, o + 8 ≤ 5424 →
      word st1.data.dmem (at' (B m) o) = Sym.eval E (X86.Sym.loadSym w179z.S2.mem 0 (32 + o) 8) :=
    fun o ho => by rw [aG hpre]; exact hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl (by omega)
  have kd : DescAt m st1.data.dmem := by
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := a.desc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kw _ (by omega)]; exact d1
    · rw [kw _ (by omega)]; exact d2
    · rw [hfa.wordN fun i hi h => by
        obtain ⟨p, hp, h1, h2⟩ := h
        rw [atAdd, atG hpre (by omega)] at h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp only at h1 h2 <;> omega]
      exact d3
    · rw [kw _ (by omega)]; exact d4
    · rw [kw _ (by omega)]; exact d5
    · rw [hfa.wordN fun i hi h => by
        obtain ⟨p, hp, h1, h2⟩ := h
        rw [atAdd, atG hpre (by omega)] at h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp only at h1 h2 <;> omega]
      exact d6
  refine .done _ ⟨hpc1, fx.move hpre hfS hk1 hsp1 hcf1 (fun o ho => kw o (by unfold KeepO at ho; omega)) ?_ ?_,
    ⟨a.lt, a.ls, kd, by rw [kw _ (by omega)]; exact a.w48, ?_, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_⟩
  · show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx
    rw [reg_of hm1 bx, hrbx]
    exact eval_ptr rfl 720
  · show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14
    rw [reg_of hm1 r14, hr14]
    exact eval_ptr rfl 224
  · rw [wd 56 (by decide), m88]
    simp only [Sym.eval]
    rw [hp9, hl9, end128, atAdd]
    rfl
  · rw [wd 72 (by decide), m104]
    exact a.rsi
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r13]
    show E.load 0 (3384) 4 = _
    rw [load_eqN rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 (3384) = at' (B m) (3352) from
      (aG hpre (3352)).symm]
    exact a.desc.q0
  · show st1.data.regs.get64 .r9 = _
    rw [reg_of hm1 r9]
    exact hp9
  · show pair (st1.data.regs.get64 .rdi) (st1.data.regs.get64 .r8) = _
    rw [reg_of hm1 di, reg_of hm1 r8]
    simp only [stSt, List.take_zero, List.foldl_nil]
    show pair (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = 0
    decide
  · show pair (st1.data.regs.get64 .r12) (st1.data.regs.get64 .r15) = _
    rw [reg_all hm1 kp (q := .r12) (by simp), reg_all hm1 kp (q := .r15) (by simp)]
    simp only [stSt, List.take_zero, List.foldl_nil]
    exact a.base
  · rw [← a.out]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    have := a.lt
    exact kw _ (by omega)

/-- **Stage 1's head.** -/
theorem h179o {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ ch w st, At179 C K k m ch w 1 st → Eventually stepX (At195 C K k m ch w 1 0) st := by
  intro m hpre ch w st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224 := fx.r14.trans (aG hpre 192)
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 720 := fx.rbx.trans (aG hpre 688)
  have hrdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 3368 := a.rdx.trans (aG hpre 3336)
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 1 := a.rax
  have hm : Match E S179o st.data := by
    match_with using [S179o] [hrsp, hr14, hrbx, hrdx, hrax] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5424 → E.load 0 (32 + o) 8 = word st.data.dmem (at' (B m) o) := fun o ho => by
    rw [aG hpre]; exact load_eq rfl (gM.of_kept hk) (by omega)
  have hp9 : E.load 0 3392 8 = at' (B m) 304 := (ld 3360 (by decide)).trans a.desc.p1
  have hl9 : E.load 0 3400 8 = BitVec.ofNat 64 8 := (ld (3368) (by decide)).trans a.desc.l1
  walk_keep hp w179o hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    rw [hp9] at hc1
    have := atG hpre (o := 304) (by decide)
    omega
  · exfalso
    rw [hl9] at hc1
    exact absurd hc1.1 (by decide)
  have ok := w179o_ok
  simp only [ok179, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨kp, ax⟩, bx⟩, dx⟩, sp⟩, di⟩, r8⟩, r9⟩, r13⟩, r14⟩, m88⟩, m104⟩, ww⟩, rg⟩ :=
    ok
  have hfa := soG hm1 hwf ww rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hfa.mono (stk_ofG hpre (by decide))
  have hsp1 : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have hcf1 := cf_keepG hpre fx.bd.cf hfa (by decide) hm1.df hk1
  have kw : ∀ o, o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 72 ∨ 80 ≤ o ∧ o + 8 ≤ 5424 →
      word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o ho => word_keepG hfa (atG hpre (by omega)) (by omega) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega)
  have wd : ∀ o, o + 8 ≤ 5424 →
      word st1.data.dmem (at' (B m) o) = Sym.eval E (X86.Sym.loadSym w179o.S2.mem 0 (32 + o) 8) :=
    fun o ho => by rw [aG hpre]; exact hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl (by omega)
  have kd : DescAt m st1.data.dmem := by
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := a.desc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kw _ (by omega)]; exact d1
    · rw [kw _ (by omega)]; exact d2
    · rw [hfa.wordN fun i hi h => by
        obtain ⟨p, hp, h1, h2⟩ := h
        rw [atAdd, atG hpre (by omega)] at h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp only at h1 h2 <;> omega]
      exact d3
    · rw [kw _ (by omega)]; exact d4
    · rw [kw _ (by omega)]; exact d5
    · rw [hfa.wordN fun i hi h => by
        obtain ⟨p, hp, h1, h2⟩ := h
        rw [atAdd, atG hpre (by omega)] at h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp only at h1 h2 <;> omega]
      exact d6
  refine .done _ ⟨hpc1, fx.move hpre hfS hk1 hsp1 hcf1 (fun o ho => kw o (by unfold KeepO at ho; omega)) ?_ ?_,
    ⟨a.lt, a.ls, kd, by rw [kw _ (by omega)]; exact a.w48, ?_, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_⟩
  · show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx
    rw [reg_of hm1 bx, hrbx]
    exact eval_ptr rfl 720
  · show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14
    rw [reg_of hm1 r14, hr14]
    exact eval_ptr rfl 224
  · rw [wd 56 (by decide), m88]
    simp only [Sym.eval]
    rw [hp9, hl9, end128, atAdd]
    rfl
  · rw [wd 72 (by decide), m104]
    exact a.rsi
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r13]
    show E.load 0 (3408) 4 = _
    rw [load_eqN rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 (3408) = at' (B m) (3376) from
      (aG hpre (3376)).symm]
    exact a.desc.q1
  · show st1.data.regs.get64 .r9 = _
    rw [reg_of hm1 r9]
    exact hp9
  · show pair (st1.data.regs.get64 .rdi) (st1.data.regs.get64 .r8) = _
    rw [reg_of hm1 di, reg_of hm1 r8]
    simp only [stSt, List.take_zero, List.foldl_nil]
    show pair (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = 0
    decide
  · show pair (st1.data.regs.get64 .r12) (st1.data.regs.get64 .r15) = _
    rw [reg_all hm1 kp (q := .r12) (by simp), reg_all hm1 kp (q := .r15) (by simp)]
    simp only [stSt, List.take_zero, List.foldl_nil]
    exact a.base
  · rw [← a.out]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    have := a.lt
    exact kw _ (by omega)

/-- **A stage's head.** -/
theorem h179 {C : Callees} {K k : Nat} (hp : Placed code k) : H179 C K k := by
  intro m hpre ch w s st a
  have hs := a.ls
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · exact h179z hp m hpre ch w st a
  · exact h179o hp m hpre ch w st a

end

end

end X86.Pilot.StackOpenHead
