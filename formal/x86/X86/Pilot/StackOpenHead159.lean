module

public import X86.Pilot.StackOpenHead155Kit

/-!
# `stack_open::open`'s head: a turn's head (`h159`)

Walk `w159`: the basis element `1 << w` in R12:R15 (`b159`), `w` at frame 48, the two stage descriptors at frame
3336, RAX and RSI 0: `At179 w 0`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksA X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A turn's head.** -/
theorem h159 {C : Callees} {K k : Nat} (hp : Placed code k) : H159 C K k := by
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
  have hm : Match E S159 st.data := by
    match_with using [S159] [hrsp, hr14, hrbx, hrdx] [hG, hal, h0, h8, hGa]
  walk_keep hp w159 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w159_ok with kp ax bx cx dx si sp r12 r14 r15 m3408 m3400 m3392 m3384 m3376 m3368 m80 ww rg
  have hfa := soG hm1 hwf ww rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hfa.mono (stk_ofG hpre (by decide))
  have hsp1 : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have hcf1 := cf_keepG hpre fx.bd.cf hfa (by decide) hm1.df hk1
  have kw : ∀ o, o + 8 ≤ 48 ∨ 56 ≤ o ∧ o + 8 ≤ 3336 →
      word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o ho => word_keepG hfa (atG hpre (by omega)) (by omega) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega)
  have wd : ∀ o, o + 8 ≤ 5424 →
      word st1.data.dmem (at' (B m) o) = Sym.eval E (X86.Sym.loadSym w159.S0.mem 0 (32 + o) 8) :=
    fun o ho => by rw [aG hpre]; exact hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl (by omega)
  have wn : ∀ o, o + 4 ≤ 5424 →
      X86.wordN st1.data.dmem (at' (B m) o) 4 = Sym.eval E (X86.Sym.loadSym w159.S0.mem 0 (32 + o) 4) :=
    fun o ho => by
      rw [aG hpre]
      exact match_wordN hm1 hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl (by omega) (by decide)
  refine .done _ ⟨hpc1, fx.move hpre hfS hk1 hsp1 hcf1 (fun o ho => kw o (by unfold KeepO at ho; omega)) ?_ ?_,
    a.lt, by decide, (reg_of hm1 ax).trans rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx
    rw [reg_of hm1 bx, hrbx]
    exact eval_ptr rfl 720
  · show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14
    rw [reg_of hm1 r14, hr14]
    exact eval_ptr rfl 224
  · show (st1.data.regs.get64 .rsi).toNat % 2 = 0
    rw [reg_of hm1 si]
    rfl
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 dx]
    exact (eval_ptr rfl 3368).trans (aG hpre 3336).symm
  · rw [wd 3336 (by decide), m3368]
    exact (eval_ptr rfl 464).trans (aG hpre 432).symm
  · rw [wd 3344 (by decide), m3376]; rfl
  · rw [wn 3352 (by decide), m3384]; rfl
  · rw [wd 3360 (by decide), m3392]
    exact (eval_ptr rfl 336).trans (aG hpre 304).symm
  · rw [wd 3368 (by decide), m3400]; rfl
  · rw [wn 3376 (by decide), m3408]; rfl
  · rw [wd 48 (by decide), m80]
    exact a.rcx
  · show pair (st1.data.regs.get64 .r12) (st1.data.regs.get64 .r15) = _
    rw [reg_of hm1 r12, reg_of hm1 r15]
    show b159 (E.regs .rcx) = _
    rw [show E.regs .rcx = BitVec.ofNat 64 w from a.rcx, b159_eq a.lt]
    rfl
  · rw [← a.out]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    have := a.lt
    exact kw _ (by omega)

end

end

end X86.Pilot.StackOpenHead
