module

public import X86.Pilot.StackOpenBasis496Kit

/-!
# `stack_open::open`'s basis: into claim `c`'s lanes' loop (`h496`)

Walk `StackOpenWalksO.w496` from cut 496: `gamma`'s length (64) is nonzero; frame 72 and 40 its capacity and pointer,
RBX its end, RBP its start, R12 frame 48, R13 frame 64: cut 508 with lane 0. Only frame 40 and 72 are written
(`rk_stk`).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksO X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Into the lanes' loop.** -/
theorem h496 {C : Callees} {K k : Nat} (hp : Placed code k) : H496 C K k := by
  intro m hpre lam phi c st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have L736 : E.load 0 736 8 = BitVec.ofNat 64 64 := by
    rw [ld 736 (by decide), show G m + BitVec.ofNat 64 736 = at' (B m) 688 + BitVec.ofNat 64 16 by
      rw [aG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]]
    have := a.gLen
    unfold lenAt at this
    exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  walk_keep hp w496 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    rw [L736] at hc1
    exact absurd hc1 (by decide)
  ok_split w496_ok with kp ax bx bp r12 r13 sp m72 m104 ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG hm1 hwf ww rfl rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) :=
    hf1.mono (stk_ofG hpre (lim := [(0, 72, 80), (0, 104, 112)]) (by decide))
  have hsp : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp, bG hpre]; exact eval_ptr rfl 32
  have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w496.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl ho
  have kO : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 40 ∨ 48 ≤ o) → (o + 8 ≤ 72 ∨ 80 ≤ o) →
      word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 h3 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
    have e := frame_nat' hpre (o := o) (by omega)
    refine word_congr fun j hj => hf1 _ fun ⟨p, hp, hp1, hp2⟩ => ?_
    have hq := inRange_add fN hj
    rw [inRange_iff fN, e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  have kF : ∀ q, InRange (at' (B m) 80) 5344 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun ⟨p, hp, hp1, hp2⟩ => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := 80) (n := 5344) (by decide) (by decide)
    have e := frame_nat' hpre (o := 80) (by decide)
    rw [inRange_iff fN, e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  obtain ⟨fx1, tb1, gO1, gV, gL, gP, gW, pA, lA, pL, bG', bA, base1⟩ :=
    rk_stk hpre fx a.tb a.gO a.base hfS hk1 hsp hcf1 kF
  have hl0 := lamW_stk hpre fx a.lt hfS (o := 0) (by decide)
  rw [show at' (lamP m st.data.dmem c) 0 = lamP m st.data.dmem c from BitVec.add_zero _] at hl0
  have e728 : E.load 0 728 8 = ptrAt st.data.dmem (at' (B m) 688) := by
    rw [ld 728 (by decide)]; unfold ptrAt; rw [aG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine .done _ ⟨hpc1, fx1, tb1, a.lt, by decide, a.rw.keep (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact kO _ (by decide) (by decide) (by decide)) pL pA lA hl0, ?_, gL.trans a.gLen, gV.trans a.gam, gO1,
    ?_, ?_, ?_, ?_, ?_, ?_, base1, fun q hq hA => a.gA q (by rw [← bG']; exact hq) (by rw [← bA]; exact hA)⟩
  · refine ((reg_all hm1 kp (q := .r15) (by simp)).trans a.r15).trans ?_
    rw [pL, ← at2]
    exact (lamW_stk hpre fx a.lt hfS (o := 8) (by decide)).symm
  · rw [gW, aG hpre 72, show 32 + 72 = 104 from rfl, hw1 104 (by decide), m104]
    show E.load 0 720 8 = _
    rw [ld 720 (by decide), aG hpre]
  · rw [gP, aG hpre 40, show 32 + 40 = 72 from rfl, hw1 72 (by decide), m72]
    exact e728
  · rw [gP, show at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * 0) = ptrAt st.data.dmem (at' (B m) 688) from
      BitVec.add_zero _]
    show st1.data.regs.get64 .rbp = _
    rw [reg_of hm1 bp]; exact e728
  · rw [gP]
    show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx]
    show BinOp.apply .add .W64 (E.load 0 728 8) (BinOp.apply .shl .W64 (E.load 0 736 8) (BitVec.ofNat 64 4)) = _
    rw [L736, e728, NewCall0XChKit.shlN _ (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, at']
  · rw [Nat.zero_mul, Nat.add_zero]
    show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 r12]
    show E.load 0 80 8 = _
    rw [ld 80 (by decide), show G m + BitVec.ofNat 64 80 = at' (B m) 48 from (aG hpre 48).symm]
    exact a.rw.w48
  · rw [pA, Nat.zero_mul, Nat.add_zero]
    show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r13]
    show E.load 0 96 8 = _
    rw [ld 96 (by decide), show G m + BitVec.ofNat 64 96 = at' (B m) 64 from (aG hpre 64).symm]
    exact a.rw.w64

end

end

end X86.Pilot.StackOpenBasis
