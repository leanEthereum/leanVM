module

public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.NC3BodyWalks2

/-!
# `product::polynomial`'s pool task (`New_call_3`): a row's head

Row `r`'s head (145) to its first step's (152) (`s145`).
-/

namespace X86.Pilot.NC3BodySteps4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyWalks2

@[expose] public section

variable [AllocModel] [XHost]

/-- **Row `r`'s head**: its counters, to step 0's head. -/
theorem s145 {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} : S145 k BP := by
  intro m hpre _ i j d0 sp bp r st hH
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.kr.kt.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SH st.data := by match_auto using [SH, fr] [hI.rsp, hI.fx.rbp]
  ok_split wH_ok with hf hrcx hkp h192 h104 h200 hww hrg
  unfold kp at hkp
  walk_leaves hp wH hwf hH.pc hm []
  unfold frOk at hf
  ok_split hf with hsp hbp
  have hf1 := frW hm' hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hX1 : ∀ p, limF m [(0, 104, 112), (0, 192, 208)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 104, 112), (0, 192, 208)]) (by decide) (by decide) (by decide)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .rax], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wH.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have kw : ∀ o, limAv [(0, 104, 112), (0, 192, 208)] o (o + 8) = true → o + 8 ≤ 35584 →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
    fw_keep hpre hf1 h2 fun p hp => limF_av h1 p hp
  have hbk := bk_keep hpre hH.kr.kt.bk hf1 (fun q h => .inl (hX1 q h)) (fun q h _ => hA1 q h)
    ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
  have hacc := acc_keep hH.kr.acc hH.kr.kt.bk.snb.nw hf1 fun q h hs => by
    obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.snb.fresh b hb)
  refine .done _ ⟨hpc', kr_of hH.kr hbk (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide)) hacc,
    hH.lr, by decide, (hkp' .rax (by simp)).trans hH.rax, (hkp' .r12 (by simp)).trans hH.r12,
    by rw [hW 104 (by decide), h104]; rfl, ?_, by rw [hW 200 (by decide), h200]; exact hH.rax,
    bitsT_keep hH.bits (.inl (by have := hH.lr; omega)) hH.kr.kt.bk.bnb.nw hf1 fun q h hs => by
      obtain ⟨b, hb, rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.bnb.fresh b hb)⟩
  rw [hW 192 (by decide), h192]
  show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
  rw [hH.rcx, add1]

end

end X86.Pilot.NC3BodySteps4
