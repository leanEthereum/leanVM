module

public import X86.Pilot.NC3BodyS152Walks
public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodyKit2

/-!
# `product::polynomial`'s pool task (`New_call_3`): a step's positions

Step `z`'s head (152) to its first `embed_run`'s (168): `js = row_positions(r, 8 z)` to frame words 256 to 288
(`PosD`), `js[0]` to 208 (`s152`).
-/

namespace X86.Pilot.NC3BodyS152

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS152Walks

@[expose] public section

/-- The walk's positions: `js[0] + 64 c`. -/
theorem pS_eval [Labels] {E : Env} {r z : Nat} (h : (Sym.reg .rax).eval E = BitVec.ofNat 64 (jsN r z 0)) :
    ∀ c, (pS c).eval E = BitVec.ofNat 64 (jsN r z c)
  | 0 => h
  | c + 1 => by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) ((pS c).eval E) = _
    rw [pS_eval h c]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add]
    congr 1
    unfold jsN
    omega

variable [AllocModel] [XHost]

/-- **Step `z`'s positions**: from its head to its first `embed_run`'s. -/
theorem s152 {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} : S152 k BP := by
  intro m hpre _ i j d0 sp bp r z st hH
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.kr.kt.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SPos st.data := by match_auto using [SPos, fr] [hI.rsp, hI.fx.rbp]
  ok_split wPos_ok with hf hr15 hkp h208 hpos hww hrg
  unfold kp at hkp
  walk_leaves hp wPos hwf hH.pc hm []
  unfold frOk at hf
  ok_split hf with hsp hbp
  have hf1 := frW hm' hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hX1 : ∀ p, limF m [(0, 208, 216), (0, 256, 296), (0, 320, 360)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 208, 216), (0, 256, 296), (0, 320, 360)]) (by decide) (by decide)
    (by decide)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wPos.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have kw : ∀ o, limAv [(0, 208, 216), (0, 256, 296), (0, 320, 360)] o (o + 8) = true → o + 8 ≤ 35584 →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
    fw_keep hpre hf1 h2 fun p hp => limF_av h1 p hp
  have hbk := bk_keep hpre hH.kr.kt.bk hf1 (fun q h => .inl (hX1 q h)) (fun q h _ => hA1 q h)
    ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
  have hacc := acc_keep hH.kr.acc hH.kr.kt.bk.snb.nw hf1 fun q h hs => by
    obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.snb.fresh b hb)
  have hrax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (jsN r z 0) := hH.rax
  refine .done _ ⟨hpc', ⟨kr_of hH.kr hbk (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide)) hacc,
    hH.lr, hH.lz, (kw 192 (by decide) (by decide)).trans hH.w192, (kw 200 (by decide) (by decide)).trans hH.w200,
    by rw [hW 208 (by decide), h208]; exact hrax, fun c hc => ?_⟩, by decide, reg_of hm' hr15,
    by rw [hkp' .r12 (by simp), hH.r12], (kw 104 (by decide) (by decide)).trans hH.w104,
    fun _ h => absurd h (Nat.not_lt_zero _),
    bitsT_keep hH.bits (.inl (by have := hH.lr; have := hH.lz; omega)) hH.kr.kt.bk.bnb.nw hf1 fun q h hs => by
      obtain ⟨b, hb, rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.bnb.fresh b hb)⟩
  rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hpos c (List.mem_range.mpr hc))]
  exact pS_eval hrax c

end

end X86.Pilot.NC3BodyS152
