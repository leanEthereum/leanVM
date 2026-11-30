module

public import X86.Pilot.WitPH119
public import X86.Pilot.WitPHMalloc
public import X86.Pilot.WitPHWalk
public import X86.Pilot.WitPWalks02

/-!
# `Witness::prove`'s head: the weights' block (walks `w150`, `w152`, cut 150 to the loop's head 162)

Walk `w150`, `malloc(25600)` by libc's contract (`mlCall`), walk `w152` (the null check, the block at frame 24, R15
its first weight's high word, `lanes`' pointer and length in R12 and R13, RBX zero, R14 one).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2 run_ok)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Cut 162 at turn 0** from `malloc`'s return and walk `w152`. -/
theorem h162_of {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 st3 : MachineState} (a : H150 C R K k m seg rl st) (h : CS m 8 st st1)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 stack st1.data))
    (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r)
    (hr0 : reg st2.data .rax ≠ 0) (hF : Fresh st1.data.dmem st2.data.dmem (reg st2.data .rax) 25600)
    (hAd : Adds st1.data.dmem st2.data.dmem (reg st2.data .rax) 25600) (hw : WS m 56 8 st2 st3)
    (hpc3 : st3.pc = Host.addrOf (k + 162)) (rbx3 : st3.data.regs.get64 .rbx = 0#64)
    (r12 : st3.data.regs.get64 .r12 = fw m st2.data.dmem 3048)
    (r13 : st3.data.regs.get64 .r13 = fw m st2.data.dmem 3056) (r14 : st3.data.regs.get64 .r14 = 1#64)
    (r15 : st3.data.regs.get64 .r15 = reg st2.data .rax + 8#64)
    (w24 : fw m st3.data.dmem 24 = reg st2.data .rax)
    (rbp3 : st3.data.regs.get64 .rbp = st2.data.regs.get64 .rbp) :
    H162 C R K k m seg rl 0 st3 := by
  have bd := a.hk.bd
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  have bd2 := hcBody hK hpre bd h hx hsp2 hf hlv hcf2
  have sep2 := hcSep hK hpre h hx hf a.hk.sep
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st3.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    (hwFw hK hpre hw h2 (.inr (by omega))).trans (hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega)))
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st3.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hwOwn hK hpre hw (by omega) (.inr (by omega)) (hcOwn hK hpre bd h hx hf hk hlv (by omega) h2 (.inr (by omega)) hO)
  have hps2 := hcPsSame hK hpre bd a.hk.sep h hx hf
  have hps3 := hwPs hK hpre sep2 hw
  have sg := a.hk.seg
  have rlv := a.hk.rl
  have lnv : OwnV m st.data.dmem (at' (B m) 3040) (eqL rl) := a.kp.lanes
  have ptv : OwnV m st.data.dmem (at' (B m) 59456) ((instOf m).drop 4 ++ seg) := a.kp.point
  rw [aG] at sg rlv lnv ptv
  have hnone : ∀ i < 25600, st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none := hF.2.1
  refine ⟨hpc3, ⟨hwBody hK hpre bd2 hw, hwSep hK hpre hw sep2, a.hk.sgL, a.hk.rlL, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      FsZ.keep hps3 (FsZ.keep hps2 a.hk.fz),
      onp_keep (psb_trans hps2 hps3) (fun o ho => by
        rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide) (by decide)) a.hk.onp⟩,
      hwTr hK hpre sep2 hw (hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr),
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by decide, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => absurd hi (by omega), r14, ?_, ?_, ?_, ?_⟩,
    rbx3⟩
  · rw [aG]; exact own _ _ (by decide) (by decide) sg
  · rw [aG]; exact own _ _ (by decide) (by decide) rlv
  · exact (kf 32 (by decide) (by decide)).trans a.hk.sg
  · exact (kf 552 (by decide) (by decide)).trans a.hk.sl
  · exact (kf 80 (by decide) (by decide)).trans a.hk.args.ps
  · exact (kf 336 (by decide) (by decide)).trans a.hk.args.self
  · exact (kf 184 (by decide) (by decide)).trans a.hk.args.depth
  · exact (kf 136 (by decide) (by decide)).trans a.hk.args.seg
  · exact (kf 160 (by decide) (by decide)).trans a.hk.args.inst
  · exact (kf 208 (by decide) (by decide)).trans a.hk.args.cmp
  · exact (kf 192 (by decide) (by decide)).trans a.hk.args.cmn
  · exact rbp3.trans ((hcs2 .rbp rfl).trans ((hcs1 .rbp rfl).trans a.hk.rbp))
  · exact (kf 544 (by decide) (by decide)).trans a.kp.o544
  · exact (kf 536 (by decide) (by decide)).trans a.kp.t536
  · show OwnV m st3.data.dmem (at' (B m) 3040) _
    rw [aG]; exact own _ _ (by decide) (by decide) lnv
  · rw [← a.kp.mu]
    show esAt st3.data.dmem (at' (B m) 33856) 16 = esAt st.data.dmem (at' (B m) 33856) 16
    rw [aG]
    refine StackOpenHead.esAt_congr fun o ho => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hwWord hK hpre hw (by omega) (.inr (by omega))).trans
      (hcWord hK hpre bd h hx hf (by omega) (by omega) (.inr (by omega)))
  · show OwnV m st3.data.dmem (at' (B m) 59456) _
    rw [aG]; exact own _ _ (by decide) (by decide) ptv
  · rw [w24]; exact hr0
  · rw [w24, hwLive hK hpre hw]; exact hAd.1
  · rw [w24]; exact hF.2.2.1.of_kept hw.k1
  · rw [w24]; exact hF.1
  · rw [w24]; exact hF.2.2.2
  · rw [w24]; exact fun i hi => bd_gone bd (none_of_kept h.k1 (hnone i hi))
  · show st3.data.regs.get64 .r12 = _
    rw [r12]
    exact (hwFw hK hpre hw (by decide) (.inr (by decide))).symm
  · show st3.data.regs.get64 .r13 = _
    rw [r13]
    exact (hwFw hK hpre hw (by decide) (.inr (by decide))).symm
  · show st3.data.regs.get64 .r15 = _
    rw [r15, w24]
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 3040 (by decide) (by decide)) (kf 3048 (by decide) (by decide)),
      vb_fw (kf 59456 (by decide) (by decide)) (kf 59464 (by decide) (by decide)), w24]
    have hm' : ∀ r ∈ [vb st.data.dmem (ab m 59456), vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem, r.2 ≠ 0 →
        Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
      intro r hr
      simp only [old, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact vecAt_map a.kp.point.1
      · exact vecAt_map a.kp.lanes.1
      · exact vecAt_map a.hk.seg.1
      · exact vecAt_map a.hk.rl.1
    exact (ownB_alloc hpre bd a.hk.sep a.tr.2 h.k1 a.ob hm' hnone hps2).keep hps3

/-- **The weights' block** (150 to 162, turn 0). -/
theorem s150 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) :
    HStep C R K (H150 C R K k) fun m seg rl => H162 C R K k m seg rl 0 := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 152)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S150 st.data := by match_with using [S150] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w150 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w150_ok with cs kp di sp l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide)) (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 25600 := reg_of hm1 di
  refine mlCall hK hml hpre bd h (by rw [hdi]; decide) hpc1
    fun st2 hpc2 hsp2 hf hk hlv hcf2 hcs2 hr0 hF h16 hAd => ?_
  rw [hdi, show (BitVec.ofNat 64 25600).toNat = 25600 from rfl] at hF hAd
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  have bd2 := hcBody hK hpre bd h hx hsp2 hf hlv hcf2
  have sep2 := hcSep hK hpre h hx hf a.hk.sep
  have kf2 : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega))
  -- walk `w152`
  obtain ⟨gM2, gN2, -⟩ := bd_stk hpre (by omega) bd2 (b := G m) (n := 87936) (by omega) (by omega)
  let E2 := Env.ofMachine st2.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 162)).toBitVec
  have hwf2 : E2.WF := by env_with [⟨gM2, gN2⟩] [hg, h0, h8, a1, a2]
  have hrsp2 : st2.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd2.rsp.trans hBG
  have hm2 : Match E2 S152 st2.data := by match_with using [S152] [hrsp2] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w152 hwf2 hpc2 hm2 as st3 hm3 hc3 hpc3
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, E2, BinOp.apply, low_W64, ext_W64] at hc3
    exact hr0 hc3
  ok_split w152_ok with cs0 kp0 sp0 m0 rg0 kp1 rbx1 sp1 r12 r13 r14 r15 l56 ww1 rg1
  have hw : WS m 56 8 st2 st3 :=
    ⟨((reg_of hm3 sp1).trans (eval_ptr rfl 32)).trans hBG.symm, hm3.kept hwf2,
      hm3.sameOutside_range hwf2 ww1 (r := 0) (sz := 87936) (lo := 56) (hi := 64) rfl (gN2.mono (by decide))
        (by decide), hm3.df, by decide, by decide⟩
  have hld2 : ∀ o, o + 8 ≤ 87936 → E2.load 0 o 8 = word st2.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM2 ho
  have w24 : fw m st3.data.dmem 24 = reg st2.data .rax := by
    unfold fw; rw [aG]
    rw [hm3.word hwf2 (r := 0) (by rw [rg1]; rfl) rfl (by decide), l56]
    rfl
  refine .done _ (h162_of hK hpre a h hsp2 hf hk hlv hcf2 hcs2 (fun q hq => reg_cs hm1 cs hq) hr0 hF hAd hw hpc3
    (reg_of hm3 rbx1) ?_ ?_ (reg_of hm3 r14) ?_ w24 (reg_all hm3 kp1 (by simp)))
  · refine (reg_of hm3 r12).trans ?_
    show E2.load 0 3080 8 = _
    rw [hld2 3080 (by decide)]; unfold fw; rw [aG]
  · refine (reg_of hm3 r13).trans ?_
    show E2.load 0 3088 8 = _
    rw [hld2 3088 (by decide)]; unfold fw; rw [aG]
  · refine (reg_of hm3 r15).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st2.data.regs.get64 .rax) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _

end

end

end X86.Pilot.WitPHead
