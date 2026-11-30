module

public import X86.Pilot.WitPHEqt
public import X86.Pilot.WitPHOwnKit
public import X86.Pilot.WitPWalks01
public import X86.Cfg.Tac2
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s head: `lanes = eq_table(r_lane)` (walk `w84`, cut 84 to 90)

Walk `w84` (the segment's pointer and length into R15 and R12, `eq_table`'s arguments: the slot at frame 3040,
`r_lane`'s pointer and length), then `eq_table` by its contract (`eqtCall`), the vectors and frame words kept
(`hcOwn`, `hcFw`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`eq_table(r_lane)`** (84 to 90). -/
theorem s84 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {D : Nat}
    (hD : D + 200 ≤ K) (heq : Spec (Labels.label eqtL) (EqTab.Pre D) (EqTab.Post D))
    (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32) : HStep C R K (At84 C R K k) (H90 C R K k) := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) a.bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 90)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans hBG
  have hm : Match E S84 st.data := by match_with using [S84] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w84 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w84_ok with kp dx si di sp r12 r15 l24 ww rg
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide)) (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  -- `r_lane`'s vector
  obtain ⟨rV, rE, rF⟩ := a.rl
  rw [aG] at rV rE rF
  simp only [Nat.reduceAdd] at rV rE rF
  have hlen : lenAt st.data.dmem (G m + BitVec.ofNat 64 840) = 5 := by
    have e1 : rl.length = 5 := a.rlL
    rw [← e1, ← rE]; simp [vecE, esAt]
  have hcap0 : capAt st.data.dmem (G m + BitVec.ofNat 64 840) ≠ 0 := by have := rV.le; omega
  obtain ⟨-, -, bM, bN, bG, -⟩ := rV.own hcap0
  have h80 : 16 * 5 ≤ capAt st.data.dmem (G m + BitVec.ofNat 64 840) * 16 := by have := rV.le; omega
  have hsi : EqTableSerial.rP st1.data = ptrAt st.data.dmem (G m + BitVec.ofNat 64 840) := by
    unfold EqTableSerial.rP ptrAt
    refine (reg_of hm1 si).trans ?_
    rw [show (Sym.load 0 848 8).eval E = E.load 0 848 8 from rfl, hld 848 (by decide), BitVec.add_assoc,
      ← BitVec.ofNat_add]
  have hdx : EqTableSerial.nOf st1.data = 5 := by
    unfold EqTableSerial.nOf
    rw [show reg st1.data .rdx = _ from reg_of hm1 dx, show (Sym.load 0 856 8).eval E = E.load 0 856 8 from rfl,
      hld 856 (by decide), ← hlen]
    unfold lenAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hdi : EqTableSerial.outOf st1.data = G m + BitVec.ofNat 64 3072 := (reg_of hm1 di).trans (eval_ptr rfl 3072)
  have hrF : ∀ i < 16 * 5, m.dmem.get? (EqTableSerial.rP st1.data + BitVec.ofNat 64 i) = none ∨
      PsBlocks m (EqTableSerial.rP st1.data + BitVec.ofNat 64 i) := fun i hi => by
    rw [hsi]; exact rF hcap0 i (by omega)
  have hrS : ∀ i < 16 * 5, st1.data.dmem.get? (EqTableSerial.rP st1.data + BitVec.ofNat 64 i) =
      st.data.dmem.get? (EqTableSerial.rP st1.data + BitVec.ofNat 64 i) := fun i hi =>
    hf1 _ fun hx => WitPHead.fresh_stk hK hpre (hrF i hi)
      (stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hx)
  have hrA : Apart (EqTableSerial.rP st1.data) (16 * 5) (Stack K m).1 (Stack K m).2 := by
    have hs1 := gm.s1
    have hs2 := gm.s2
    exact freshApart hK hpre (n := 16 * 5) (b := (Stack K m).1) (k := (Stack K m).2) (by decide) (by omega) hrF
      (by omega) (by omega)
  refine eqtCall hK hD heq hpre a.bd h (by decide) (by decide) hdi hdx (by decide) (by decide)
    (by rw [hsi]; exact (bM.of_kept h.k1).mono h80) (by rw [hsi]; exact bN.mono h80)
    (by rw [hsi]; exact bG.mono h80 (Nat.le_refl _))
    hrA hz hpc1
    fun st2 hpc2 hsp2 hf hk hlv hcf2 hcs2 hO hFr => ?_
  have hx : CXOk K 3072 24 (stack + D + 176) := ⟨by decide, by decide, by omega⟩
  have kf : ∀ x, 32 + x + 8 ≤ 3072 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx' =>
    hcFw hK hpre a.bd h hx hf (by omega) (by omega) (.inl hx')
  have kr : ∀ q, q ∈ [Reg64.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] →
      st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 kp hq
  have hcsR : ∀ q, calleeSaved q = true → q ∈ [Reg64.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] →
      st2.data.regs.get64 q = st.data.regs.get64 q := fun q h1 h2 => (hcs2 q h1).trans (kr q h2)
  have sg := a.seg
  rw [aG] at sg
  refine .done _ ⟨hpc2, ⟨hcBody hK hpre a.bd h hx hsp2 hf hlv hcf2, hcSep hK hpre h hx hf a.sep, a.sgL, a.rlL,
    ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      FsZ.keep (hcPsSame hK hpre a.bd a.sep h hx hf) a.fz,
      onp_keep (hcPsSame hK hpre a.bd a.sep h hx hf) (fun o ho => by
        rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)) a.onp⟩,
      hcTr hK hpre a.bd a.sep h hx hf hk hlv a.tr, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [aG]; exact hcOwn hK hpre a.bd h hx hf hk hlv (by decide) (by decide) (.inl (by decide)) sg
  · rw [aG]; simp only [Nat.reduceAdd]
    exact hcOwn hK hpre a.bd h hx hf hk hlv (by decide) (by decide) (.inl (by decide)) ⟨rV, rE, rF⟩
  · exact (kf 32 (by decide)).trans a.sg
  · exact (kf 552 (by decide)).trans a.sl
  · exact (kf 80 (by decide)).trans a.args.ps
  · exact (kf 336 (by decide)).trans a.args.self
  · exact (kf 184 (by decide)).trans a.args.depth
  · exact (kf 136 (by decide)).trans a.args.seg
  · exact (kf 160 (by decide)).trans a.args.inst
  · exact (kf 208 (by decide)).trans a.args.cmp
  · exact (kf 192 (by decide)).trans a.args.cmn
  · exact (hcsR .rbp rfl (by simp)).trans a.rbp
  · exact (hcsR .rbx rfl (by simp)).trans a.rbx
  · exact (hcsR .r13 rfl (by simp)).trans a.r13
  · refine (hcs2 .r15 rfl).trans ((reg_of hm1 r15).trans ?_)
    rw [show (Sym.load 0 824 8).eval E = E.load 0 824 8 from rfl, hld 824 (by decide), kf 792 (by decide)]
    unfold fw; rw [aG]
  · refine (hcs2 .r12 rfl).trans ((reg_of hm1 r12).trans ?_)
    rw [show (Sym.load 0 832 8).eval E = E.load 0 832 8 from rfl, hld 832 (by decide), kf 800 (by decide)]
    unfold fw; rw [aG]
  · have e : esAt st1.data.dmem (EqTableSerial.rP st1.data) 5 = rl := by
      rw [← rE, StackOpenHead.esAt_congr (d := st.data.dmem) fun o ho => word_congr fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrS (o + j) (by omega)]
      unfold vecE
      rw [hsi, hlen]
    rw [← e]
    show OwnV m st2.data.dmem (at' (B m) 3040) _
    rw [aG]
    simp only [Nat.reduceAdd]
    exact hO
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)]
    show OwnB _ _ _ [vb st2.data.dmem (at' (B m) 3040)]
    rw [aG m 3040]
    have hm : ∀ r ∈ ([] : List (BitVec 64 × Nat)) ++ old m st.data.dmem, r.2 ≠ 0 →
        Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
      intro r hr
      simp only [old, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact vecAt_map a.seg.1
      · exact vecAt_map a.rl.1
    exact ownB_alloc hpre a.bd a.sep a.tr.2 h.k1 (OwnB.nil _ _ _) hm hFr (hcPsSame hK hpre a.bd a.sep h hx hf)

end

end

end X86.Pilot.WitPHead
