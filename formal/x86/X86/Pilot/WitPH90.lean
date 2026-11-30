module

public import X86.Pilot.WitPH84

/-!
# `Witness::prove`'s head: `eq_table(instance[..4])` (walk `w90`, cut 90 to 96)

Walk `w90` (`instance.len() > 3`, else the `ud2`; `eq_table`'s arguments: the slot at frame 33856, the instance's
pointer, 4), then `eq_table` by its contract. The instance is read-only (`roSame`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2 run_ok)

@[expose] public section

theorem esAt_take (d : DataMem) (p : BitVec 64) {n k : Nat} (h : k ≤ n) : (esAt d p n).take k = esAt d p k := by
  unfold esAt
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

section
variable [XHost] [AllocModel]

/-- **A read-only range outside the prover state's blocks** holds the entry's bytes at a cut. -/
theorem roSame {C : Callees} {R : Rep C} {K : Nat} (hK : 32 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st : MachineState} (bd : Body K m st) {a : BitVec 64} {n : Nat} (hro : RO K m a n)
    (hb : ∀ q, InRange a n q → ¬PsBlocks m q) : ∀ q, InRange a n q → st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨tM, tN, tS, tG, tO, tP⟩ := hro
  intro q hq
  refine bd.fr q fun hw => ?_
  rcases hw with h' | h' | h' | h' | h' | h'
  · exact nb2 tO tN hpre.oN hq h'
  · exact nb2 tP tN hpre.psN hq h'
  · exact nb2 tS tN (stkR hpre hK).2.1 hq h'
  · exact nb2 tG tN base_nw hq h'
  · have := mapped_get tM hq; rw [h'] at this; exact absurd this (by decide)
  · exact hb q hq h'

/-- **`eq_table(instance[..4])`** (90 to 96). -/
theorem s90 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {D : Nat}
    (hD : D + 200 ≤ K) (heq : Spec (Labels.label eqtL) (EqTab.Pre D) (EqTab.Post D))
    (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32) : HStep C R K (H90 C R K k) (H96 C R K k) := by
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
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 96)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S90 st.data := by match_with using [S90] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hok := run_ok hpre
  have hsh := hpre.sh
  have hn9 := hsh.nLog
  have hst := hsh.stack
  unfold Shape.stackLog at hst
  have hil : ilen m = BitVec.ofNat 64 (shapeOf m).nLog := by
    unfold ilen
    rw [← hok.1]
    unfold instN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr13 : E.regs .r13 = BitVec.ofNat 64 (shapeOf m).nLog := a.r13.trans hil
  walk_keep hp w90 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hr13] at hc1
  · exfalso
    simp [CmpOp.apply] at hc1
    have hlt : (shapeOf m).nLog < 64 := by omega
    generalize (shapeOf m).nLog = n at hc1 hn9 hlt
    revert hc1 hn9
    revert hlt
    revert n
    decide +kernel
  · ok_split w90_ok with c0 k0 sp0 m0 rg0 cs kp dx si di sp l24 ww rg
    have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
      load_eq (r := 0) rfl gM ho
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
        (by decide)
    have h : CS m 8 st st1 :=
      ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
    obtain ⟨tM, tN, tS, tG, -, -⟩ := hpre.inst
    have hb : ∀ q, InRange (instP m) (16 * instN m) q → ¬PsBlocks m q := fun q hq => hpre.roB q (.inl hq)
    have h64 : 64 ≤ 16 * instN m := by rw [hok.1]; omega
    have hsame : ∀ q, InRange (instP m) (16 * instN m) q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq => by
      rw [hf1 q fun hx => nb2 tS tN (stkR hpre (by omega)).2.1 hq (stack_in hpre (by omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hx)]
      exact roSame (by omega) hpre bd hpre.inst hb q hq
    have hsi : EqTableSerial.rP st1.data = instP m := by
      unfold EqTableSerial.rP
      refine (reg_of hm1 si).trans ?_
      rw [show (Sym.load 0 192 8).eval E = E.load 0 192 8 from rfl, hld 192 (by decide)]
      have := a.hk.args.inst
      unfold fw at this
      rwa [aG] at this
    have hdx : EqTableSerial.nOf st1.data = 4 := by
      unfold EqTableSerial.nOf
      rw [show reg st1.data .rdx = _ from reg_of hm1 dx]
      rfl
    have hdi : EqTableSerial.outOf st1.data = G m + BitVec.ofNat 64 33888 :=
      (reg_of hm1 di).trans (eval_ptr rfl 33888)
    refine eqtCall hK hD heq hpre bd h (by decide) (by decide) hdi hdx (by decide) (by decide)
      (by rw [hsi]; exact fun i hi => by rw [hsame _ (inRange_add tN (by omega))]; exact tM i (by omega))
      (by rw [hsi]; exact tN.mono h64) (by rw [hsi]; exact tG.mono h64 (Nat.le_refl _))
      (by rw [hsi]; exact tS.mono h64 (Nat.le_refl _)) hz hpc1
      fun st2 hpc2 hsp2 hf hk hlv hcf2 hcs2 hO hFr => ?_
    have hx : CXOk K 33888 24 (stack + D + 176) := ⟨by decide, by decide, by omega⟩
    have kf : ∀ x, 32 + x + 8 ≤ 33888 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx' =>
      hcFw hK hpre bd h hx hf (by omega) (by omega) (.inl hx')
    have cr : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      (hcs2 q hq).trans (reg_cs hm1 cs hq)
    have own : ∀ v xs, 32 ≤ v → v + 24 ≤ 33888 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
        OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO' =>
      hcOwn hK hpre bd h hx hf hk hlv (by omega) (by omega) (.inl h2) hO'
    have sg := a.hk.seg
    have rlv := a.hk.rl
    have lnv : OwnV m st.data.dmem (at' (B m) 3040) (eqL rl) := a.lanes
    rw [aG] at sg rlv lnv
    refine .done _ ⟨hpc2, ⟨hcBody hK hpre bd h hx hsp2 hf hlv hcf2, hcSep hK hpre h hx hf a.hk.sep,
      a.hk.sgL, a.hk.rlL, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      FsZ.keep (hcPsSame hK hpre bd a.hk.sep h hx hf) a.hk.fz,
      onp_keep (hcPsSame hK hpre bd a.hk.sep h hx hf) (fun o ho => by
        rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)) a.hk.onp⟩,
      hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [aG]; exact own _ _ (by decide) (by decide) sg
    · rw [aG]; exact own _ _ (by decide) (by decide) rlv
    · exact (kf 32 (by decide)).trans a.hk.sg
    · exact (kf 552 (by decide)).trans a.hk.sl
    · exact (kf 80 (by decide)).trans a.hk.args.ps
    · exact (kf 336 (by decide)).trans a.hk.args.self
    · exact (kf 184 (by decide)).trans a.hk.args.depth
    · exact (kf 136 (by decide)).trans a.hk.args.seg
    · exact (kf 160 (by decide)).trans a.hk.args.inst
    · exact (kf 208 (by decide)).trans a.hk.args.cmp
    · exact (kf 192 (by decide)).trans a.hk.args.cmn
    · exact (cr .rbp rfl).trans a.hk.rbp
    · exact (cr .rbx rfl).trans a.rbx
    · exact (cr .r13 rfl).trans a.r13
    · exact (cr .r15 rfl).trans (a.r15.trans (kf 792 (by decide)).symm)
    · exact (cr .r12 rfl).trans (a.r12.trans (kf 800 (by decide)).symm)
    · show OwnV m st2.data.dmem (at' (B m) 3040) _
      rw [aG]; exact own _ _ (by decide) (by decide) lnv
    · have e : esAt st1.data.dmem (EqTableSerial.rP st1.data) 4 = (instOf m).take 4 := by
        unfold instOf
        rw [esAt_take _ _ (by omega), hsi, StackOpenHead.esAt_congr (d := m.dmem) fun o ho => word_congr fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsame _ (inRange_add tN (by omega))]
      rw [← e]
      show OwnV m st2.data.dmem (at' (B m) 33856) _
      rw [aG]
      simp only [Nat.reduceAdd]
      exact hO
    · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
        vb_fw (kf 3040 (by decide)) (kf 3048 (by decide))]
      show OwnB _ _ _ (vb st2.data.dmem (at' (B m) 33856) :: _)
      rw [aG m 33856]
      have hm : ∀ r ∈ [vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem, r.2 ≠ 0 →
          Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
        intro r hr
        simp only [old, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact vecAt_map a.lanes.1
        · exact vecAt_map a.hk.seg.1
        · exact vecAt_map a.hk.rl.1
      exact ownB_alloc hpre bd a.hk.sep a.tr.2 h.k1 a.ob hm hFr (hcPsSame hK hpre bd a.hk.sep h hx hf)

end

end

end X86.Pilot.WitPHead
