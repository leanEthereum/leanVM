module

public import X86.Pilot.ExpandOdd
import all X86.Pilot.ExpandWalks

/-!
# `constraints::expand`'s pool task (`New_call_23`): the term head

At term `t`'s head (`TH`, 66): the weight broadcast and the accumulators spilled, the term's column checked; its block
loaded (`AtV`, 94) or by `partial` past the rows (`AtQ`, 103) (`tStep`). The environment (`ET`): the frame, the term,
its column's header, `rows`, the accumulators as variables.
-/

namespace X86.Pilot.ExpandTerm

open X86.Sym X86.Code.F.New_call_23 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin X86.Pilot.ExpandStore
  X86.Pilot.ExpandCalls2 X86.Pilot.ExpandOdd

@[expose] public section

theorem bcW_eval [Labels] (E : Env) {j : Nat} (hj : j < 4) :
    (bcW j).eval E = (Sym.load 1 (8 + 8 * (j % 2)) 8).eval E := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp only [bcW, Sym.eval, VSym.eval, VUn.apply, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp

theorem match_withAcc [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (h : ∀ r < 8, d.zmms.get512 (ymms.getD r .mm1) = (vz r).eval env) : Match env (withAcc S) d := by
  have : ∀ n ≤ 8, Match env ((List.range n).foldl (fun S r => S.setVReg (ymms.getD r .mm1) (some (vz r))) S) d := by
    intro n hn
    induction n with
    | zero => exact hm
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (ih (by omega)).withVReg _ (h n (by omega))
  exact this 8 (Nat.le_refl _)

/-- The term's column. -/
def tCol (m : MachineData) (v t : Nat) : Nat := termCol m (linOf m (cOf m v)) t
def tAd (m : MachineData) (v t : Nat) : BitVec 64 := (linOf m (cOf m v)).1 + BitVec.ofNat 64 (24 * t)
def cAd (m : MachineData) (v t : Nat) : BitVec 64 := colsP m + BitVec.ofNat 64 (16 * tCol m v t)

/-- The writes in the frame, as `CW`'s intervals. -/
theorem cwLim {m : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => (decide (24 ≤ q.2.1) && decide (q.2.2 ≤ 96)) ||
      (decide (160 ≤ q.2.1) && decide (q.2.2 ≤ 896))) = true)
    {p : BitVec 64} (h : ∃ q ∈ lim, (FB m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (FB m).toNat + q.2.2) : CW m p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold CW
  omega

section
variable [Host]

/-- The term head's environment. -/
abbrev ET (k : Nat) (m : MachineData) (v t : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(FB m, 896), (tAd m v t, 24), (cAd m v t, 16), (rowsP m, 8)] (accV m v t)
    (Host.addrOf (k + 103)).toBitVec

/-- The term's loads as the entry's words. -/
structure TLoads (k : Nat) (m : MachineData) (v t : Nat) (d : MachineData) : Prop where
  col : (Sym.load 1 0 8).eval (ET k m v t d) = BitVec.ofNat 64 (tCol m v t)
  w : ∀ h < 2, (Sym.load 1 (8 + 8 * h) 8).eval (ET k m v t d) = termW m (linOf m (cOf m v)) t h
  dat : (Sym.load 2 0 8).eval (ET k m v t d) = colData m (tCol m v t)
  len : (Sym.load 2 8 8).eval (ET k m v t d) = BitVec.ofNat 64 (colLen m (tCol m v t))
  rows : (Sym.load 3 0 8).eval (ET k m v t d) = BitVec.ofNat 64 (rowsOf m)

/-- The term head: its environment, its loads, the term's column loadable. -/
theorem tEnv {k : Nat} {m : MachineData} (hpre : Pre m) {v t : Nat} {st : MachineState} (hH : TH k m v t st) :
    ColOk m (tCol m v t) (bOf m v) ∧ (ET k m v t st.data).WF ∧ Match (ET k m v t st.data) ST st.data ∧
      TLoads k m v t st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hH.base
  have hk := hB.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hTW := hH.tw
  have hL : LinOk m (linOf m (cOf m v)) (bOf m v) := ((hpre.items v hge hlt).even hTW.even).2
  have hC : ColOk m (tCol m v t) (bOf m v) := hL.cols t hTW.tl
  have htl := hTW.tl
  have hcol := hC.lt
  have hS := sep hpre
  have tn := hL.tNw
  have hn := hpre.hNw
  have kn := hpre.kNw
  have un := hpre.oNw
  have tn' := tn
  have hn' := hn
  unfold NoWrap at tn' hn'
  have hpos : 0 < 128 * (eOf m - sOf m) := by omega
  have e_t : (tAd m v t).toNat = ((linOf m (cOf m v)).1).toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
  have e_c : (cAd m v t).toNat = (colsP m).toNat + 16 * tCol m v t := toNat_add_ofNat _ _ (by omega)
  have pt : 24 * t + 24 ≤ 24 * (linOf m (cOf m v)).2 := by omega
  have pc : 16 * tCol m v t + 16 ≤ 16 * colsN m := by omega
  have m_t : Mapped m.dmem (tAd m v t) 24 := mapped_sub hL.tMap hL.tNw (by omega) (by omega)
  have m_c : Mapped m.dmem (cAd m v t) 16 := mapped_sub hpre.hMap hpre.hNw (by omega) (by omega)
  have n_t : NoWrap (tAd m v t) 24 := by unfold NoWrap; omega
  have n_c : NoWrap (cAd m v t) 16 := by unfold NoWrap; omega
  have tT : Apart (tAd m v t) 24 (T m) 984 := (hL.tK.symm.part kn tn pt (by decide) (by decide)).symm
  have tO : Apart (tAd m v t) 24 (outV m (sOf m)) (128 * (eOf m - sOf m)) :=
    (hL.tO.symm.part un tn pt hpos (by decide)).symm
  have cT : Apart (cAd m v t) 16 (T m) 984 := (hS.tH.part kn hn pc (by decide) (by decide)).symm
  have cO : Apart (cAd m v t) 16 (outV m (sOf m)) (128 * (eOf m - sOf m)) := (hS.oH.part un hn pc hpos (by decide)).symm
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a01 : Apart (FB m) 896 (tAd m v t) 24 := fbApart hpre tT.symm
  have a02 : Apart (FB m) 896 (cAd m v t) 16 := fbApart hpre cT.symm
  have a03 : Apart (FB m) 896 (rowsP m) 8 := fbApart hpre hS.tR
  have a12 : Apart (tAd m v t) 24 (cAd m v t) 16 := hL.tC.shift tn hn pt pc (by decide) (by decide)
  have a13 : Apart (tAd m v t) 24 (rowsP m) 8 := (hL.tR.symm.part hpre.rNw tn pt (by decide) (by decide)).symm
  have a23 : Apart (cAd m v t) 16 (rowsP m) 8 := (hS.rH.part hpre.rNw hn pc (by decide) (by decide)).symm
  have hwf : (ET k m v t st.data).WF :=
    Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m_t.of_kept hk, n_t⟩, ⟨m_c.of_kept hk, n_c⟩, ⟨hpre.rMap.of_kept hk, hpre.rNw⟩, trivial⟩
      (by simp [a01, a02, a03, a12, a13, a23])
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (ET k m v t st.data) = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hl1 : ∀ o, o + 8 ≤ 24 →
      (Sym.load 1 o 8).eval (ET k m v t st.data) = word m.dmem (tAd m v t + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 1) rfl m_t n_t tT tO ho
  have hl2 : ∀ o, o + 8 ≤ 16 →
      (Sym.load 2 o 8).eval (ET k m v t st.data) = word m.dmem (cAd m v t + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 2) rfl m_c n_c cT cO ho
  have hlc : (Sym.load 1 0 8).eval (ET k m v t st.data) = BitVec.ofNat 64 (tCol m v t) := by
    rw [hl1 0 (by decide), BitVec.add_zero]
    exact toN _
  have hm : Match (ET k m v t st.data) ST st.data := by
    have h0 : Match (ET k m v t st.data) (init [896, 24, 16, 8] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial
        trivial trivial
    refine match_withAcc ((((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_).withAlias ?_)
      fun r hr => hH.acc r hr
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · show st.data.regs.get64 .r12 = _
      rw [hTW.r12, Env.base_eq (b := tAd m v t) (n := 24) rfl, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
      unfold tAd
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BinOp.apply .shl .W64
        ((Sym.load 1 0 8).eval (ET k m v t st.data)) (BitVec.ofNat 64 4)) = _
      rw [hB.rbx, hlc, shl4, lt64 (n := tCol m v t) (by omega), Env.base_eq (b := cAd m v t) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [hl0 112 (by decide), hB.cst.c112, Env.base_eq (b := rowsP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  refine ⟨hC, hwf, hm, hlc, fun h hh => ?_, ?_, ?_, ?_⟩
  · rw [hl1 _ (by omega)]
    unfold tAd termW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * t + (8 + 8 * h) = 24 * t + 8 + 8 * h by omega]
  · rw [hl2 0 (by decide), BitVec.add_zero]
    rfl
  · rw [hl2 8 (by decide), toN (word m.dmem (cAd m v t + BitVec.ofNat 64 8))]
    unfold cAd colLen
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 3) rfl hpre.rMap hpre.rNw (Apart.symm hS.tR)
      (Apart.symm hS.oR) (by decide), BitVec.add_zero]
    exact toN _

/-- The spill a walk left: the broadcast weight, the accumulators. -/
theorem spill_of {k : Nat} {m : MachineData} {v t : Nat} {st : MachineState} {S : SState}
    {st' : MachineState} (hwf : (ET k m v t st.data).WF) (hm' : Match (ET k m v t st.data) S st'.data)
    (hrg : S.regions = [896, 24, 16, 8]) (hok : spillOk S = true) (hL : TLoads k m v t st.data) :
    Spill m v t st'.data.dmem := by
  have hw : ∀ o, o + 8 ≤ 896 → fwd m st'.data.dmem o = (loadSym S.mem 0 o 8).eval (ET k m v t st.data) :=
    fun o ho => hm'.word hwf (r := 0) (sz := 896) (by rw [hrg]; rfl) rfl ho
  refine ⟨fun j hj => ?_, fun w hw' => ?_⟩
  · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp (andL hok) j (List.mem_range.mpr hj)),
      bcW_eval _ (Nat.mod_lt _ (by decide)), hL.w _ (by omega), Nat.mod_mod_of_dvd _ (by decide)]
  · have hq := List.all_eq_true.mp (List.all_eq_true.mp (andR hok) (w / 4) (List.mem_range.mpr (by omega))) (w % 4)
      (List.mem_range.mpr (by omega))
    rw [show 544 + 8 * w = 544 + 32 * (w / 4) + 8 * (w % 4) by omega, hw _ (by omega), beq_iff_eq.mp hq]
    show accV m v t (4 * (7 - w / 4) + w % 4) = _
    unfold accV
    congr 1
    omega

/-- **The term head**: the term's block loaded, or by `partial`. -/
theorem tStep {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    {m : MachineData} (hpre : Pre m) {v t : Nat} (st : MachineState) (hH : TH k m v t st) :
    Eventually (step1 Host.exe) (fun st' => AtV k m v t st' ∨ AtQ k m v t st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hH.base
  have hk := hB.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hTW := hH.tw
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hrows : 8 * bOf m v < rowsOf m := (hpre.items v hge hlt).rows
  have hrl : rowsOf m < 2 ^ 64 := (word m.dmem (rowsP m)).isLt
  obtain ⟨hC, hwf, hm, hL⟩ := tEnv hpre hH
  have hcn : colsN m < 2 ^ 64 := (cw m 16).isLt
  have hcw : tCol m v t < 2 ^ 64 := BitVec.isLt _
  have hlw : colLen m (tCol m v t) < 2 ^ 64 := BitVec.isLt _
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (ET k m v t st.data) = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl (mapFB hpre hk).1 ho
  have hnc : (Sym.load 0 120 8).eval (ET k m v t st.data) = BitVec.ofNat 64 (colsN m) := by
    rw [hl0 120 (by decide), hB.cst.c120]; exact toN _
  have h152 : (Sym.load 0 152 8).eval (ET k m v t st.data) = BitVec.ofNat 64 (8 * bOf m v + 7) :=
    (hl0 152 (by decide)).trans hTW.w152
  have h13 : (Sym.reg .r13).eval (ET k m v t st.data) = BitVec.ofNat 64 (8 * bOf m v) := hTW.r13
  ok_split andL wT_ok with s1di s1r14 s1si s1dx s1cx s1r8 s1sp s1kp s1ret s1sp' s1ww s1rg
  ok_split andR wT_ok with s2si s2dx s2di s2sp s2kp s2sp' s2ww s2rg
  refine walk_then hp wT hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have := notUlt hcw hcn hL.col hnc h
    simp [hC.lt] at this
  · -- `partial`.
    have hn := leCond hrl (by omega) hL.rows h13 hc.1
    have hn' : rowsOf m - 8 * bOf m v < 8 := by
      have : rowsOf m - 8 * bOf m v ≤ 7 := of_decide_eq_true hn.symm
      omega
    have hf := frW hm1 hwf s1ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hB1 : ExpandGeo.BaseC m v st1 := basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 s1kp (by simp)) (keeps_reg hm1 s1kp (by simp)) hm1.df
      (hm1.kept hwf)
    have hTW1 : TW m v t st1 := tw_keep hpre hTW hf (fun p hp => cwLim (by decide) hp) (keeps_reg hm1 s1kp (by simp))
      (keeps_reg hm1 s1kp (by simp)) (keeps_reg hm1 s1kp (by simp))
    have hsp1 := spill_of hwf hm1 s1rg s1sp' hL
    have hrsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ s1sp).trans (eval_ptr rfl 88)
    obtain ⟨hP, hQ⟩ := partGet hpre hlt hrows hn' hC hB1 ((hm1.regs .rdi _ s1di).trans (eval_ptr rfl 160))
      ((hm1.regs .rsi _ s1si).trans hL.dat) (by rw [hm1.regs .rdx _ s1dx, hL.len, lt64 hlw])
      ((hm1.regs .rcx _ s1cx).trans h13)
      (by
        rw [hm1.regs .r8 _ s1r8]
        show BinOp.apply .sub .W64 ((Sym.load 3 0 8).eval (ET k m v t st.data))
          ((Sym.reg .r13).eval (ET k m v t st.data)) = _
        rw [hL.rows, h13, subW _ (by rw [lt64 hrl]; omega), lt64 hrl]) hrsp1
    refine call_leaf hpc1 hpart hP fun st2 hpc2 hsp2 hq => .done _ (.inr ?_)
    obtain ⟨hld, hf2, hsv⟩ := hQ st2 hq
    exact ⟨hpc2, hge, hlt, tw_call hpre hTW1 hf2 (fun p hp => pw_cw hp) hsv,
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ s1r14).trans (eval_ptr rfl 160)), hld,
      spill_keep hpre hsp1 hf2 fun p hp => by unfold PW at hp; omega,
      (basec_call hpre (Nat.le_of_lt hlt) hB1 hf2 (fun p hp => cw_lw (pw_cw hp)) hsv).base
        (hsp2.trans (by rw [hrsp1, BitVec.add_assoc]; rfl))⟩
  · have h1 := notUlt (by omega) hlw h152 hL.len h
    have h2 := leCond hrl (by omega) hL.rows h13 hc.2.1
    have h8 := hC.len8
    have : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have : ¬(8 * bOf m v + 7 < colLen m (tCol m v t)) := fun h' => by simp [h'] at h1
    omega
  · -- The block in the column.
    have h2 := leCond hrl (by omega) hL.rows h13 hc.2.1
    have hfull : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have hf := frW hm' hwf s2ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    exact ⟨hpc', hge, hlt, by omega, tw_keep hpre hTW hf (fun p hp => cwLim (by decide) hp)
        (keeps_reg hm' s2kp (by simp)) (keeps_reg hm' s2kp (by simp)) (keeps_reg hm' s2kp (by simp)),
      (hm'.regs .rsi _ s2si).trans hL.dat, (hm'.regs .rdi _ s2di).trans (eval_ptr rfl 160),
      spill_of hwf hm' s2rg s2sp' hL,
      base_keep hpre (Nat.le_of_lt hlt) hB hf (fun p hp => lwLim (by decide) hp)
        ((hm'.regs .rsp _ s2sp).trans (eval_ptr rfl 96)) (keeps_reg hm' s2kp (by simp))
        (keeps_reg hm' s2kp (by simp)) hm'.df (hm'.kept hwf)⟩

end

end

end X86.Pilot.ExpandTerm
