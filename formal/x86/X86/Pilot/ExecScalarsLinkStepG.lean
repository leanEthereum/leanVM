module

public import X86.Pilot.ExecScalarsLinkEnd

/-!
# `cpu::execute::execute_scalars`: the turn's last writes, the exits

`l_next`, `l_out`: a turn's end (935 after turn 0, 851 after turn 1) from `LK` with `link1`'s memory. `lg`: `wG`
from `LG` (989), the chain's head and tail the new edge.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsXorDefs
open X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

/-- **After turn 0**: turn 1's head. -/
theorem l_next {k : Nat} {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G}
    {st : MachineState} (kk : LK GR m s a1 a2 a3 ((tm mw0 a2 a3 0).link1 (tx a2 a3 0) (ty a2 a3 0)) g st)
    (hpc : st.pc = Host.addrOf (k + 935)) (hrbp : reg st.data .rbp = at' (Fr m) 272)
    (hrax : reg st.data .rax = BitVec.ofNat 64 1) (hrbx : reg st.data .rbx = BitVec.ofNat 64 1)
    (tg : TG mw0 a2 a3 0) : LT GR k m s a1 a2 a3 mw0 g 1 st :=
  ⟨hpc, kk, hrbp, hrax, hrbx, ⟨Nat.le_refl 1, tg.2⟩⟩

/-- **After turn 1**: the `DEREF`'s cut after the mode, `Mem::link`'s memory. -/
theorem l_out {k : Nat} {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G}
    {st : MachineState} (kk : LK GR m s a1 a2 a3 ((tm mw0 a2 a3 1).link1 (tx a2 a3 1) (ty a2 a3 1)) g st)
    (hpc : st.pc = Host.addrOf (k + 851)) (hrbp : reg st.data .rbp = at' (Fr m) 272)
    (hr15 : reg st.data .r15 = at' (Fr m) 64) (hr12 : reg st.data .r12 = BitVec.ofNat 64 a2) :
    DQ GR k m s a1 a2 a3 (mw0.link a2 a3) g st :=
  ⟨hpc, kk.bd, kk.dec, kk.kp, hrbp, hr15, hr12, kk.w416, kk.w8⟩

omit [AllocModel] in
/-- The flag's test at the end of a turn. -/
theorem flag_eval {E : Env} {j : Nat} (hj : j ≤ 1) (h : E.regs .rbx = BitVec.ofNat 64 j) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.lit 1)) (.lit 0)).eval E = decide (j = 0) ∧
      (Sym.bin .merge .W8 (.reg .rbx) (.lit 1)).eval E = BitVec.ofNat 64 1 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · refine ⟨?_, ?_⟩
    · show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.regs .rbx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
      rw [h]; decide
    · show BinOp.apply .merge .W8 (E.regs .rbx) (BitVec.ofNat 64 1) = _
      rw [h]; decide
  · refine ⟨?_, ?_⟩
    · show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.regs .rbx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
      rw [h]; decide
    · show BinOp.apply .merge .W8 (E.regs .rbx) (BitVec.ofNat 64 1) = _
      rw [h]; decide

/-- **The chain's head and tail** (`LG`, 989) to the turn's end. -/
theorem lg {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat}
    {mw0 : MemW} {g : S.G} {j : Nat} (hX : LG GR k m s a1 a2 a3 mw0 g j st) {Q : MachineState → Prop}
    (hT : j = 0 → ∀ st', LT GR k m s a1 a2 a3 mw0 g 1 st' → Eventually stepX Q st')
    (hO : j = 1 → ∀ st', DQ GR k m s a1 a2 a3 (mw0.link a2 a3) g st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hok := hX.tg.ok
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tD mw0 a2 a3 j := kk.dec.1
  have e56 : at' (at' (Fr m) 272) 56 = at' (Fr m) 328 := at_add (Fr m) 272 56
  have hiC0 := ok_iC hok
  rw [← lkI_A] at hiC0
  have hiC : tI mw0 a2 a3 j < (tD mw0 a2 a3 j).nch := hiC0
  clear hiC0
  have hlen : lenAt st.data.dmem (at' (at' (Fr m) 272) 56) = (tD mw0 a2 a3 j).nch := by rw [← hdec]; rfl
  have hled : lenAt st.data.dmem (at' (at' (Fr m) 272) 80) = (tD mw0 a2 a3 j).ned := by rw [← hdec]; rfl
  obtain ⟨sM, sN, sF, sE, hsub, -⟩ := vslot kk (o := 56) (i := tI mw0 a2 a3 j) (.inl rfl) (by rw [hlen]; exact hiC)
  generalize hP : ptrAt st.data.dmem (at' (at' (Fr m) 272) 56) = P at sM sN sF sE hsub
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752), (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8)]
      (fun _ => 0) 0).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨sM, sN⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact sF
  let E := Env.ofMachine st.data [(F8 m, 1752), (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8)] (fun _ => 0) 0
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hrcx : st.data.regs.get64 .rcx = P := by rw [← hP, e56]; exact hX.rcx
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (tI mw0 a2 a3 j) := hX.rax
  have hm : Match E SG st.data := by
    match_with using [SG] [hrsp8] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [Sym.eval]
    have h1 : E.regs .rcx = P := hrcx
    have h2 : E.regs .rax = BitVec.ofNat 64 (tI mw0 a2 a3 j) := hrax
    rw [h1, h2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8']
    simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
  have hj1 := hX.tg.1
  have hfl := flag_eval (E := E) hj1 hX.rbx
  have hn1 := ok_ned hok
  have hCn : (tC mw0 a2 a3 j).ned = (tm mw0 a2 a3 j).ned := by
    rw [lkC_ned]; show (lkA _ _).ned = _; exact lkA_ned _ _
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := hX.r12
  have htr : UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := by
    rw [h12, trunc_ofNat (by omega)]
  have sN' := sN
  unfold NoWrap at sN'
  -- the memory after the walk, either leaf
  have post : ∀ {st1 : MachineState},
      SameOutside st.data.dmem st1.data.dmem (fun q => ∃ p ∈ [((1 : Nat), (0 : Nat), (8 : Nat))],
        (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)).toNat + p.2.1 ≤ q.toNat ∧
          q.toNat < (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)).toNat + p.2.2) →
      wordN st1.data.dmem (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 0) 4 =
        BitVec.ofNat 64 (tC mw0 a2 a3 j).ned →
      wordN st1.data.dmem (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 4) 4 =
        BitVec.ofNat 64 (tC mw0 a2 a3 j).ned →
      Kept st.data.dmem st1.data.dmem → st1.data.df = st.data.df → rspOf st1.data = rspOf st.data →
      reg st1.data .r14 = reg st.data .r14 →
      LK GR m s a1 a2 a3 ((tm mw0 a2 a3 j).link1 (tx a2 a3 j) (ty a2 a3 j)) g st1 := by
    intro st1 hf1 hw0 hw4 hk1 hdf hrsp hr14
    have hC : SameOutside st.data.dmem st1.data.dmem fun q =>
        InRange (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 q ∨
          InRange (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 0 q := hf1.mono fun q hq => by
      obtain ⟨p, hp', h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      refine .inl ?_
      rw [X86.Sym.inRange_iff sN']
      dsimp only at h1 h2
      omega
    have lk1 := lk_slots kk hC (by rw [← hP] at hsub ⊢; exact hsub) (fun q h => absurd h (by unfold InRange; omega))
      hk1 hdf hrsp hr14
    have hvc : VecAt st.data.dmem (at' (at' (Fr m) 272) 56) 8 := hI.chains
    have hle := hvc.le
    rw [hlen] at hle
    have hc0 : capAt st.data.dmem (at' (at' (Fr m) 272) 56) ≠ 0 := by omega
    obtain ⟨-, -, -, vN, -, -⟩ := hvc.own hc0
    rw [hP] at vN
    unfold NoWrap at vN
    have hch1 : pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56)) (tD mw0 a2 a3 j).nch =
        upd (tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j) ((tC mw0 a2 a3 j).ned, (tC mw0 a2 a3 j).ned) := by
      have hc : (tD mw0 a2 a3 j).chains = pairAt st.data.dmem P (tD mw0 a2 a3 j).nch := by
        rw [← hlen, ← hP, ← hdec]; rfl
      rw [hP, hc]
      refine pairAt_upd (by omega) (by omega) (fun j' hj' hne i hi => hC _ fun h => ?_) ?_
      · have e4 : (at' P (8 * j') + BitVec.ofNat 64 i).toNat = P.toNat + 8 * j' + i := by
          unfold at'
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [vN, hle, hj', hi])]
          omega
        rcases h with h | h
        · rw [X86.Sym.inRange_iff sN', sE, e4] at h
          omega
        · unfold InRange at h
          omega
      · unfold u32
        rw [show at' P (8 * tI mw0 a2 a3 j) = P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 0 from
          (add_ofNat_zero _).symm, ← at_add P (8 * tI mw0 a2 a3 j) 4]
        show ((wordN _ (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 0) 4).toNat,
          (wordN _ (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 4) 4).toNat) = _
        rw [hw0, hw4]
        simp only [BitVec.toNat_ofNat]
        exact Prod.ext (Nat.mod_eq_of_lt (by omega)) (Nat.mod_eq_of_lt (by omega))
    have hed1 : pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80)) (tD mw0 a2 a3 j).ned =
        (tD mw0 a2 a3 j).edges := by
      have hc : (tD mw0 a2 a3 j).edges = pairAt st.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80))
          (tD mw0 a2 a3 j).ned := by
        rw [← hled, ← hdec]; rfl
      rw [hc, ← hled]
      funext i
      exact pairAt_congr (vec_agree hI.edges hC fun q hq hcq => by
        rcases hcq with h | h
        · exact mb_disj hI (i := lenAt st.data.dmem (at' (Fr m) 272) + 2) (by omega) (mb_ch _ _) (mb_ed _ _)
            (hsub q h) hq
        · unfold InRange at h
          omega) i
    have hfin : { tD mw0 a2 a3 j with
        chains := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56)) (tD mw0 a2 a3 j).nch
        edges := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80)) (tD mw0 a2 a3 j).ned } =
        (tm mw0 a2 a3 j).link1 (tx a2 a3 j) (ty a2 a3 j) := by
      rw [hch1, hed1, ← fin_eq, fin_none hX.none]
    rw [hfin] at lk1
    exact lk1
  have hrsp0 : ∀ {d : MachineData}, d.regs.get64 .rsp = (Sym.ptr 0 8).eval E → rspOf d = rspOf st.data :=
    fun h => (h.trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  have hr12 : E.load 0 24 8 = BitVec.ofNat 64 a2 := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show (24 : Nat) = 8 + 16 from rfl, f8_at hs 16]
    exact kk.w16
  have hw : ∀ {S1 : SState} {d : MachineData}, Match E S1 d → S1.regions = [1752, 8] →
      loadSym S1.mem 1 0 4 = .un .trunc .W32 (.reg .r12) → loadSym S1.mem 1 4 4 = .un .trunc .W32 (.reg .r12) →
      wordN d.dmem (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 0) 4 =
        BitVec.ofNat 64 (tC mw0 a2 a3 j).ned ∧
      wordN d.dmem (P + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 4) 4 =
        BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := fun hm1 hr h0 h4 =>
    ⟨by rw [match_wordN hm1 hwf (r := 1) (sz := 8) (o := 0) (n := 4) (by rw [hr]; rfl) rfl (by decide) (by decide),
        h0]; exact htr,
      by rw [match_wordN hm1 hwf (r := 1) (sz := 8) (o := 4) (n := 4) (by rw [hr]; rfl) rfl (by decide) (by decide),
        h4]; exact htr⟩
  walk_open hp wG hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · ok_split wG_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.lit 1)) (.lit 0)).eval E = true := hc1.1
    rw [hfl.1] at h
    obtain rfl : j = 0 := of_decide_eq_true h
    obtain ⟨w0, w4⟩ := hw hm1 g2 g4 g5
    have hkp : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g8 hq
    exact hT rfl st1 (l_next GR (post (frR hm1 hwf g3 (r := 1) rfl (by decide)) w0 w4 (hm1.kept hwf) hm1.df
      (hrsp0 (reg_of hm1 g1)) (by rw [reg, reg, hkp .r14 (by simp)])) hpc1
      (by rw [reg, hkp .rbp (by simp)]; exact hX.rbp) (reg_of hm1 g6) ((reg_of hm1 g7).trans hfl.2) hX.tg)
  · ok_split wG_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.lit 1)) (.lit 0)).eval E = false := hc1.1
    rw [hfl.1] at h
    have hj : j = 1 := by have := of_decide_eq_false h; omega
    subst hj
    obtain ⟨w0, w4⟩ := hw hm1 g10 g12 g13
    have hkp : ∀ q ∈ [Reg64.rbp, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g16 hq
    exact hO rfl st1 (l_out GR (post (frR hm1 hwf g11 (r := 1) rfl (by decide)) w0 w4 (hm1.kept hwf) hm1.df
      (hrsp0 (reg_of hm1 g9)) (by rw [reg, reg, hkp .r14 (by simp)])) hpc1
      (by rw [reg, hkp .rbp (by simp)]; exact hX.rbp) ((reg_of hm1 g15).trans ((eval_ptr rfl 72).trans (f8_at hs 64)))
      ((reg_of hm1 g14).trans hr12))

end

end X86.Pilot.ExecScalarsLink
