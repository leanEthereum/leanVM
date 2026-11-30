module

public import X86.Pilot.ConstraintsProveSetupKit
public import X86.Pilot.ConstraintsProveSetupPre
public import X86.Pilot.ConstraintsProveEqTab
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`'s setup: the `eq` table (71 to 83)

Walk `w71`: the airs' count to frame 72 and 608, `n - 1` (saturating) in RDX, a trap when it exceeds `zeta`'s length
(refuted: `n ≤ zeta.len()`), the call to `eq_table(zeta[..n-1])` writing frame 472. After it (`C83`): the `eq` table
at 472 (`eqTab (zeta.take (n - 1))`, `2^(n-1)` entries, its block owned), the rest as at 71.
-/

namespace X86.Pilot.ConstraintsProveSetupEq

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveSetupPre
open X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveMax (eqN subN)
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The words the setup has stored before `chi`: the entry's, the airs' count at 72 and 608. -/
def wsE (m : MachineData) : List (Nat × BitVec 64) :=
  ws0 m ++ [(72, BitVec.ofNat 64 (nA m)), (608, BitVec.ofNat 64 (nA m))]

/-- **After `eq_table`** (83): `n` in RBX, the tables in R13, the `eq` table at 472 (its block owned). -/
structure C83 (k K : Nat) (m : MachineData) (tp : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 83)
  bd : Body K m st
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = tp
  ws : WordsAt st.data.dmem (G m) (wsE m)
  tabs : TabsAt m st.data.dmem tp ((airsOf m).map Tab.new) (fun _ => nOf m) fun _ => 0
  eqV : VecAt st.data.dmem (fa m 472) 16 ∧ vecV st.data.dmem (fa m 472) = eqTab ((zetaOf m).take (nOf m - 1))
  eqC : capAt st.data.dmem (fa m 472) = 2 ^ (nOf m - 1)
  hp : Heap K m st.data.dmem [blkR st.data.dmem (fa m 472) 16, (tp, 72 * nA m)]
  ps : psAt m st.data.dmem = s0 m

/-- `zeta`'s first `n - 1` coordinates, read where the entry's bytes outside `Wr` are kept. -/
theorem zeta_take (hpre : Pre K Kc D m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr K m)) :
    elV d (zP m) (nOf m - 1) = (zetaOf m).take (nOf m - 1) := by
  have hzl := hpre.zl
  have hz : (zP m, 16 * zN m) ∈ roL m := by simp [roL]
  unfold zetaOf elV
  rw [X86.Pilot.LeafBalanceEqTab.take_map_range (by omega)]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.mp ht
  unfold word128
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ro_word hpre hfr hz (o := 16 * t + 8) (by simp only; omega),
    ro_word hpre hfr hz (o := 16 * t) (by simp only; omega)]

/-- **The `eq` table** (71 to 83). -/
theorem toC83 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64}
    {st : MachineState} (h : C71 k K m tp st) : Eventually stepX (C83 k K m tp) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have h40 := n40 hpre
  have hzl := hpre.zl
  have hzn64 : zN m < 2 ^ 64 := BitVec.isLt _
  let E := Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have hm : Match E S71 st.data := by
    have h0 : Match E (init [832] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  ok_split w71_ok with _cs0 _kp0 _ax0 _dx0 _sp0 _l0 _ww0 _rg0 cs1 _kp1 _ax1 dx1 si1 di1 sp1 _ra1 l640 l104 ww1 rg1
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (nOf m) := h.rbx
  have hsat : (Sym.ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 1))) (.bin .sub .W64 (.reg .rbx) (.lit 1))
      (.lit 0)).eval E = BitVec.ofNat 64 (nOf m - 1) := by
    show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1)) = true then
      BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) else BitVec.ofNat 64 0) = _
    rw [hbx, ultNN (by omega) (by decide)]
    by_cases h0 : nOf m < 1
    · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega
    · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
      exact subN (by omega) (by omega)
  have hW : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E = word st.data.dmem (fa m o) := fun o ho => by
    rw [show (Sym.load 0 (o + 32) 8).eval E = E.load 0 (o + 32) 8 from rfl, load_eq (r := 0) rfl m0 (by omega),
      r0_add]
  have hzN : (Sym.load 0 200 8).eval E = BitVec.ofNat 64 (zN m) :=
    (hW 168 (by decide)).trans (h.ws (168, BitVec.ofNat 64 (zN m)) (by simp [ws0]))
  refine walk_then hp w71 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · -- The bounds check traps: refuted by `n - 1 ≤ zeta.len()`.
    have hc : (!CmpOp.apply .ult .W64 ((Sym.ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 1)))
        (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0)).eval E) ((Sym.load 0 200 8).eval E) &&
      !CmpOp.apply .eq .W64 ((Sym.ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 1)))
        (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0)).eval E) ((Sym.load 0 200 8).eval E)) = true := hc1.1
    rw [hsat, hzN, ultNN (by omega) hzn64, eqN (by omega) hzn64] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    omega
  -- The call to `eq_table`.
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hlim : [(0, 24, 32), (0, 104, 112), (0, 640, 648)].all (fun p => decide (p.2.2 ≤ 832)) = true := by decide
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32), (0, 104, 112), (0, 640, 648)]) :=
    frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hL1 : ∀ q, Xof m [(0, 24, 32), (0, 104, 112), (0, 640, 648)] q → Lo K m q := fun q hq => xof_lo hpre hlim hq
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hL1 _ hx) i hi rfl
  have hfr1 := fr_lo hpre hB hf1 hL1
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have hsp1N : (rspOf d1).toNat = (G m).toNat - 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hdi1 : reg d1 .rdi = fa m 472 := (hm1.regs .rdi _ di1).trans ((eval_ptr rfl 504).trans (r0_add m 472))
  have hsi1 : reg d1 .rsi = zP m :=
    (hm1.regs .rsi _ si1).trans ((hW 280 (by decide)).trans (h.ws (280, zP m) (by simp [ws0])))
  have hdx1 : (reg d1 .rdx).toNat = nOf m - 1 := by
    rw [show reg d1 .rdx = _ from (hm1.regs .rdx _ dx1).trans hsat, BitVec.toNat_ofNat]
    omega
  have hdf1 : d1.df = false := hm1.df.trans (hB.df.trans hpre.df)
  have hP : EqTab.Pre D d1 := eqtPre hpre hfr1 hko1 hsp1N hdi1 hsi1 hdx1 hdf1
  have hcs1 : ∀ q, calleeSaved q = true → d1.regs.get64 q = st.data.regs.get64 q := hm1.calleeSaved cs1
  have hw1 : ∀ o, o + 8 ≤ 832 → word d1.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w71.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (by rw [rg1]; rfl) rfl ho
  have hWs1 : WordsAt d1.dmem (G m) (wsE m) := by
    have h0 := wordsAt_miss hpre h.ws hf1 (os := [168, 280, 312, 616]) rfl (by decide)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h0 p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show word d1.dmem (fa m 72) = _
        rw [← r0_add, hw1 104 (by decide), l104]
        exact h.rax
      · show word d1.dmem (fa m 608) = _
        rw [← r0_add, hw1 640 (by decide), l640]
        exact h.r15
  refine call_leaf (env := E) hpc1 hc.eqt hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hcap, hlen, hptr, hvec, hval⟩ := ConstraintsProveEqTab.post_vec hP hq
  obtain ⟨-, -, hnz, -, hF, hlive, hlv2, -, hf2, hsv⟩ := hq
  have hout : EqTableSerial.outOf d1 = fa m 472 := hdi1
  have hnd : EqTableSerial.nOf d1 = nOf m - 1 := hdx1
  have hrp : EqTableSerial.rP d1 = zP m := hsi1
  rw [hout] at hcap hlen hptr hvec hval hf2
  replace hf2 : SameOutside d1.dmem st2.data.dmem (fun q => InRange (fa m 472) 24 q ∨ EqTab.Fr D d1 q) := hf2
  rw [hnd] at hcap hlen
  rw [hnd, hrp] at hval
  have hsz : EqTableSerial.szOf d1 = 16 * 2 ^ (nOf m - 1) := by
    unfold EqTableSerial.szOf EqTableSerial.lenOf; rw [hnd]
  rw [hsz] at hF hlive
  have hKn : (EqTab.K D d1).toNat = (G m).toNat - 8 - EqTab.Z D (EqTableSerial.nOf d1) := by
    unfold EqTab.K; rw [toNat_below (by have := hP.sp; omega), hsp1N]
  have hZ : EqTab.Z D (EqTableSerial.nOf d1) ≤ stack + D + 512 := by unfold EqTab.Z; rw [hnd]; omega
  have hdL := hpre.dLo
  have hf472 := fa_nat hpre (o := 472) (by decide)
  -- What the step writes: the walk's bytes, then the callee's.
  let X : BitVec 64 → Prop := fun q => Xof m [(0, 24, 32), (0, 104, 112), (0, 640, 648)] q ∨
    (InRange (fa m 472) 24 q ∨ EqTab.Fr D d1 q)
  have hf : SameOutside st.data.dmem st2.data.dmem X := hf1.trans hf2
  have hnone : ∀ q, d1.dmem.get? q = none → st.data.dmem.get? q = none := fun q hq => by
    rcases hs : st.data.dmem.get? q with _ | x
    · rfl
    · have := hk1 q (by rw [hs]; rfl); rw [hq] at this; exact absurd this (by simp)
  have hX : ∀ q, X q → CallX K m st.data.dmem q := by
    intro q hq
    rcases hq with hq | hq | (hq | hq | hq)
    · exact .inl (hL1 q hq)
    · rw [inRange_iff (by omega), hf472] at hq
      exact .inl ⟨by omega, by omega⟩
    · rw [inRange_iff (by have := hP.wNw; unfold NoWrap at this; omega), hKn] at hq
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl hq)
    · exact .inr (.inr (hnone q hq))
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hb0 : (d1.dmem.get? (EqTableSerial.blk d1 st2.data)).isSome = false := by
    have := hF.2.1 0 (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    rw [add_ofNat_zero] at this
    rw [this]; rfl
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hq1 := hk1 q hq
    refine (hlv2 q (fun he => ?_) hq1).trans (hlv1 q)
    rw [he] at hq1
    rw [hq1] at hb0
    exact absurd hb0 (by simp)
  have hdf : st2.data.df = st.data.df := hsv.2.2.trans hm1.df
  have hsp : rspOf st2.data = G m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    exact r0_32 m
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq =>
    (hsv.1 q hq).trans (hcs1 q hq)
  have hbp : reg st2.data .rbp = SA m + 40#64 := (hcs .rbp rfl).trans hB.rbp
  have hps := ps_call hB hf hX
  have hH0 := heap_call hB h.hp hf hX hk hlv
  have hF3 : Fresh st.data.dmem st2.data.dmem (EqTableSerial.blk d1 st2.data) (16 * 2 ^ (nOf m - 1)) :=
    ⟨hF.1, fun i hi => hnone _ (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩
  have hblk : blkR st2.data.dmem (fa m 472) 16 = (EqTableSerial.blk d1 st2.data, 16 * 2 ^ (nOf m - 1)) := by
    unfold blkR blkAt
    rw [hcap, hptr]
    simp only [Nat.ne_of_gt (Nat.two_pow_pos _), ↓reduceIte]
    rw [Nat.mul_comm]
  have hT : (tp, 72 * nA m) ∈ [(tp, 72 * nA m)] := List.mem_singleton_self _
  refine .done _ ⟨hpc2, body_call hpre hB hf hX hk hlv hdf hsp hbp, (hcs .rbx rfl).trans h.rbx,
    (hcs .r13 rfl).trans h.r13, ?_, ?_, ⟨hvec, by rw [hval, zeta_take hpre hfr1]⟩, hcap, ?_,
    (X86.Pilot.StackOpenPs.psOf_congr hps).trans h.ps⟩
  · refine ws_callF hpre hB hk1 hWs1 hf2 (a := 472) (n := 24) (by decide) (fun q hq => ?_) fun p hp => ?_
    · rcases hq with hq | hq | hq | hq
      · exact .inr hq
      · rw [inRange_iff (by have := hP.wNw; unfold NoWrap at this; omega), hKn] at hq
        exact .inl (.inl ⟨by omega, by omega⟩)
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr hq))
    · simp only [wsE, ws0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp
  · refine tabs_keep0 h.tabs (fun i hi => by rw [getD_new m hi]; rfl) (h.hp.map _ hT).2
      (keepB_call hpre h.hp hT hf hX)
  · rw [hblk]
    exact heap_add hpre hB h.hp hF3 hH0 hlive hps

end

end

end X86.Pilot.ConstraintsProveSetupEq
