module

public import X86.Pilot.ConstraintsProveBindDefs
import all X86.Pilot.ConstraintsProveWalksF
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a table not joined (656 to 735)

Walk `w656`: `tau ≤ m` (the jump to 729, the panic and the fold refuted), the weight (table words 56 and 64) and `r`
(RCX, RDX) to `field::mul`: `E735` with the table unchanged but for its weight. `bindOk_of`: `BindOk` from `FoldOk`
and `TailOk`.
-/

namespace X86.Pilot.ConstraintsProveBind1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveBindDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksF (w656 w656_ok S656)
open X86.Pilot.ConstraintsProveAccum2 (pair_lohi)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.ConstraintsProveSetupPre (n40)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- Table `t` among the binds' tables at `t`. -/
theorem getD_bt (m : MachineData) (j : Nat) (s : RS) (r : V) {t : Nat} (ht : t < nA m) (hs : s.tabs.length = nA m) :
    ((nextOf m j s r).tabs.take t ++ (tabsAt m j s (nA m)).drop t).getD t tab0 = (tabsAt m j s (nA m)).getD t tab0 := by
  have hN : (nextOf m j s r).tabs.length = nA m := by
    rw [next_tabs m j s r hs, List.length_map, tabsAt_len m j s hs]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take, List.getElem?_drop,
    show t + (t - min t (nextOf m j s r).tabs.length) = t by omega]

theorem h8_ite (t a b : Nat) :
    ∀ i, 8 < (fun i => if i < t then 2 ^ a else 2 ^ b) i → 8 ∣ (fun i => if i < t then 2 ^ a else 2 ^ b) i :=
  fun i hr => by by_cases hi : i < t <;> simp only [hi, ↓reduceIte] at hr ⊢ <;> exact pow_dvd8 hr

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **A table not joined** (656 to 735). -/
theorem headN {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {r : V} {t : Nat} {st : MachineState} (h : C656 k K m tp j s r t st)
    (hn : ¬ mOf m j < ((tabsAt m j s (nA m)).getD t tab0).air.tau) : Eventually stepX (E735 k K m tp j s r t) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hR := h.rd
  have hn32 := hpre.n32
  have htl := h.tl
  have h40 := n40 hpre
  have hlt := h.lt
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hR.hp.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (hR.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr hR.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) (Host.addrOf (k + 735)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hm : Match E S656 st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
  have hld : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = word st.data.dmem (at' (tabA tp t) o) := fun o ho =>
    load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := (Host.addrOf (k + 735)).toBitVec)
      rfl m1 ho
  -- Table `t`'s `tau`.
  have hgt := getD_bt m j s r htl h.sl
  have hTt := hR.tabs.tab t htl
  have htb : ((tabsAt m j s (nA m)).getD t tab0).air.tau < 2 ^ 64 := by
    rw [← hgt, hTt.air]; exact BitVec.isLt _
  have htau : word st.data.dmem (at' (tabA tp t) 48) =
      BitVec.ofNat 64 ((tabsAt m j s (nA m)).getD t tab0).air.tau := by
    rw [← hgt, hTt.air, hTt.tau]; exact toN _
  have hult : CmpOp.apply .ult .W64 (reg st.data .r15) ((Sym.load 1 48 8).eval E) =
      decide (mOf m j < ((tabsAt m j s (nA m)).getD t tab0).air.tau) := by
    rw [hld 48 (by decide), htau, h.r15, ultNN (by unfold mOf; omega) htb]
  ok_split w656_ok with kp0 si0 di0 sp0 r120 r140 _ra0 ww0 rg0 _k1 _s1 _r1 _m1 _g1 _k2 _c2 _d2 _si2 _di2 _sp2 _r122
    _r142 _r152 _l1 _l2 _l3 _l4 _l5 _l6 _l7 _l8 _l9 _l10 _l11 _l12 _l13 _l14 _l15 _l16 _ww2 _rg2
  refine walk_then hp w656 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_, trivial⟩
  · -- `tau ≤ m`: the weight times `r`.
    have kp : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15], reg d1 q = reg st.data q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 24)
    obtain ⟨hP, hQ⟩ := mul_call hpre hB hf1 hX hk1 hsp1
    have pa : pair (reg d1 .rsi) (reg d1 .rdi) = ((tabsAt m j s (nA m)).getD t tab0).weight := by
      rw [show reg d1 .rsi = _ from hm1.regs .rsi _ si0, show reg d1 .rdi = _ from hm1.regs .rdi _ di0,
        hld 64 (by decide), hld 56 (by decide), ← hgt, ← hTt.weight]
      show _ = pair (word st.data.dmem (at' (tabA tp t) 56 + BitVec.ofNat 64 8))
        (word st.data.dmem (at' (tabA tp t) 56))
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    have pb : pair (reg d1 .rcx) (reg d1 .rdx) = r := by
      rw [kp .rcx (by simp), kp .rdx (by simp), h.rcx, h.rdx, pair_lohi]
    have hfac : facOf m j r ((tabsAt m j s (nA m)).getD t tab0) = r := by
      unfold facOf; exact ite_eq_right_of_eq_false _ _ (eq_false hn)
    refine call_leaf hpc1 hc.mul hP fun st2 hpc2 hsp2 hq2 => ?_
    obtain ⟨hd2, hax, hdx, hsv⟩ := hQ st2.data hq2
    rw [pa, pb] at hax hdx
    obtain ⟨hB2, hf2, hk2⟩ := after_mul (pc := st2.pc) hpre hB (by decide) hf1 hk1 hm1.df hsp1 (kp .rbp (by simp))
      hd2 hsv hsp2
    have cs : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv.1
    have hR2 := inRounds_walk hpre hR (h8_ite t (mOf m j) (nOf m - j)) (by decide) hf2 hk2 hB.psSt
    refine .done _ ⟨hpc2, hB2, h.lt, h.tl, h.sl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      wordsAt_miss hpre h.ws hf2 (os := [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32]) rfl
        (by decide), ?_, ?_⟩
    · rw [cs .r13 rfl, kp .r13 (by simp)]; exact h.r13
    · rw [cs .r14 rfl, show reg d1 .r14 = _ from hm1.regs .r14 _ r140]
      show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 72) = _
      rw [addB, h.r13]
      simp only [tabA, at', BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
    · rw [cs .rbx rfl, kp .rbx (by simp)]; exact h.rbx
    · rw [cs .r15 rfl, kp .r15 (by simp)]; exact h.r15
    · rw [cs .r12 rfl, show reg d1 .r12 = _ from hm1.regs .r12 _ r120]; exact h.rcx
    · rw [hfac]; exact hax
    · rw [hfac]; exact hdx
    · have e : (nextOf m j s r).tabs.take t ++ (tabsAt m j s (nA m)).drop t = eTabs m j s r t := by
        unfold eTabs boundTab
        simp only [hn, ↓reduceIte]
        rw [drop_getD (by rw [tabsAt_len m j s h.sl]; exact htl)]
      have hst : ((tabsAt m j s (nA m)).getD t tab0).state = none := by
        have hj := hR.tabs.joined t htl
        rw [hgt] at hj
        cases hs : ((tabsAt m j s (nA m)).getD t tab0).state with
        | none => rfl
        | some _ => rw [hs] at hj; exact absurd (hj.mp rfl) hn
      rw [e] at hR2
      refine inRounds_rows hR2 fun i hi hne => ?_
      have hit : i = t := by
        refine Classical.byContradiction fun hne' => hne ?_
        by_cases h1 : i < t
        · simp [h1, show i ≤ t by omega]
        · simp [h1, show ¬ i ≤ t by omega]
      subst hit
      rw [← e, hgt]; exact hst
    · show Cont _ _ _ (psAt m st2.data.dmem)
      rw [ps_lo hB hf2 hX]
      exact h.cont
  · have hc : (!(CmpOp.apply .ult .W64 (reg st.data .r15) ((Sym.load 1 48 8).eval E))) = false := hc1.2.1
    rw [hult] at hc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
    exact absurd hc hn
  · have hc : (!(CmpOp.apply .ult .W64 (reg st.data .r15) ((Sym.load 1 48 8).eval E))) = false := hc1.2.1
    rw [hult] at hc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
    exact absurd hc hn

/-- **`BindOk` from its two parts not yet proved**: a joined table's fold (`FoldOk`) and the tail from 735
(`TailOk`); a table not joined by `headN`. -/
theorem bindOk_of {k : Nat} (hF : FoldOk k K Kc D) (hT : TailOk k K Kc D) : BindOk k K Kc D := by
  intro hp hc m hpre tp j s r t st h
  refine Eventually.bind (p := E735 k K m tp j s r t) ?_ fun st1 h1 => hT hp hc m hpre tp j s r t st1 h1
  by_cases hj : mOf m j < ((tabsAt m j s (nA m)).getD t tab0).air.tau
  · exact hF hp hc m hpre tp j s r t st h hj
  · exact headN hp hc hpre h hj

end

end

end X86.Pilot.ConstraintsProveBind1
