module

public import X86.Pilot.ConstraintsProveFoldKit
import all X86.Pilot.ConstraintsProveWalksX
import X86.Pilot.ConstraintsProveEntry2
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a fold's tail off eight rows (702 to 735)

Walk `w702y` from `dispatch`'s return: the state's length is nonzero (leaves 0 and 1 refuted), so its word at 16 is
halved; for `m ≠ 3` (leaf 3 refuted) the weight and `1 + zeta_m + r` go to `field::mul`. The write splits in two
(`midM`): the length word (table `t` bound, `tabAt_fold`, `inRounds_tw2`), then the return address.
-/

namespace X86.Pilot.ConstraintsProveFoldTail1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs
open X86.Pilot.ConstraintsProveFoldKit
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksX (w702y w702y_ok2 S702y)
open X86.Pilot.ConstraintsProveAccum2 (pair_lohi)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.ConstraintsProveEntry (test_eq)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

theorem rows_h8 (m : MachineData) (j t : Nat) : ∀ i, 8 < rows656 m j t i → 8 ∣ rows656 m j t i := fun i hr => by
  unfold rows656 at hr ⊢
  by_cases hi : i < t <;> simp only [hi, ↓reduceIte] at hr ⊢ <;> exact pow_dvd8 hr

theorem rowsB_h8 (m : MachineData) (j t : Nat) :
    ∀ i, 8 < (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) i →
      8 ∣ (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) i := fun i hr => by
  by_cases hi : i ≤ t <;> simp only [hi, ↓reduceIte] at hr ⊢ <;> exact pow_dvd8 hr

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **A fold's tail off eight rows** (702 to 735, `m ≠ 3`). -/
theorem tailN {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {r : V} {t : Nat} {st : MachineState} (h : F702 k K m tp j s r t st) (h3 : mOf m j ≠ 3) :
    Eventually stepX (E735 k K m tp j s r t) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hR := h.rd
  have hn32 := hpre.n32
  have htl := h.tl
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
  have hld : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = word st.data.dmem (at' (tabA tp t) o) := fun o ho =>
    load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := (Host.addrOf (k + 735)).toBitVec)
      rfl m1 ho
  have hl0 : ∀ o, o + 8 ≤ 832 → (Sym.load 0 o 8).eval E = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (m := st.data) (r := 0) (off := o) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 735)).toBitVec) rfl m0 ho
  -- Table `t`.
  have hlen := l656_len m j s r htl h.sl
  have hgt : ((l656 m j s r t).set t (tabH r (tbOf m j s t))).getD t tab0 = tabH r (tbOf m j s t) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
  have hTt := hR.tabs.tab t htl
  rw [hgt] at hTt
  have hrow : rows656 m j t t = 2 ^ (mOf m j + 1) := by
    unfold rows656 mOf
    simp only [Nat.lt_irrefl, ↓reduceIte]
    congr 1
    omega
  rw [hrow] at hTt
  have hjs : (tbOf m j s t).state.isSome := by
    have hj := hR.tabs.joined t htl
    rw [hgt] at hj
    have := hj.mpr h.joins
    simpa [tabH] using this
  obtain ⟨st0, hs0⟩ := Option.isSome_iff_exists.mp hjs
  have hlp : 0 < lenAt st.data.dmem (tabA tp t) :=
    len_pos hTt (st := halfSt r st0) (by simp [tabH, hs0]) (Nat.two_pow_pos _)
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (lenAt st.data.dmem (tabA tp t)) := h.r15.trans (toN _)
  have hlB : lenAt st.data.dmem (tabA tp t) < 2 ^ 64 := BitVec.isLt _
  have hmm : (Sym.load 0 224 8).eval E = BitVec.ofNat 64 (mOf m j) := by
    rw [hl0 224 (by decide), show R0 m + BitVec.ofNat 64 224 = G m + BitVec.ofNat 64 192 from r0_add m 192]
    exact h.ws (192, BitVec.ofNat 64 (mOf m j)) (by simp [wsB])
  have hm40 : mOf m j < 2 ^ 64 := by
    have := ConstraintsProveSetupPre.n40 hpre
    unfold mOf
    omega
  have hm : Match E S702y st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
  ok_split w702y_ok2 with kp2 cx2 dx2 si2 di2 sp2 r142 r152 _ra2 w16 ww2 rg2
  refine walk_then hp w702y hwf ⟨rfl, trivial, rfl, trivial, trivial⟩ h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [hr15, test_eq hlB] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [hr15, test_eq hlB] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  · -- `m ≠ 3`, the length nonzero: its word halved, then `field::mul`.
    have kp : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13], reg d1 q = reg st.data q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp2 q hq))
    let XT : BitVec 64 → Prop := fun q => (tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24
    have hf : SameOutside st.data.dmem d1.dmem fun q => XT q ∨ Xof m [(0, 24, 32)] q :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inr ⟨(0, 24, 32), List.mem_singleton_self _, h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨h1, h2⟩
    have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
    obtain ⟨hfa, hfb⟩ := so_split hf
    obtain ⟨hka, hkb⟩ := kept_split (X := XT) hk
    have hXT : ∀ q, XT q → InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
      have hq' : (tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24 := hq
      rw [e2] at hq'
      rw [inRange_iff htn]
      have : 72 * t + 72 ≤ 72 * nA m := by omega
      exact ⟨by omega, by omega⟩
    -- The machine after the length's write alone.
    let dm := midM st.data.dmem d1.dmem XT
    have hBm : Body K m ⟨{ st.data with dmem := dm }, st.pc⟩ :=
      body_blk hpre hB hR.hp hT hfa hXT hka rfl hB.rsp hB.rbp
    have hw16 : word dm (at' (tabA tp t) 16) = word d1.dmem (at' (tabA tp t) 16) :=
      word_congr fun i hi => midM_in (X := XT) ⟨by
        rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega, by
        rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega⟩
    have hd16 : word d1.dmem (at' (tabA tp t) 16) = BitVec.ofNat 64 (lenAt st.data.dmem (tabA tp t) / 2) := by
      rw [show at' (tabA tp t) 16 = tabA tp t + BitVec.ofNat 64 16 from rfl,
        hm1.word hwf (r := 1) (sz := 72) (by rw [rg2]; rfl) rfl (by decide), w16]
      exact h.r14
    have hTb := tabAt_fold hR htl hTt hjs h3 hfa (fun q hq => hq) (hw16.trans hd16)
    have hjb : ((tbOf m j s t).bind r).state.isSome ↔ mOf m j < ((tbOf m j s t).bind r).air.tau :=
      ⟨fun _ => h.joins, fun _ => by simp [Tab.bind, hs0]⟩
    have hrw : ∀ i, i ≠ t → (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) i = rows656 m j t i := by
      intro i hi
      unfold rows656
      by_cases h1 : i < t
      · simp only [h1, show i ≤ t by omega, ↓reduceIte]
      · simp only [h1, show ¬ i ≤ t by omega, ↓reduceIte]
    have hRm := inRounds_tw2 hpre hR (rows_h8 m j t) htl hfa (fun q hq => ⟨hq.1, by have := hq.2; omega⟩) hka
      (rows' := fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) (by simpa using hTb) hjb hrw
    have hbt : boundTab (mOf m j) r (tbOf m j s t) = (tbOf m j s t).bind r := by
      simp only [boundTab, h.joins, ↓reduceIte]
    rw [List.set_set, ← hbt, ← eTabs_eq m j s r htl h.sl] at hRm
    -- `field::mul`.
    have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp2).trans (eval_ptr rfl 24)
    have hXl : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
    obtain ⟨hP, hQ⟩ := mul_call hpre hBm hfb hXl hkb hsp1
    have hTw : word128 st.data.dmem (at' (tabA tp t) 56) = (tbOf m j s t).weight := hTt.weight
    have pa : pair (reg d1 .rsi) (reg d1 .rdi) = (tbOf m j s t).weight := by
      rw [show reg d1 .rsi = _ from hm1.regs .rsi _ si2, show reg d1 .rdi = _ from hm1.regs .rdi _ di2,
        hld 64 (by decide), hld 56 (by decide), ← hTw]
      show _ = pair (word st.data.dmem (at' (tabA tp t) 56 + BitVec.ofNat 64 8))
        (word st.data.dmem (at' (tabA tp t) 56))
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hfac : facOf m j r (tbOf m j s t) = oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r := by
      simp only [facOf, h.joins, ↓reduceIte]
    have pb : pair (reg d1 .rcx) (reg d1 .rdx) = facOf m j r (tbOf m j s t) := by
      rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx2, show reg d1 .rdx = _ from hm1.regs .rdx _ dx2,
        hl0 56 (by decide), hl0 96 (by decide), show R0 m + BitVec.ofNat 64 56 = G m + BitVec.ofNat 64 24 from
        r0_add m 24, show R0 m + BitVec.ofNat 64 96 = G m + BitVec.ofNat 64 64 from r0_add m 64,
        h.ws (24, FieldPowers.hi (oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r)) (by simp [wsB, eW]),
        h.ws (64, FieldPowers.lo (oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r)) (by simp [wsB, eW]), pair_lohi, hfac]
    refine call_leaf hpc1 hc.mul hP fun st2 hpc2 hsp2 hq2 => ?_
    obtain ⟨hd2, hax, hdx, hsv⟩ := hQ st2.data hq2
    rw [pa, pb] at hax hdx
    obtain ⟨hB2, hf2, hk2⟩ := after_mul (pc := st2.pc) hpre hBm (by decide) hfb hkb hm1.df hsp1 (kp .rbp (by simp))
      hd2 hsv hsp2
    have cs : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv.1
    have hR2 := inRounds_walk hpre hRm (rowsB_h8 m j t) (by decide) hf2 hk2 hBm.psSt
    have hwm : WordsAt dm (G m) (wsB m tp j s r) :=
      ConstraintsProveInit.ws_blk hpre hR.hp hT h.ws (by simp [wsB, wsN, eW]) hfa hXT
    refine .done _ ⟨hpc2, hB2, h.lt, h.tl, h.sl, ?_, ?_, ?_, ?_, ?_, hax, hdx,
      wordsAt_miss hpre hwm hf2 (os := [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32]) rfl
        (by decide), hR2, ?_⟩
    · rw [cs .r13 rfl, kp .r13 (by simp)]; exact h.r13
    · rw [cs .r14 rfl, show reg d1 .r14 = _ from hm1.regs .r14 _ r142]
      show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 72) = _
      rw [addB, h.r13]
      simp only [tabA, at', BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
    · rw [cs .rbx rfl, kp .rbx (by simp)]; exact h.rbx
    · rw [cs .r15 rfl, show reg d1 .r15 = _ from hm1.regs .r15 _ r152]; exact hmm
    · rw [cs .r12 rfl, kp .r12 (by simp)]; exact h.r12
    · show Cont _ _ _ (psAt m st2.data.dmem)
      rw [ps_lo hBm hf2 hXl, show psAt m dm = psAt m st.data.dmem from
        StackOpenPs.psOf_congr fun q hq => hfa q fun hx => hR.hp.ps _ hT q hq (hXT q hx)]
      exact h.cont
  · have hc : (!(CmpOp.apply .eq .W64 ((Sym.load 0 224 8).eval E) (BitVec.ofNat 64 3))) = false := hc1.1
    rw [hmm, ConstraintsProveMax.eqN hm40 (by decide)] at hc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
    exact absurd hc h3

/-- **`FoldTailOk` from its case `m = 3`**, the others by `tailN`. -/
theorem foldTailOk_of {k : Nat} (h3 : FoldTail3Ok k K Kc D) : FoldTailOk k K Kc D := by
  intro hp hc m hpre tp j s r t st h
  by_cases hm : mOf m j = 3
  · exact h3 hp hc m hpre tp j s r t st h hm
  · exact tailN hp hc hpre h hm

end

end

end X86.Pilot.ConstraintsProveFoldTail1
