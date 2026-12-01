module

public import X86.Pilot.NC13BodyF2
public import X86.Pilot.NC13BodyLanes
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): a fold turn's values stored

`wO` stores the turn's eight values `lo + r (lo + hi)` into the group, then the next turn, or after the last the
group's end (no `eq`) or `SplitEq::lanes` (`s220`).
-/

namespace X86.Pilot.NC13BodyF

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN X86.Pilot.NC13BodyLanes
open X86.Pilot.GkrMsgModel (addA add8 mul8 mulU8 accOff)

@[expose] public section

/-- `wO`'s stores: value `e`'s word `h` the lower value's copy XOR the reduced product. -/
theorem wO_out : ([wO.S0, wO.S1, wO.S2].all fun S => (List.range 8).all fun e => (List.range 2).all fun h =>
    loadSym S.mem 1 (16 * e + 8 * h) 8 ==
      .bin .xor .W64 (.load 0 (loc e + 8 * h) 8) (.load 0 (800 + 16 * e + 8 * h) 8)) = true := by
  decide +kernel

theorem wO_1 : (keeps wO.S0 [.rbp, .r14, .r15] && wO.S0.reg .rbx == some (.ptr 0 800) &&
    wO.S0.reg .rsp == some (.ptr 0 32) &&
    wO.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) &&
    wO.S0.reg .r13 == some (.ptr 0 1056) && writesWithin wO.S0 [(1, 0, 128)] && wO.S0.regions == [2368, 128] &&
    keeps wO.S1 [.rbp, .r15] && wO.S1.reg .rbx == some (.load 0 48 8) && wO.S1.reg .rdx == some (.load 0 40 8) &&
    wO.S1.reg .rsp == some (.ptr 0 32) && wO.S1.reg .r13 == some (.load 0 88 8) &&
    writesWithin wO.S1 [(1, 0, 128)] && wO.S1.regions == [2368, 128] &&
    keeps wO.S2 [.rbp, .r15] && wO.S2.reg .rbx == some (.load 0 48 8) && wO.S2.reg .rdx == some (.load 0 80 8) &&
    wO.S2.reg .rsi == some (.load 0 56 8) && wO.S2.reg .rdi == some (.ptr 0 1056) &&
    wO.S2.reg .rsp == some (.ptr 0 24) && wO.S2.reg .r13 == some (.load 0 88 8) &&
    wO.S2.reg .r14 == some (.ptr 0 1056) && writesWithin wO.S2 [(0, 24, 32), (1, 0, 128)] &&
    wO.S2.regions == [2368, 128]) = true := by
  decide +kernel

theorem grpW_fold {m : MachineData} {t task j : Nat} (hnp : pad m t task j = false) (hrs : rSome m = true)
    {i e h : Nat} (he : e < 8) (hh : h < 2) :
    grpW m t task j (16 * i + 2 * e + h) = loV m t task j i e h ^^^ mul8 (rV m) (add8 (loV m t task j i)
      (hiV m t task j i)) e h := by
  simp only [grpW, hnp, hrs, Bool.false_eq_true, ↓reduceIte]
  rw [show (16 * i + 2 * e + h) / 16 = i by omega, show (16 * i + 2 * e + h) / 2 % 8 = e by omega,
    show (16 * i + 2 * e + h) % 2 = h by omega]
  rfl

section
variable [XHostV]

/-- **A turn's values stored**: the next turn, the group's end without `eq`, or through `SplitEq::lanes`. -/
theorem s220 {k : Nat} (hp : Placed code k) (hln : Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post) :
    S220 k := by
  intro m hpre heqp b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hfi := h.fi
  have hgi := hfi.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have ht := hgw.t3
  have hi8 := h.i8
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  have hg := grp_of htc ht hgw.jlt
  have hGn := hP.gNw b task t j hg
  have hGZ := hpre.zGrp b task t j hg
  unfold NoWrap at hGn
  unfold Apart at hGZ
  let gb := grA m t task j + BitVec.ofNat 64 (128 * i)
  have egb : gb.toNat = (grA m t task j).toNat + 128 * i := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmB, hnB⟩ := part_ok (hP.gMap b task t j hg) (hP.gNw b task t j hg) hk (b := gb) (n := 128)
    (by omega) (by omega)
  have aGB : Apart (G m) 2368 gb 128 := by unfold Apart; rw [egb]; omega
  let E := Env.ofMachine st.data [(G m, 2368), (gb, 128)] (fun _ => 0) (Host.addrOf (k + 246)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmB, hnB⟩, trivial⟩ (by simp [E, aGB])
  have hm : Match E SO st.data := by
    have h0 : Match E (init [2368, 128] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm,
        hfi.r13.trans (eval_ptr rfl 1056).symm, hfi.rbx.trans (eval_ptr rfl 800).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := gb) (n := 128) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r12) = _
    rw [hfi.r15, h.r12, show BitVec.ofInt 64 0 = 0 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  ok_split wO_1 with k0 bx0 sp0 r120 r130 ww0 rg0 k1 bx1 dx1 sp1 r131 ww1 rg1 k2 bx2 dx2 si2 di2 sp2 r132 r142 ww2 rg2
  have hld0 : ∀ o, o + 8 ≤ 2368 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho =>
    load_eq (r := 0) rfl hmG ho
  -- What a leaf of `wO` writes: the stack at 24 and the turn's values.
  have leaf : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → lim.all (fun q => q == (0, 24, 32) || q == (1, 0, 128)) = true →
      S.regions = [2368, 128] → ((List.range 8).all fun e => (List.range 2).all fun h =>
        loadSym S.mem 1 (16 * e + 8 * h) 8 ==
          .bin .xor .W64 (.load 0 (loc e + 8 * h) 8) (.load 0 (800 + 16 * e + 8 * h) 8)) = true →
      CallFrame m (SA m) (svWs m) st1.data ∧
      SameOutside st.data.dmem st1.data.dmem (fun p => (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 ∨
        gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) ∧
      (∀ q < 128, 16 * i ≤ q → q < 16 * i + 16 →
        word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q) ∧
      (∀ q < 128, (q < 16 * i ∨ 16 * i + 16 ≤ q) →
        word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
          word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q))) := by
    intro S st1 lim hm1 hww hl hrg hout
    have hf : SameOutside st.data.dmem st1.data.dmem (fun p => (G m).toNat + 24 ≤ p.toNat ∧
        p.toNat < (G m).toNat + 32 ∨ gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) :=
      (hm1.sameOutside_within hwf hww).mono fun p ⟨q, hq, b', sz, hb, h1, h2⟩ => by
        have := List.all_eq_true.mp hl q hq
        simp only [Bool.or_eq_true, beq_iff_eq] at this
        rcases this with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact .inl ⟨h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact .inr ⟨by simpa using h1, h2⟩
    refine ⟨htc.cf.keep hf (fun p hp j' hj h' => ?_) hm1.df (hm1.kept hwf), hf, fun q hq h1 h2 => ?_,
      fun q hq h1 => ?_⟩
    · have := svWs_in hP p hp j' hj
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, q = 16 * i + r := ⟨q - 16 * i, by omega⟩
      have hc := List.all_eq_true.mp (List.all_eq_true.mp hout (r / 2) (List.mem_range.mpr (by omega))) (r % 2)
        (List.mem_range.mpr (by omega))
      simp only [beq_iff_eq] at hc
      have hlr := loc_range (e := r / 2) (by omega)
      rw [show 16 * i + r = 16 * i + 2 * (r / 2) + r % 2 by omega, grpW_fold hfi.np hfi.rs (by omega) (by omega),
        show grA m t task j + BitVec.ofNat 64 (8 * (16 * i + 2 * (r / 2) + r % 2)) =
          gb + BitVec.ofNat 64 (16 * (r / 2) + 8 * (r % 2)) by
            simp only [gb]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 2
            omega,
        hm1.word hwf (r := 1) (sz := 128) (by rw [hrg]; rfl) rfl (by omega), hc]
      show (Sym.load 0 _ 8).eval E ^^^ (Sym.load 0 _ 8).eval E = _
      rw [hld0 _ (by omega), hld0 _ (by omega), h.lo _ (by omega) _ (by omega),
        show 800 + 16 * (r / 2) + 8 * (r % 2) = 800 + 16 * (r / 2) + 8 * (r % 2) from rfl,
        h.red _ (by omega) _ (by omega)]
    · have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
        toNat_add_ofNat _ _ (by omega)
      exact keepW hf (by rw [e]; omega) fun p hp => by
        rw [e]
        have := egb
        omega
  -- The turn's counter and the leaf conditions.
  have hr12 : (Sym.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)).eval E = BitVec.ofNat 64 (128 * (i + 1)) := by
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 18446744073709551488) = _
    rw [h.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hcI : ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E = true
      ↔ i = 7) := by
    show decide ((Sym.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)).eval E = BitVec.ofNat 64 1024) = true ↔ _
    rw [hr12, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    · intro e
      rw [e]
  have hcE : ((SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 56 8) (.load 0 56 8)) (.lit 0)).eval E = true ↔
      eqS m = 0) := by
    show decide (BinOp.apply .and .W64 ((Sym.load 0 56 8).eval E) ((Sym.load 0 56 8).eval E) = BitVec.ofNat 64 0)
      = true ↔ _
    rw [hld0 56 (by decide), hfi.w56, decide_eq_true_eq]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rfl
  -- The group's words after a leaf: the cut through its writes.
  have hXt : ∀ p, ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 ∨
      gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) → InRange (grA m t task j) 1024 p ∨
        ((Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p) := fun p hp => by
    rcases hp with hp | hp
    · exact .inr ⟨by omega, by omega, by unfold Prot; omega⟩
    · exact .inl (by rw [inRange_iff (by omega)]; omega)
  have hv : ∀ (d : MachineData), (∀ q < 128, 16 * i ≤ q → q < 16 * i + 16 →
      word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q) →
      (∀ q < 128, (q < 16 * i ∨ 16 * i + 16 ≤ q) → word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
        word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q))) →
      ∀ q < 128, word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
        word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) ∨
        word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q := fun d hn ho q hq => by
    by_cases h1 : 16 * i ≤ q ∧ q < 16 * i + 16
    · exact .inr (hn q hq h1.1 h1.2)
    · exact .inl (ho q hq (by omega))
  have hall : ∀ (d : MachineData), (∀ q < 128, 16 * i ≤ q → q < 16 * i + 16 →
      word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q) →
      (∀ q < 128, (q < 16 * i ∨ 16 * i + 16 ≤ q) → word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
        word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q))) →
      ∀ q < 16 * (i + 1), word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q :=
    fun d hn ho q hq => by
      by_cases h1 : q < 16 * i
      · rw [ho q (by omega) (.inl h1)]
        exact h.out q h1
      · exact hn q (by omega) (by omega) (by omega)
  have hfwK : ∀ (d : DataMem), SameOutside st.data.dmem d (fun p => (G m).toNat + 24 ≤ p.toNat ∧
      p.toNat < (G m).toNat + 32 ∨ gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) →
      ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 24 ∨ 32 ≤ o) → fwd m d o = fwd m st.data.dmem o :=
    fun d hf o ho h1 => fwd_keep hP hf ho fun p hp => by omega
  refine walk_then hp wO hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- The next turn.
    have hc1 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E =
        false := by simpa [CondsOk, AllOf, SBool.eval] using hc
    have hi : i + 1 < 8 := by
      have : ¬ i = 7 := fun e => by rw [hcI.mpr e] at hc1; cases hc1
      omega
    obtain ⟨hcf1, hf1, hn1, ho1⟩ := leaf _ st1 _ hm1 ww0 (by decide) rg0
      (List.all_eq_true.mp wO_out _ (by simp))
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 32 := (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32)
    have hbp := (keep_reg hm1 k0 .rbp (by simp)).trans htc.rbp
    have hfw := hfwK _ hf1
    refine .done _ (.inl ⟨hpc1, ⟨⟨tc_grp hpre htc hg hf1 hXt (hv _ hn1 ho1) hsp hbp hcf1,
      ⟨ht, hgw.jlt, (hfw 64 (by decide) (by omega)).trans hgw.w64, (hfw 72 (by decide) (by omega)).trans hgw.w72,
        (hfw 88 (by decide) (by omega)).trans hgw.w88, (hfw 176 (by decide) (by omega)).trans hgw.w176⟩,
      (hfw 40 (by decide) (by omega)).trans hgi.w40, (hfw 80 (by decide) (by omega)).trans hgi.w80⟩,
      fun c hc e he c' hc' q hq => (hfw _ (by unfold accOff; omega) (by unfold accOff; omega)).trans
        (hfi.acc c hc e he c' hc' q hq), hfi.np, hfi.rs, (hfw 56 (by decide) (by omega)).trans hfi.w56,
      fun e he hh hh' => (hfw _ (by omega) (by omega)).trans (hfi.splat e he hh hh'),
      (hm1.regs .rbx _ bx0).trans (eval_ptr rfl 800), (hm1.regs .r13 _ r130).trans (eval_ptr rfl 1056),
      (keep_reg hm1 k0 .r14 (by simp)).trans hfi.r14, (keep_reg hm1 k0 .r15 (by simp)).trans hfi.r15⟩, hi,
      (hm1.regs .r12 _ r120).trans hr12, hall _ hn1 ho1⟩)
  · -- Without `eq`: the group's end.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 56 8) (.load 0 56 8)) (.lit 0)).eval E = true ∧
        (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E = true := by
      simpa [CondsOk, AllOf, SBool.eval] using hc
    have heq := hcE.mp hc1.1
    have hi := hcI.mp hc1.2
    subst hi
    obtain ⟨hcf1, hf1, hn1, ho1⟩ := leaf _ st1 _ hm1 ww1 (by decide) rg1
      (List.all_eq_true.mp wO_out _ (by simp))
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 32 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 32)
    have hbp := (keep_reg hm1 k1 .rbp (by simp)).trans htc.rbp
    have hfw := hfwK _ hf1
    refine .done _ (.inr (.inl ⟨hpc1, tc_next (tc_grp hpre htc hg hf1 hXt (hv _ hn1 ho1) hsp hbp hcf1)
      (hall _ hn1 ho1), ⟨ht, hgw.jlt, (hfw 64 (by decide) (by omega)).trans hgw.w64,
        (hfw 72 (by decide) (by omega)).trans hgw.w72, (hfw 88 (by decide) (by omega)).trans hgw.w88,
        (hfw 176 (by decide) (by omega)).trans hgw.w176⟩, fun c hc e he c' hc' q hq => ?_,
      (hm1.regs .rbx _ bx1).trans ((hld0 48 (by decide)).trans htc.w48),
      (hm1.regs .rdx _ dx1).trans ((hld0 40 (by decide)).trans hgi.w40),
      (hm1.regs .r13 _ r131).trans ((hld0 88 (by decide)).trans hgw.w88),
      (keep_reg hm1 k1 .r15 (by simp)).trans hfi.r15⟩))
    rw [hfw _ (by unfold accOff; omega) (by unfold accOff; omega), hfi.acc c hc e he c' hc' q hq, accTo_succ]
    have hz : grpAcc m t task j c = NC13Model.zA := by simp [grpAcc, heq]
    rw [hz]
    simp [addA, NC13Model.zA]
  · -- Through `lanes`.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 56 8) (.load 0 56 8)) (.lit 0)).eval E = false ∧
        (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E = true := by
      simpa [CondsOk, AllOf, SBool.eval] using hc
    have heq : eqS m ≠ 0 := fun e => by rw [hcE.mpr e] at hc1; cases hc1.1
    have hi := hcI.mp hc1.2
    subst hi
    obtain ⟨hcf1, hf1, hn1, ho1⟩ := leaf _ st1 _ hm1 ww2 (by decide) rg2
      (List.all_eq_true.mp wO_out _ (by simp))
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp2).trans (eval_ptr rfl 24)
    refine lanes_step hpre heqp hg heq (kk := gK m task j) (by simp) hcf1 hpc1 hsp
      ((hm1.regs .rdi _ di2).trans (eval_ptr rfl 1056))
      ((hm1.regs .rsi _ si2).trans ((hld0 56 (by decide)).trans hfi.w56))
      ((hm1.regs .rdx _ dx2).trans ((hld0 80 (by decide)).trans hgi.w80)) (htc.frame.trans hf1) (fun p hp => ?_) hln
      fun st2 hpc2 hsp2 hf2 hcf2 hcs2 hlanes => .done _ ?_
    · rcases hp with hp | hp | hp
      · exact frT_wr hp
      · exact .inr (.inr (by rw [inRange_iff (by omega)]; omega))
      · exact .inr (.inl ⟨b, task, t, j, hg, by rw [inRange_iff (by omega)]; omega⟩)
    have hX2 : ∀ p, ((G m).toNat - 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24 ∨
        (G m).toNat + 1056 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1184) → FIOk m p := fun p hp => by
      unfold FIOk Prot; omega
    have hf := hf1.trans hf2
    have hfw : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → (o + 8 ≤ 1056 ∨ 1184 ≤ o) →
        fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h1 h2 => fwd_keep hP hf ho fun p hp => by
      rcases hp with hp | hp <;> omega
    have hbp := (hcs2 .rbp rfl).trans ((keep_reg hm1 k2 .rbp (by simp)).trans htc.rbp)
    have hout : ∀ q < 128, word st2.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q :=
      fun q hq => (out_keep hpre hg hf2 hX2 hq).trans (hall _ hn1 ho1 q (by omega))
    refine .inr (.inr ⟨hpc2, ⟨tc_grp hpre htc hg hf (fun p hp => by
        rcases hp with hp | hp
        · exact hXt p hp
        · have := hX2 p hp
          exact .inr ⟨this.1, this.2.1, this.2.2.1⟩)
        (fun q hq => .inr (hout q hq)) hsp2 hbp hcf2,
      ⟨ht, hgw.jlt, (hfw 64 (by decide) (by omega) (by omega)).trans hgw.w64,
        (hfw 72 (by decide) (by omega) (by omega)).trans hgw.w72,
        (hfw 88 (by decide) (by omega) (by omega)).trans hgw.w88,
        (hfw 176 (by decide) (by omega) (by omega)).trans hgw.w176⟩,
      (hfw 40 (by decide) (by omega) (by omega)).trans hgi.w40,
      (hfw 80 (by decide) (by omega) (by omega)).trans hgi.w80⟩,
      fun c hc e he c' hc' q hq => (hfw _ (by unfold accOff; omega) (by unfold accOff; omega)
        (by unfold accOff; omega)).trans (hfi.acc c hc e he c' hc' q hq), hfi.np, hfi.rs, heq, hout, hlanes,
      (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx2).trans ((hld0 48 (by decide)).trans htc.w48)),
      (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r132).trans ((hld0 88 (by decide)).trans hgw.w88)),
      (hcs2 .r14 rfl).trans ((hm1.regs .r14 _ r142).trans (eval_ptr rfl 1056)),
      (hcs2 .r15 rfl).trans ((keep_reg hm1 k2 .r15 (by simp)).trans hfi.r15)⟩)

end

end

end X86.Pilot.NC13BodyF
