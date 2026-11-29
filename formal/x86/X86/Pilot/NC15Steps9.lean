module

public import X86.Pilot.NC15Steps8

/-!
# `combine_rows`' fold block task: a slot turn

Slot `t` of row `i`: both limbs' products by the row word XORed into the slot's halves; the next slot's turn, or past
the row (`tstep`).
-/

namespace X86.Pilot.NC15Steps9

open X86.Sym X86.Cfg X86.Code.F.New_call_15 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Pilot.NC15Steps8
open X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- Row `i`'s term, `i` past the block's start. -/
theorem term_eq {m : MachineData} {b i t j : Nat} (hi : loT m b ≤ i) (ht : t < wF m) :
    termW m (loT m b + (i - loT m b)) t j =
      (BitVec.clmul (wt m i (j / 2)) (row m i t)).extractLsb' (64 * (j % 2)) 64 := by
  rw [show loT m b + (i - loT m b) = i by omega]
  unfold termW
  simp only [ht, ↓reduceIte]

omit [AllocModel] in
/-- Past slot `nT`, a row's term is zero. -/
theorem term_zero {m : MachineData} {i t j : Nat} (ht : t < wA m) (hn : nT m ≤ t) : termW m i t j = 0 := by
  have : ¬t < wF m := by unfold nT at hn; omega
  unfold termW
  simp only [this, ↓reduceIte]

variable [Host]

/-- **A slot turn**: slot `t` past row `i`; the next slot's turn, or past the row. -/
theorem tstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i t : Nat} {p : BitVec 64}
    (st : MachineState) (hT : T74 k m b i t p st) :
    Eventually (step1 Host.exe) (fun st' => T74 k m b i (t + 1) p st' ∨ C103 k m b i p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hR := hT.rw
  have hBk := hR.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  obtain ⟨hwl, hrl⟩ := hpre.inb b hBk.ge hBk.lt hR.lohi
  have hi1 := hT.i1
  have hi2 := hT.i2
  have ht2 := hT.t2
  have htA : t < wA m := Nat.lt_of_lt_of_le ht2 (Nat.min_le_left _ _)
  have htF : t < wF m := Nat.lt_of_lt_of_le ht2 (Nat.min_le_right _ _)
  have hw : wA m ≠ 0 := by omega
  have hBl := hBk.acc.blk hw
  have hwF : wF m * i + wF m ≤ rlen m := by
    have : wF m * (i + 1) ≤ wF m * hiT m b := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm] at hrl
    omega
  have hrw : 8 * (wF m * i + t) + 8 ≤ 8 * rlen m := by omega
  have hst : 32 * t + 32 ≤ 32 * wA m := by omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmR : Mapped st.data.dmem (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 := (ro_map hB hpre.rC).shift hrw
  have hnR : NoWrap (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 := hpre.rC.nw.shift hrw (by decide)
  have hmS : Mapped st.data.dmem (p + BitVec.ofNat 64 (32 * t)) 32 := hBl.map.shift hst
  have hnS : NoWrap (p + BitVec.ofNat 64 (32 * t)) 32 := hBl.nw.shift hst (by decide)
  have aGR : Apart (G m) 240 (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 :=
    (ro_apartG hpre hpre.rC).part hnG hpre.rC.nw hrw (by decide) (by decide)
  have aGS : Apart (G m) 240 (p + BitVec.ofNat 64 (32 * t)) 32 :=
    (blk_apartM hBl (by omega) (mapG hpre (Kept.refl _)).1 (by decide) hnG).symm.part hnG hBl.nw hst (by decide)
      (by decide)
  have aRS : Apart (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 (p + BitVec.ofNat 64 (32 * t)) 32 :=
    (blk_apartM hBl (by omega) hpre.rC.map (by omega) hpre.rC.nw).symm.shift hpre.rC.nw hBl.nw hrw hst
      (by decide) (by decide)
  let E := Env.ofMachine st.data [(G m, 240), (rP m + BitVec.ofNat 64 (8 * (wF m * i + t)), 8),
    (p + BitVec.ofNat 64 (32 * t), 32)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmR, hnR⟩, ⟨hmS, hnS⟩, trivial⟩ (by simp [E, aGR, aGS, aRS])
  have ht64 : t < 2 ^ 64 := by have := (wAW m).isLt; unfold wA at htA; omega
  have hm : Match E S74 st.data := by
    have h0 : Match E (init [240, 8, 32] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlign (r := 2) (k := 4) ?_
    · rw [Env.base_eq (b := rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) (n := 8) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hT.r9, hT.r12, add_eq, mul_nat, ofNat_toNat_lt ht64, ofNat_toNat_lt (by decide)]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    · rw [Env.base_eq (b := p + BitVec.ofNat 64 (32 * t)) (n := 32) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 5)) = _
      rw [hR.rsi, hT.r12, shl5, add_eq, ofNat_toNat_lt ht64]
      simp
    · rw [Env.base_eq (b := p + BitVec.ofNat 64 (32 * t)) (n := 32) rfl]
      have hn := hBl.nw
      unfold NoWrap at hn
      have := hBl.al
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hr10 : (Sym.reg .r10).eval E = wt m i 0 := hT.r10
  have hr11 : (Sym.reg .r11).eval E = wt m i 1 := hT.r11
  have hrow : (Sym.load 1 0 8).eval E = row m i t := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hmR (by decide), BitVec.add_zero, ro_wd hpre hb hB hpre.rC hrw]
    rfl
  have hold : ∀ o, o + 8 ≤ 32 → (Sym.load 2 o 8).eval E =
      word st.data.dmem (p + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 2) rfl hmS ho
  have hv0 : ∀ j < 4, word st.data.dmem (p + BitVec.ofNat 64 (32 * t + 8 * j)) = accV m b (i - loT m b) t j :=
    fun j hj => by
      have := hT.vals t htA j hj
      simp only [Nat.lt_irrefl, ↓reduceIte] at this
      exact this
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.reg .r8))).eval E =
      c → (c = true ↔ t + 1 ≠ nT m) := by
    intro c hc
    have hn64 : nT m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (wAW m).isLt
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, show E.regs .r12 = _ from hT.r12, show E.regs .r8 = _ from hT.r8, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt (by omega), ofNat_toNat_lt hn64] at this
  ok_split w74_0 with hkp hpt hrg hmi hww hrr
  have after : ∀ st1 : MachineState, Match E w74.S0 st1.data → Rw m b p st1.data ∧
      (∀ t' < wA m, ∀ j < 4, word st1.data.dmem (p + BitVec.ofNat 64 (32 * t' + 8 * j)) =
        accV m b (if t' < t + 1 then i + 1 - loT m b else i - loT m b) t' j) ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 i ∧ st1.data.regs.get64 .r8 = BitVec.ofNat 64 (nT m) ∧
      st1.data.regs.get64 .r9 = rP m + BitVec.ofNat 64 (8 * (wF m * i)) ∧ st1.data.regs.get64 .r10 = wt m i 0 ∧
      st1.data.regs.get64 .r11 = wt m i 1 ∧ st1.data.regs.get64 .r12 = BitVec.ofNat 64 (t + 1) := by
    intro st1 hm1
    have hfS : SameOutside st.data.dmem st1.data.dmem
        (fun q => FrL m [(112, 144), (160, 176)] q ∨ InRange (p + BitVec.ofNat 64 (32 * t)) 32 q) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨w, hw', b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(112, 144), by simp, h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(160, 176), by simp, h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          refine .inr ?_
          unfold NoWrap at hnS
          rw [inRange_iff hnS]
          simp only at h1 h2
          omega
    have hR1 := rw_keepS hpre hR htA hfS (by decide) (by decide) (by decide) hm1.df (hm1.kept hwf)
      (rg_of hm1 rfl hpt) (hm1.regs .rsi _ (kp_of hkp (by simp))) (hm1.regs .rdi _ (kp_of hkp (by simp)))
    have hnew : ∀ j < 4, word st1.data.dmem (p + BitVec.ofNat 64 (32 * t + 8 * j)) =
        accV m b (i + 1 - loT m b) t j := fun j hj => by
      rw [show i + 1 - loT m b = (i - loT m b) + 1 by omega, accV_succ, term_eq hi1 htF, ← hv0 j hj, ← add_off,
        hm1.word hwf (r := 2) (o := 8 * j) (sz := 32) (by rw [hrr]; rfl) rfl (by omega)]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      all_goals simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod]
      · rw [mem_of hmi (s := slotS (.reg .r10) 0 0) (by simp), slot0, cS0, hr10, hrow, hold 0 (by decide),
          BitVec.xor_comm]
      · rw [mem_of hmi (s := slotS (.reg .r10) 0 1) (by simp), slot1, cS1, hr10, hrow, hold 8 (by decide),
          BitVec.xor_comm]
      · rw [mem_of hmi (s := slotS (.reg .r11) 16 0) (by simp), slot0, cS0, hr11, hrow, hold 16 (by decide),
          BitVec.xor_comm]
      · rw [mem_of hmi (s := slotS (.reg .r11) 16 1) (by simp), slot1, cS1, hr11, hrow, hold 24 (by decide),
          BitVec.xor_comm]
    have hkeep : ∀ t' < wA m, t' ≠ t → ∀ j < 4, word st1.data.dmem (p + BitVec.ofNat 64 (32 * t' + 8 * j)) =
        word st.data.dmem (p + BitVec.ofNat 64 (32 * t' + 8 * j)) := fun t' ht' hne j hj =>
      hfS.word fun i' hi' hx => by
        rw [add_off] at hx
        have hn := hBl.nw
        have hn2 := hnS
        unfold NoWrap at hn hn2
        rcases hx with hx | hx
        · exact T_notBlk hpre hBl (frL_T hpre (by decide) hx)
            (by rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]; omega)
        · rw [inRange_iff hn2, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
          omega
    refine ⟨hR1, fun t' ht' j hj => ?_, (hm1.regs .rax _ (kp_of hkp (by simp))).trans hT.rax,
      (hm1.regs .r8 _ (kp_of hkp (by simp))).trans hT.r8, (hm1.regs .r9 _ (kp_of hkp (by simp))).trans hT.r9,
      (hm1.regs .r10 _ (kp_of hkp (by simp))).trans hT.r10, (hm1.regs .r11 _ (kp_of hkp (by simp))).trans hT.r11,
      ?_⟩
    · rcases Nat.lt_trichotomy t' t with h | rfl | h
      · simp only [show t' < t + 1 from by omega, ↓reduceIte]
        rw [hkeep t' ht' (by omega) j hj]
        have := hT.vals t' ht' j hj
        simp only [show t' < t from h, ↓reduceIte] at this
        exact this
      · simp only [show t' < t' + 1 from by omega, ↓reduceIte]
        exact hnew j hj
      · simp only [show ¬t' < t + 1 from by omega, ↓reduceIte]
        rw [hkeep t' ht' (by omega) j hj]
        have := hT.vals t' ht' j hj
        simp only [show ¬t' < t from by omega, ↓reduceIte] at this
        exact this
    · rw [hm1.regs .r12 _ (regs_of hrg (s := .bin .add .W64 (.reg .r12) (.lit 1)) (by simp))]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hT.r12, add_eq, ← BitVec.ofNat_add]
  refine walk_then hp w74 hwf (by walk_ret) hT.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hne := (hcond _ hc.1).mp rfl
    obtain ⟨hR1, hv, hax, h8, h9, h10, h11, h12⟩ := after st1 hm1
    exact ⟨hpc1, hR1, hi1, hi2, by omega, hax, h8, h9, h10, h11, h12, hv⟩
  · have he : t + 1 = nT m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hR1, hv, hax, -, -, -, -, -⟩ := after st1 hm1
    refine ⟨hpc1, hR1, hi1, hi2, hax, fun t' ht' j hj => ?_⟩
    have := hv t' ht' j hj
    by_cases h : t' < t + 1
    · simp only [h, ↓reduceIte] at this
      exact this
    · simp only [h, ↓reduceIte] at this
      rw [this, show i + 1 - loT m b = (i - loT m b) + 1 by omega, accV_succ, term_zero ht' (by omega)]
      exact BitVec.xor_zero.symm
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)

end

end X86.Pilot.NC15Steps9
