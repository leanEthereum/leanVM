module

public import X86.Pilot.TensorTurnKit

/-!
# `whir_induce::tensor`: a turn of the multiply loop

Element `len + j` times `x` (`mulF64`, `XmulXAt.redT`), then the next turn, the next outer head, or the return.
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Pilot.TensorWalks
open X86.Code.F.Whir_induce_tensor_7ea3d1ab

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem tAt_succ {m : MachineData} {i : Nat} (hi : i < nOf m) :
    tAt m (i + 1) = step (tAt m i) (xAt m i) := by
  unfold tAt
  have hl : i < (xs m).length := by unfold xs; rw [length_vals]; exact hi
  rw [tens_take_succ hl]
  congr 1
  unfold xs xAt
  exact vals_get _ _ hi

/-- **A turn**: element `len + j` multiplied by `x`; then the next turn, the next outer head or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c j : Nat}
    {st : MachineState} (hI : In k m i p c j st) :
    Eventually (stepX) (fun st' => In k m i p c (j + 1) st' ∨ Hd k m (i + 1) p c st' ∨ Ret m st') st := by
  have hc := hI.core
  have hk := hc.cf.kept
  have hb := hc.blk
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hRm, hRn⟩ := frameAt hpre hk
  have hRm0 : Mapped m.dmem (B m) 104 := (Stk.mono hpre.stk (fr := 96) (by omega)).frame.1
  have hRn' := hRn
  unfold NoWrap at hRn'
  have hlt0 := hc.lt
  have hn59 := hpre.n59
  have hp58 : 2 ^ i ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hjl := hI.lt
  have hle := hI.le
  have bNw := hb.nw
  unfold NoWrap at bNw
  have oW := hpre.oW
  have oN := hpre.oNw
  unfold NoWrap at oN
  unfold Apart at oW
  have aBo : Apart (B m) 104 (outOf m) 24 := by unfold Apart; omega
  unfold Apart at aBo
  have hpe : (p + BitVec.ofNat 64 (8 * (2 ^ i + j))).toNat = p.toNat + 8 * (2 ^ i + j) :=
    toNat_add_ofNat _ _ (by omega)
  have aPB : Apart p (c * 8) (B m) 104 := born_apart hb.born hb.nw hRm0 (by omega) (by decide)
  have aPo : Apart p (c * 8) (outOf m) 24 := born_apart hb.born hb.nw hpre.oMap (by omega) (by decide)
  unfold Apart at aPB aPo
  have hEm : Mapped st.data.dmem (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8 := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb.map _ (by omega)
  have hEn : NoWrap (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8 := by unfold NoWrap; omega
  have aEB : (p + BitVec.ofNat 64 (8 * (2 ^ i + j))).toNat + 8 ≤ (B m).toNat ∨
      (B m).toNat + 104 ≤ (p + BitVec.ofNat 64 (8 * (2 ^ i + j))).toNat := by rw [hpe]; omega
  have aEo : (p + BitVec.ofNat 64 (8 * (2 ^ i + j))).toNat + 8 ≤ (outOf m).toNat ∨
      (outOf m).toNat + 24 ≤ (p + BitVec.ofNat 64 (8 * (2 ^ i + j))).toNat := by rw [hpe]; omega
  let E := Env.ofMachine st.data [(B m, 104), (p + BitVec.ofNat 64 (8 * (2 ^ i + j)), 8), (outOf m, 24)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hRm, hRn⟩, ⟨hEm, hEn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩] [aEB, aEo, aBo]
  have hm : Match E S46 st.data := by
    have h0 : Match E (init [104, 8, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withVReg .mm0 ?_
    · show BinOp.apply .add .W64 (reg st.data .r12) (reg st.data .rax) = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := p + BitVec.ofNat 64 (8 * (2 ^ i + j))) (n := 8) rfl, hI.r12, hI.rax,
        show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show E.load 0 32 8 = E.base 2 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl hRm (by decide), hc.w32, Env.base_eq (b := outOf m) (n := 24) rfl,
        show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
    · rw [hI.zmm]
      show _ = (((Sym.lit 0).eval E ++ (Sym.lit 0).eval E) ++
        ((Sym.lit 0).eval E ++ (Sym.reg .r15).eval E)).zeroExtend 512
      rw [show (Sym.reg .r15).eval E = xAt m i from hI.r15]
      rfl
  ok_split w46_ok with hsp0 hax0 hkp0 hq0 hz0 hww0 hr0 hsp1 h141 hkp1 hq1 hww1 hr1 hsp2 hpops2 hq2 hO0 hO8 hO16
    hww2 hr2
  have htl : (tAt m i).length = 2 ^ i := by
    unfold tAt
    rw [length_tens, List.length_take, xs, length_vals, Nat.min_eq_left (by omega)]
  have hload : (Sym.load 1 0 8).eval E = (tAt m i)[j]'(by omega) := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hEm (by decide), BitVec.add_zero, word_of_vals hI.vals (j := 2 ^ i + j) (by omega)]
    have h := half_get (tAt m i) (xAt m i) (j := j) (by omega)
    simp only [htl] at h
    exact h
  have hprod : prodS.eval E = XmulXAt.mulF64 ((tAt m i)[j]'(by omega)) (xAt m i) := by
    unfold prodS
    rw [XmulXAt.redT_eval, hload, show (Sym.reg .r15).eval E = xAt m i from hI.r15]
  have hL16 : 16 * 2 ^ i < 2 ^ 64 := by omega
  have hnw2 : NoWrap p (8 * (2 * 2 ^ i)) := by unfold NoWrap; omega
  have hRG : Apart (B m) 104 base size := (Stk.mono hpre.stk (fr := 96) (by omega)).frameG
  have b0 := base_nw (self := ‹AllocModel›)
  have bG := hb.g
  have oG := hpre.oG
  unfold Apart at hRG bG oG
  unfold NoWrap at b0
  have hBe : ∀ j, j < 104 → (B m + BitVec.ofNat 64 j).toNat = (B m).toNat + j := fun j hj =>
    toNat_add_ofNat _ _ (by omega)
  have hinE : ∀ {q : BitVec 64}, InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8 q →
      p.toNat + 8 * (2 ^ i + j) ≤ q.toNat ∧ q.toNat < p.toNat + 8 * (2 ^ i + j) + 8 := fun h => by
    rw [inRange_iff hEn, hpe] at h; exact h
  have hXw : ∀ j', 8 ≤ j' → j' < 48 → ¬InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8
      (B m + BitVec.ofNat 64 j') := fun j' h1 h2 hx => by
    have := hinE hx; rw [hBe j' (by omega)] at this; omega
  have hXF : ∀ q, InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8 q → Fr m q := fun q hq =>
    .inl (born_get hb.born (hq.widen (by omega) hb.nw (by decide)))
  have hEG : ∀ t < size, ¬InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8 (base + BitVec.ofNat 64 t) :=
    fun t ht hx => by have := hinE hx; rw [toNat_add_ofNat _ _ (by omega)] at this; omega
  have hcx : E.regs .rcx = BitVec.ofNat 64 (16 * 2 ^ i) := hI.rcx
  have hax : E.regs .rax = BitVec.ofNat 64 (8 * (2 ^ i + j)) := hI.rax
  have hsN := hpre.sNw
  unfold NoWrap at hsN
  have h40 : E.load 0 40 8 = sOf m + BitVec.ofNat 64 (8 * nOf m) := by
    rw [load_eq (r := 0) rfl hRm (by decide)]; exact hc.w40
  -- The element's new word, and the vector after the store.
  have hnew : ∀ {S : SState} {d : MachineData}, Match E S d → S.regions[1]? = some 8 → loadSym S.mem 1 0 8 = prodS →
      word d.dmem (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) = XmulXAt.mulF64 ((tAt m i)[j]'(by omega)) (xAt m i) :=
    fun hmS hrS hqS => by
      have h := hmS.word hwf (r := 1) (sz := 8) hrS rfl (o := 0) (by decide)
      rw [BitVec.add_zero, hqS] at h
      exact h.trans hprod
  have hvals : ∀ {d : MachineData},
      SameOutside st.data.dmem d.dmem (InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8) →
      word d.dmem (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) = XmulXAt.mulF64 ((tAt m i)[j]'(by omega)) (xAt m i) →
      vals d.dmem p (2 * 2 ^ i) = half (tAt m i) (xAt m i) (j + 1) := fun hf hw => by
    rw [vals_set (j := 2 ^ i + j) (by omega) hnw2 hf hw, hI.vals]
    have h := half_succ (tAt m i) (xAt m i) (j := j) (by omega)
    simp only [htl] at h
    exact h
  refine walk_then hp w46 hwf (by walk_ret) hI.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr (.inl ?_)), fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr (.inr ?_)),
    trivial⟩
  · -- The next turn.
    have hj1 : j + 1 < 2 ^ i := (inner_test hL16 hjl hcx hax hc1.1).mp rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8) := by
      have h := hm1.sameOutside_range hwf hww0 (r := 1) (b := p + BitVec.ofNat 64 (8 * (2 ^ i + j))) (sz := 8)
        (lo := 0) (hi := 8) rfl hEn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf1 : CallFrame m (B m) (ws m) st1.data := hc.cf.walk hm1 hwf hww0 (r := 0) (sz := 104) rfl rfl
      fun q hq hne b sz' hb' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        unfold Apart; omega
    have hC := hc.frame hf1 hXw hXF hcf1 (hm1.regs .r14 _ (keeps_reg hkp0 (q := .r14) (by simp)))
      (live_keep hf1 hEG) (hm1.kept hwf)
    refine ⟨hpc1, hC, ?_, (hm1.regs .rcx _ (keeps_reg hkp0 (q := .rcx) (by simp))).trans hI.rcx,
      (hm1.regs .rbx _ (keeps_reg hkp0 (q := .rbx) (by simp))).trans hI.rbx,
      (hm1.regs .r12 _ (keeps_reg hkp0 (q := .r12) (by simp))).trans hI.r12,
      (hm1.regs .r13 _ (keeps_reg hkp0 (q := .r13) (by simp))).trans hI.r13,
      (hm1.regs .rbp _ (keeps_reg hkp0 (q := .rbp) (by simp))).trans hI.rbp,
      (hm1.regs .r15 _ (keeps_reg hkp0 (q := .r15) (by simp))).trans hI.r15, ?_,
      (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8), hj1, hle, hI.le4,
      hvals hf1 (hnew hm1 (by rw [hr0]; rfl) hq0)⟩
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ hax0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rax) = _
      rw [hax]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
      omega
    · rw [hm1.vregs .mm0 _ hz0]
      show (((Sym.lit 0).eval E ++ (Sym.lit 0).eval E) ++ ((Sym.lit 0).eval E ++ (Sym.reg .r15).eval E)).zeroExtend 512
        = _
      rw [show (Sym.reg .r15).eval E = xAt m i from hI.r15]
      rfl
  · -- The next outer head.
    have hi1 : i + 1 < nOf m := (outer_test hsN hlt0 hc.r14 h40 hc1.1).mp rfl
    have hj1 : j + 1 = 2 ^ i := by
      have h := inner_test hL16 hjl hcx hax hc1.2.1
      simp only [Bool.false_eq_true, false_iff] at h
      omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 1) (b := p + BitVec.ofNat 64 (8 * (2 ^ i + j))) (sz := 8)
        (lo := 0) (hi := 8) rfl hEn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf1 : CallFrame m (B m) (ws m) st1.data := hc.cf.walk hm1 hwf hww1 (r := 0) (sz := 104) rfl rfl
      fun q hq hne b sz' hb' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        unfold Apart; omega
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    have h14 : reg st1.data .r14 = sOf m + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ h141]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .r14) = _
      rw [hc.r14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hC := hc.move hf1 hXw hXF hcf1 (live_keep hf1 hEG) (hm1.kept hwf) hi1 h14 hpow
    refine ⟨hpc1, hC, (hm1.regs .rbx _ (keeps_reg hkp1 (q := .rbx) (by simp))).trans hI.rbx,
      (hm1.regs .r12 _ (keeps_reg hkp1 (q := .r12) (by simp))).trans hI.r12,
      (hm1.regs .rbp _ (keeps_reg hkp1 (q := .rbp) (by simp))).trans (hI.rbp.trans (by rw [hpow])),
      (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8), by omega, by have := hI.le4; omega, ?_⟩
    rw [hpow, hvals hf1 (hnew hm1 (by rw [hr1]; rfl) hq1), hj1, ← htl, half_full, tAt_succ hlt0]
  · -- The return: `out` the vector.
    have hi1 : i + 1 = nOf m := by
      have h := outer_test hsN hlt0 hc.r14 h40 hc1.1
      simp only [Bool.false_eq_true, false_iff] at h
      omega
    have hj1 : j + 1 = 2 ^ i := by
      have h := inner_test hL16 hjl hcx hax hc1.2.1
      simp only [Bool.false_eq_true, false_iff] at h
      omega
    have hpow : 2 ^ nOf m = 2 * 2 ^ i := by rw [← hi1, Nat.pow_succ, Nat.mul_comm]
    have hw := hm1.sameOutside_within hwf hww2
    have hf2 : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (p + BitVec.ofNat 64 (8 * (2 ^ i + j))) 8 q ∨
        InRange (outOf m) 24 q) := hw.mono fun q ⟨pr, hpr, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        dsimp only at h1 h2
        exact .inl ((inRange_iff hEn).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        dsimp only at h1 h2
        exact .inr ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_keep hf2 fun t ht hx => by
      rcases hx with hx | hx
      · exact hEG t ht hx
      · rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at hx; omega
    have hWo : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym w46.S2.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 24) (by rw [hr2]; rfl) rfl ho
    have hld : ∀ o, o + 8 ≤ 104 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hRm ho
    have hc64 : c < 2 ^ 64 := by have := hb.c63; omega
    have hp1' : ptrO m st1.data = p := by
      unfold ptrO; rw [hWo 8 (by decide), hO8, hld 16 (by decide), hc.w16]
    have hc1' : capO m st1.data = c := by
      unfold capO
      have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hO0, hld 8 (by decide), hc.w8, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hc64
    have hvals2 : vals st1.data.dmem p (2 * 2 ^ i) = half (tAt m i) (xAt m i) (j + 1) := by
      rw [vals_set2 (j := 2 ^ i + j) (by omega) hnw2 hf2 (fun t ht hx => by
          have := mapped_in hpre.oMap hx
          rw [hb.born t (by omega)] at this
          exact absurd this (by decide)) (hnew hm1 (by rw [hr2]; rfl) hq2), hI.vals]
      have h := half_succ (tAt m i) (xAt m i) (j := j) (by omega)
      simp only [htl] at h
      exact h
    have hpop : ∀ q ∈ pops, q.2 + 8 ≤ 104 ∧ word st.data.dmem (B m + BitVec.ofNat 64 q.2) = reg m q.1 := by
      intro q hq
      simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hc.cf.words (48, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (56, reg m .r12) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (64, reg m .r13) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (72, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (80, reg m .r15) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (88, reg m .rbp) (by simp [ws])⟩
    refine ⟨exit_ret (r := 0) rfl hRm (o := 96) (by decide)
        (hc.cf.words (96, word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp2 (k := 104) (b104 (by omega) hr8), ?_, ?_, by rw [hc1', hpow]; exact hle, ?_, ?_,
      ⟨exit_saved hm1 (r := 0) rfl hRm hpops2 hpop (fun q hq hn' => by cases q <;> simp [calleeSaved, pops] at hq hn'),
        hk.trans hk1, hm1.df.trans hc.cf.df⟩⟩
    · rw [hWo 16 (by decide), hO16, hld 24 (by decide), hc.w24, hpow]
    · rw [hp1', hc1']
      exact hb.keep hl1 hk1
    · rw [hp1', hpow, hvals2, hj1, ← htl, half_full, ← tAt_succ hlt0, hi1]
      unfold tAt
      rw [List.take_of_length_le (by unfold xs; rw [length_vals]; omega)]
    · exact (hc.fr.trans hf2).mono fun q hq => by
        rcases hq with hq | hq | hq
        · exact .inr hq
        · exact .inr (hXF q hq)
        · exact .inl hq

end

end

end X86.Pilot.Tensor
