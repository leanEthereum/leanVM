module

public import X86.Pilot.CovKit

/-!
# `coverage::sorted_firsts` at `n >= 2`: from `c40` to the first pass

At 40 the claims and `out` join the heap (`c40n`, the claims as at the entry: `unchanged`); the walk to 46 (`w40`, leaf
3) starts the passes at width 1 from the order `0, 1, ..., n - 1` (`toC46`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

theorem addm1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615)).toNat = x.toNat - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551615 = -1 by decide, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub,
    show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
  omega

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [AllocModel] in
/-- **A range unchanged since the entry**: apart from the cut's dirty ranges, the outer ranges and the heap. -/
theorem unchanged {A : Cut2H} (hA : At2H k m0 fsz O A P g st) {x : BitVec 64} {n : Nat} (hnw : NoWrap x n)
    (hd : ∀ q ∈ A.dirty, ∀ (b : BitVec 64) (sz : Nat), (A.regions g)[q.1]? = some (b, sz) →
      b.toNat + q.2.2 ≤ x.toNat ∨ x.toNat + n ≤ b.toNat + q.2.1)
    (hO : ∀ o ∈ O, Apart x n o.1 o.2) (hH : ∀ y ∈ A.H k g st.data, SepH x n y.1 y.2) :
    ∀ i < n, st.data.dmem.get? (x + BitVec.ofNat 64 i) = m0.dmem.get? (x + BitVec.ofNat 64 i) := by
  intro i hi
  unfold NoWrap at hnw
  have hy : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | ⟨o, ho, hin⟩ | ⟨y, hy', hin⟩
  · have := hd q hq b sz hb
    omega
  · have honw := hA.onw o ho
    unfold NoWrap at honw
    rw [inRange_iff honw] at hin
    have := hO o ho
    unfold Apart at this
    omega
  · exact sep_notIn (hH y hy') hnw (hA.hnw y hy') hi hin

/-- `c40`'s facts with the claims as at the entry. -/
def P40n (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := CovFill.P40 m0 g d ∧ ClKept m0 d

/-- **The claims and `out` join the heap** at 40. -/
theorem addCO (hpre : Pre m0) (hA : At2H k m0 176 (allocO m0 176 120) c40 (CovFill.P40 m0) g st) :
    At2H k m0 176 (allocO m0 176 120) c40n (P40n m0) g st := by
  obtain ⟨-, hb18, hb22, -, -, -, -, hlt⟩ := hA.p
  have h8 : (g Reg64.rdx.idx).toNat * 8 < 2 ^ 64 := by omega
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have hw := hpre.win
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hrdi : g Reg64.rdi.idx = outOf m0 := hA.fixed.regs .rdi
  have hrsi : g Reg64.rsi.idx = clOf m0 := hA.fixed.regs .rsi
  have oW := hpre.oW
  have cW := hpre.cW
  have oc := hpre.oc
  have cnw := hpre.cNw
  have onw := hpre.oNw
  unfold Apart at oW cW oc
  unfold NoWrap at cnw onw
  rw [hW] at oW cW
  have h17 : (g 17).toNat = (rspOf m0).toNat - 176 := by rw [hA.fixed.base_eq, hF]
  have hr : c40.regions g = [(g 17, 184)] := rfl
  have hH : c40.H k g st.data = [(g 18, (g Reg64.rdx.idx).toNat * 8), (g 22, (g Reg64.rdx.idx).toNat * 8)] := by
    show [((Sym.var 18).eval _, (n8S.eval _).toNat), ((Sym.var 22).eval _, (n8S.eval _).toNat)] = _
    rw [CovOne.n8_eval h8, ev_var, ev_var, vars_env]
  have hOc : ∀ o ∈ allocO m0 176 120, Apart (clOf m0) (64 * nOf m0) o.1 o.2 := fun o ho => by
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · unfold Apart
      simp only
      omega
    · exact hpre.cG
  have hcl : ClKept m0 st.data := unchanged hA hpre.cNw (fun q hq b sz hb => by
      simp only [c40, List.mem_singleton] at hq
      subst hq
      rw [hr] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only
      omega) hOc (fun y hy => by
      rw [hH] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact sep_fresh hpre.cMap hb18.born
      · exact sep_fresh hpre.cMap hb22.born)
  have h1 := hA.addHeap rfl (e := (.var Reg64.rsi.idx, n64S)) (x := clOf m0) (l := 64 * nOf m0) (P' := P40n m0) (by
      show ((Sym.var Reg64.rsi.idx).eval _, (n64S.eval _).toNat) = _
      rw [n64S, ev_var, ev_bin, ev_var, ev_lit, vars_env, mul64_toNat (by omega), hrsi, hN, Nat.mul_comm])
    hpre.cNw (fun i hi => (hcl i hi).symm ▸ hpre.cMap i hi) (fun _ o ho => hOc o ho) (fun y hy => by
      rw [hH] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact sepH_comm (sep_fresh hpre.cMap hb18.born)
      · exact sepH_comm (sep_fresh hpre.cMap hb22.born)) (fun r b n hb => by
      rw [hr] at hb
      match r, hb with
      | 0, hb =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr (.inr ?_)
        unfold Apart
        omega) ⟨hA.p, hcl⟩
  have h2 := h1.addHeap rfl (e := (.var Reg64.rdi.idx, .lit 24)) (x := outOf m0) (l := 24) (P' := P40n m0) (by
      show ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat) = _
      rw [ev_var, ev_lit, vars_env, hrdi]
      rfl) hpre.oNw (fun i hi => hA.kept _ (hpre.oMap i hi)) (fun _ o ho => by
      simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · unfold Apart
        simp only
        omega
      · exact hpre.oG) (fun y hy => by
      have hy' : y ∈ c40.H k g st.data ++ [(clOf m0, 64 * nOf m0)] := by
        have e : Cut2H.H { c40 with heap := c40.heap ++ [(.var Reg64.rsi.idx, n64S)], hregs := [] } k g st.data =
            c40.H k g st.data ++ [(clOf m0, 64 * nOf m0)] := by
          show heapOf (c40.heap ++ _) _ = _
          rw [heapOf_append]
          show c40.H k g st.data ++ [((Sym.var Reg64.rsi.idx).eval _, (n64S.eval _).toNat)] = _
          rw [n64S, ev_var, ev_bin, ev_var, ev_lit, vars_env, mul64_toNat (by omega), hrsi, hN, Nat.mul_comm]
        rw [← e]
        exact hy
      rw [hH] at hy'
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with rfl | rfl | rfl
      · exact sepH_comm (sep_fresh hpre.oMap hb18.born)
      · exact sepH_comm (sep_fresh hpre.oMap hb22.born)
      · refine .inr (.inr ?_)
        unfold Apart
        simp only
        omega) (fun r b n hb => by
      rw [hr] at hb
      match r, hb with
      | 0, hb =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr (.inr ?_)
        unfold Apart
        rw [h17]
        omega) h1.p
  exact h2

/-- **40 to the first pass**, `n >= 2`: width 1, the source the order `0, 1, ..., n - 1`. -/
theorem toC46 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c40n (P40n m0) g st)
    (hn2 : 2 ≤ nOf m0) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c46 (P46 m0) g' st') st := by
  obtain ⟨⟨hkp, hb18, hb22, h23, h24, hfill, -, hlt⟩, hcl⟩ := hA.p
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have hNb : g Reg64.rdx.idx = reg m0 .rdx := hA.fixed.regs .rdx
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  refine hA.walk hp w40 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have hc1 := ult_of (x := g Reg64.rdx.idx) (y := BitVec.ofNat 64 2) hc.2.2.1
    simp only [decide_eq_true_eq, h2] at hc1
    omega
  · have hc1 := ult_of (x := g Reg64.rdx.idx) (y := BitVec.ofNat 64 2) hc.2.2.1
    simp only [decide_eq_true_eq, h2] at hc1
    omega
  · have hc1 := ult_of (x := g Reg64.rdx.idx) (y := BitVec.ofNat 64 2) hc.2.1
    simp only [decide_eq_true_eq, h2] at hc1
    omega
  · let E := c40n.envAt k g st.data
    have hb0 : (c40n.regions g)[0]? = some (g 17, 184) := rfl
    have hH : c40n.H k g st.data = [(g 18, nOf m0 * 8), (g 22, nOf m0 * 8), (clOf m0, 64 * nOf m0),
        (outOf m0, 24)] := by
      show [((Sym.var 18).eval _, (n8S.eval _).toNat), ((Sym.var 22).eval _, (n8S.eval _).toNat),
        ((Sym.var Reg64.rsi.idx).eval _, (n64S.eval _).toNat),
        ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat)] = _
      rw [n8S, n64S, ev_bin, ev_bin, ev_var, ev_var, ev_var, ev_var, ev_var, ev_lit, ev_lit, ev_lit, vars_env,
        mul8_toNat (by omega), mul64_toNat (by omega), hN, hA.fixed.regs .rsi, hA.fixed.regs .rdi,
        Nat.mul_comm (nOf m0) 64]
      rfl
    have hx18 : ((g 18, nOf m0 * 8) : BitVec 64 × Nat) ∈ c40n.H k g st.data := by rw [hH]; simp
    have hxc : ((clOf m0, 64 * nOf m0) : BitVec 64 × Nat) ∈ c40n.H k g st.data := by rw [hH]; simp
    have nw18 : (g 18).toNat + nOf m0 * 8 ≤ 2 ^ 64 := hA.hnw _ hx18
    have nwc : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64 := hA.hnw _ hxc
    have ap18 : (g 17).toNat + 184 ≤ (g 18).toNat ∨ (g 18).toNat + nOf m0 * 8 ≤ (g 17).toNat :=
      sep_apart (hA.hout 0 _ _ hb0 rfl _ hx18) (by decide) (by omega)
    have apc : (g 17).toNat + 184 ≤ (clOf m0).toNat ∨ (clOf m0).toNat + 64 * nOf m0 ≤ (g 17).toNat :=
      sep_apart (hA.hout 0 _ _ hb0 rfl _ hxc) (by decide) (by omega)
    have hap0 : ∀ q ∈ [((0 : Nat), (88 : Nat), (96 : Nat))], ∀ (b : BitVec 64) (nr : Nat),
        (c40n.regions g)[q.1]? = some (b, nr) → b = g 17 ∧ nr = 184 := by
      intro q hq b nr hb
      obtain rfl := List.mem_singleton.mp hq
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      exact ⟨hb.1.symm, hb.2.symm⟩
    obtain ⟨hk', hb18', hcl'⟩ := pb_keep hA hm lim40 fit40 nwc (fun q hq b nr hb => by
      obtain ⟨rfl, rfl⟩ := hap0 q hq b nr hb
      unfold Apart
      omega) hb18 hkp hcl
    have hb22' : HeapBlk m0 (g 22) ((g Reg64.rdx.idx).toNat * 8) st1.data :=
      ⟨(hA.live_leaf (reg_memO m0 176 120) hm lim40 fit40 _).trans hb22.lv, hb22.nz, hb22.born⟩
    have hw : Words st1.data (g 18) (List.range (nOf m0)) (nOf m0) := by
      refine words_keep hA hm lim40 (by omega) (fun q hq b nr hb s hs => ?_) (fun s hs => ?_)
      · obtain rfl := List.mem_singleton.mp hq
        obtain ⟨rfl, rfl⟩ := hap0 _ (List.mem_singleton_self _) b nr hb
        dsimp only
        omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_range hs, Option.getD_some]
        exact hfill s (by omega)
    have e25 : At2H.g' [] c40n c46 w40.S3 E 25 = g 18 := g'_lit (v := .var 18) i40 rfl
    have e26 : At2H.g' [] c40n c46 w40.S3 E 26 = g 22 := g'_lit (v := .var 22) i40 rfl
    have e27 : At2H.g' [] c40n c46 w40.S3 E 27 = g Reg64.rdx.idx := g'_lit (v := .var Reg64.rdx.idx) i40 rfl
    have e28 : At2H.g' [] c40n c46 w40.S3 E 28 = g Reg64.rdx.idx := g'_lit (v := .var Reg64.rdx.idx) i40 rfl
    have e29 : At2H.g' [] c40n c46 w40.S3 E 29 = g 23 := g'_lit (v := .var 23) i40 rfl
    have e30 : At2H.g' [] c40n c46 w40.S3 E 30 = g 24 := g'_lit (v := .var 24) i40 rfl
    have e31 : At2H.g' [] c40n c46 w40.S3 E 31 =
        BinOp.apply .add .W64 (g Reg64.rdx.idx) (BitVec.ofNat 64 18446744073709551615) :=
      g'_lit (v := .bin .add .W64 (.var Reg64.rdx.idx) (.lit 18446744073709551615)) i40 rfl
    have e32 : At2H.g' [] c40n c46 w40.S3 E 32 = BitVec.ofNat 64 1 := g'_lit (v := .lit 1) i40 rfl
    refine .done _ ⟨_, hA.next (B := c46) (P' := P46 m0) (σ0 := []) (p := 1) hm hpc ok40 (fun q hq => by cases hq)
      (pw_one (by decide)) (fun q hq => by cases hq) ⟨⟨hk', ?_, ?_, hcl', hn2, by omega, ?_, ?_, ?_, ?_, ?_⟩,
      List.range (nOf m0), ⟨⟨List.Perm.refl _, ⟨0, ?_, ?_⟩, ?_⟩, ?_⟩⟩⟩
    · rw [e25, ← hN]
      exact hb18'
    · rw [e26, ← hN]
      exact hb22'
    · rw [e27, hNb]
    · rw [e28, hNb]
    · rw [e29, h23, hNb]
    · rw [e30, h24, hNb]
    · rw [e31, addm1_toNat (by omega), hN]
      omega
    · rw [wOf, e32]
      rfl
    · rw [Nat.sub_zero, wOf, e32]
      rfl
    · rw [wOf, e32]
      show 1 < nOf m0
      omega
    · rw [e25]
      exact hw

end

end

end X86.Pilot.CovPass
