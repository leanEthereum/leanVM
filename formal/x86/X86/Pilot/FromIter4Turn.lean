module

public import X86.Pilot.FromIter4Loop
public meta import X86.Sym

/-!
# `Vec<E>::from_iter` over a slice of `F128`: a turn of the copy loop

Element `i` moved from the slice to the block (regions 1 and 2 of the walk); the head with `i + 1`, or `out` and the
return.
-/

namespace X86.Pilot.FromIter4

open X86.Sym X86.Code.F.From_iter_d085f9ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A turn**: element `i` moved; the head with `i + 1`, or `out` and the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat}
    (st : MachineState) (hH : Head k m p i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (i + 1) st') st := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hl16 := h.l16
  have hl63 := h.l63
  have hlt := hH.lt
  have hF := hH.fresh
  have hFn := hF.1
  have sN := sNw h
  have o0 := h.oNw
  have r0 := fN
  unfold NoWrap at hFn sN o0 r0
  have hn : 0 < lenOf m := by unfold cntOf at hlt; omega
  have h16 : 16 * i + 16 ≤ lenOf m := by unfold cntOf at hlt; omega
  have aRp : Apart p (lenOf m) (R 80 m) 88 := AllocZeroed.fresh_apart hF hn fM (by decide) fN
  have aop : Apart p (lenOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF hn h.oMap (by decide) h.oNw
  have asp : Apart p (lenOf m) (srcOf m) (lenOf m) := AllocZeroed.fresh_apart hF hn h.sMap hn (sNw h)
  have hk := hH.cf.kept
  have hs1 : (srcOf m + BitVec.ofNat 64 (16 * i)).toNat = (srcOf m).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hd1 : (p + BitVec.ofNat 64 (16 * i)).toNat = p.toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hsm : Mapped st.data.dmem (srcOf m + BitVec.ofNat 64 (16 * i)) 16 := (h.sMap.shift (by omega)).of_kept hk
  have hdm : Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * i)) 16 := hF.2.2.1.shift (by omega)
  have hsn : NoWrap (srcOf m + BitVec.ofNat 64 (16 * i)) 16 := (sNw h).shift (by omega) (by decide)
  have hdn : NoWrap (p + BitVec.ofNat 64 (16 * i)) 16 := hF.1.shift (by omega) (by decide)
  have fM1 := fM.of_kept hk
  have oM1 := h.oMap.of_kept hk
  have a7 : Apart (R 80 m) 88 (p + BitVec.ofNat 64 (16 * i)) 16 := by unfold Apart at aRp ⊢; rw [hd1]; omega
  have a8 : Apart base size (p + BitVec.ofNat 64 (16 * i)) 16 := by
    have g := hF.2.2.2
    unfold Apart at g ⊢
    rw [hd1]
    omega
  -- The slice as at the entry.
  have srcK : ∀ o, o + 8 ≤ lenOf m → word st.data.dmem (srcOf m + BitVec.ofNat 64 o) =
      word m.dmem (srcOf m + BitVec.ofNat 64 o) := fun o ho => hH.f.word fun b hb hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact not_inRange_of_apart asp.symm (sNw h) hF.1 (by omega) hx
    · exact not_inRange_of_apart h.sG (sNw h) base_nw (by omega) hx
    · exact not_inRange_of_apart (h.sW.mono (Nat.le_refl _) (by omega)) (sNw h) (h.wNw.mono (by omega))
        (by omega) hx
  let E := Env.ofMachine st.data [(R 80 m, 88), (srcOf m + BitVec.ofNat 64 (16 * i), 16),
    (p + BitVec.ofNat 64 (16 * i), 16), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    have a1 := fO
    have a2 := fS
    have a3 := aRp
    have a4 := aop
    have a5 := asp
    have a6 := h.sO
    unfold Apart at a1 a2 a3 a4 a5 a6
    show (Env.ofMachine st.data [(R 80 m, 88), (srcOf m + BitVec.ofNat 64 (16 * i), 16),
      (p + BitVec.ofNat 64 (16 * i), 16), (outOf m, 24)] (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨fM1, fN⟩, ⟨hsm, hsn⟩, ⟨hdm, hdn⟩, ⟨oM1, h.oNw⟩, trivial⟩ (by pairwise_apart)
  have hm : Match E SL st.data := by
    have h0 : Match E (init [88, 16, 16, 24] [(.r13, .ptr 0 16), (.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.r13.trans (eval_ptr rfl 16).symm,
        hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .rsi) = E.base 1 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := srcOf m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hH.r14, hH.rsi,
        show (BitVec.ofInt 64 8 : BitVec 64) = BitVec.ofNat 64 8 by decide]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    · show BinOp.apply .add .W64 (reg st.data .rcx) (reg st.data .rsi) = E.base 2 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := p + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hH.rcx, hH.rsi,
        show (BitVec.ofInt 64 8 : BitVec 64) = BitVec.ofNat 64 8 by decide]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    · show reg st.data .rbx = E.base 3 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := outOf m) (n := 24) rfl, hH.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
  ok_split wL0_ok with hax0 hbx0 hcx0 hbp0 h140 h150 hdx0 hsi0 hsp0 h130 hmv0 hww0 hr0
  ok_split wL1_ok with hsp1 hpop1 hl0 hl8 hl16' hmv1 hww1 hr1
  have hcn : cntOf m < 2 ^ 64 := by unfold cntOf; omega
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r15) (.bin .sub .W64 (.reg .rdx) (.lit 1)))).eval E =
      b → (b = true ↔ i + 1 ≠ cntOf m) := by
    intro b hb
    have e : (SBool.not (SBool.cmp .eq .W64 (.reg .r15) (.bin .sub .W64 (.reg .rdx) (.lit 1)))).eval E =
        !(-BitVec.ofNat 64 (cntOf m) == -BitVec.ofNat 64 (i + 1)) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
      rw [show E.regs .r15 = reg st.data .r15 from rfl, show E.regs .rdx = reg st.data .rdx from rfl, hH.r15,
        hH.rdx, neg_sub1]
    rw [← hb, e, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, neg_eq_iff hcn (by omega)]
    omega
  -- Elements `0..i+1` after a turn whose other writes miss them.
  have after : ∀ (S : SState) (st' : MachineState) (X : BitVec 64 → Prop), Match E S st'.data →
      movedOk S = true → S.regions = [88, 16, 16, 24] →
      SameOutside st.data.dmem st'.data.dmem (fun q => X q ∨ InRange (p + BitVec.ofNat 64 (16 * i)) 16 q) →
      (∀ t < cntOf m, ∀ j < 16, ¬X (p + BitVec.ofNat 64 (16 * t + j))) →
      ∀ t < i + 1, Moved m.dmem st'.data.dmem (srcOf m) p t := by
    intro S st' X hm' hw hr hf hX t ht j hj
    rcases Nat.lt_or_ge t i with hti | hti
    · rw [hf.word fun b hb hx => ?_]
      · exact hH.done t hti j hj
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        refine hx.elim (hX t (by omega) (8 * j + b) (by omega) ∘ by rw [Nat.add_assoc]; exact id) fun hx => ?_
        revert hx
        range_omega
    · obtain rfl : t = i := by omega
      unfold movedOk at hw
      ok_split hw with hw0 hw8
      rw [show p + BitVec.ofNat 64 (16 * t + 8 * j) = p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 (8 * j) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add], hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl
        (o := 8 * j) (by omega)]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [hw0]
        show E.load 1 0 8 = _
        rw [load_eq (r := 1) rfl hsm (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
        exact srcK _ (by omega)
      · rw [hw8]
        show E.load 1 8 8 = _
        rw [load_eq (r := 1) rfl hsm (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
        exact srcK _ (by omega)
  have hL : ∀ o, o + 8 ≤ 88 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 80 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM1 ho
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Back to the head.
    have hne := (hc0 _ hc.1).mp rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => False ∨
        InRange (p + BitVec.ofNat 64 (16 * i)) 16 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        subst hpr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hdn).mpr ⟨by omega, by omega⟩)
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => by
      have g := hF.2.2.2
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      unfold Apart at g
      rcases hx with hx | hx
      · exact hx
      · revert hx
        range_omega
    have hfr : ∀ o, o + 8 ≤ 88 → word st'.data.dmem (R 80 m + BitVec.ofNat 64 o) =
        word st.data.dmem (R 80 m + BitVec.ofNat 64 o) := fun o ho => hf.word fun b hb hx => hx.elim id fun hx =>
      not_inRange_of_apart a7 fN hdn (i := o + b) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx)
    have hreg : ∀ q s, wL.S0.reg q = some s → reg st'.data q = s.eval E := fun q s hq => hm'.regs q s hq
    refine ⟨hpc', by omega, (hreg _ _ hax0).trans hH.rax, (hreg _ _ hbx0).trans hH.rbx,
      (hreg _ _ hcx0).trans hH.rcx, ?_, ?_, (hreg _ _ h130).trans (eval_ptr rfl 16), (hreg _ _ h140).trans hH.r14,
      (hreg _ _ h150).trans hH.r15, (hreg _ _ hbp0).trans hH.rbp, (hreg _ _ hsp0).trans (eval_ptr rfl 8),
      (hfr 16 (by decide)).trans hH.cap,
      ((congrArg (word st'.data.dmem) (hsl m 8)).symm.trans (hfr 24 (by decide))).trans
        ((congrArg (word st.data.dmem) (hsl m 8)).trans hH.ptr), hH.p0,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩,
      after _ st' _ hm' hmv0 hr0 hf (fun _ _ _ _ hx => hx), (hH.f.trans hf).mono fun q hq => ?_,
      hH.cf.walk hm' hwf hww0 (r := 0) (sz := 88) rfl rfl fun q hq hne b sz' hb => ?_⟩
    · rw [hreg _ _ hdx0]
      show BinOp.apply .sub .W64 (reg st.data .rdx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rdx, neg_sub1]
    · rw [hreg _ _ hsi0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rsi, ← BitVec.ofNat_add]
      exact congrArg _ (by omega)
    · rcases hq with (hq | hq | hq) | (hq | hq)
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
      · exact hq.elim
      · exact .inl (hq.widen0 (by omega) hF.1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact a7.symm
  · -- The last element: `out` and the return.
    have hlast : i + 1 = cntOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => (InRange (R 80 m + BitVec.ofNat 64 32) 8 q ∨
        InRange (outOf m) 24 q) ∨ InRange (p + BitVec.ofNat 64 (16 * i)) 16 q) :=
      (hm'.sameOutside_within hwf hww1).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl (.inl ((inRange_iff (fN.shift (by omega) (by decide))).mpr
            ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff hdn).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl (.inr ((inRange_iff h.oNw).mpr ⟨by omega, by omega⟩))
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj h' => by
      rcases h' with (h' | h') | h'
      · exact not_inRange_of_apart fG.symm base_nw fN hj (h'.widen0 (by decide : 32 + 8 ≤ 88) fN)
      · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hj h'
      · exact not_inRange_of_apart a8 base_nw hdn hj h'
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wL.S1.mem 3 o 8).eval E := fun o ho => hm'.word hwf (r := 3) (sz := 24) (by rw [hr1]; rfl) rfl ho
    have hb8 : blk m st'.data = p := by
      unfold blk
      rw [hWo 8 (by decide), hl8, hL 24 (by decide)]
      exact (congrArg (word st.data.dmem) (hsl m 8)).trans hH.ptr
    refine ⟨exit_ret (r := 0) rfl fM1 (o := 80) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 88) (r88 m), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, ?_, fun h' => absurd h' (by omega),
      fun _ => ⟨hH.p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
        ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩,
        fun t ht => after _ st' _ hm' hmv1 hr1 hf (fun t' ht' j hj hx => ?_) t (by omega)⟩,
      frameOut h hH.f hf fun q hq => ?_,
      exit_saved hm' rfl fM1 hpop1 (pops hH.cf) (keepBp hH.rbp), hk.trans hk', hm'.df.trans hH.cf.df⟩
    · have e := hWo 0 (by decide)
      rw [BitVec.add_zero] at e
      rw [e, hl0, hL 16 (by decide)]
      exact hH.cap
    · rw [hWo 16 (by decide), hl16']
      show BinOp.apply .sub .W64 (reg st.data .rax) (BinOp.apply .sub .W64 (reg st.data .rdx) (BitVec.ofNat 64 1)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rax, hH.rdx, neg_sub1, zero_sub_neg, hlast]
    · unfold cntOf at ht'
      rcases hx with hx | hx
      · exact not_inRange_of_apart (aRp.mono (Nat.le_refl _) (by omega)) hF.1 (fN.mono (by omega)) (by omega)
          (hx.widen0 (by decide : 32 + 8 ≤ 40) (fN.mono (by omega)))
      · exact not_inRange_of_apart aop hF.1 h.oNw (by omega) hx
    · rcases hq with (hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (hq.widen0 (by omega) hF.1))

end

end

end X86.Pilot.FromIter4
