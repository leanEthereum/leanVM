module

public import X86.Pilot.FromIterGpTurn
public meta import X86.Sym

/-!
# `Vec<F128>::from_iter` over bytes by `g_pow`: element `i` written

`turnM`: from `g_pow`'s return, `(G_LOW[b_i], 0)` written to element `i` (region 1 of the walk); the head with `i + 1`,
or `out` and the return. `turn`: `toG`, `g_pow`'s contract, `turnM`.
-/

namespace X86.Pilot.FromIterGp

open X86.Sym X86.Code.F.From_iter_8f0289cc X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **Element `i` written**: the head with `i + 1`, or `out` and the return. -/
theorem turnM {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat}
    (st : MachineState) (hA : AtM k m p i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (i + 1) st') st := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hM := hA.mem
  have hlt := hA.lt
  have hF := hM.fresh
  have hFn := hF.1
  have o0 := h.oNw
  have r0 := fN
  unfold NoWrap at hFn o0 r0
  have hn : 0 < 16 * lenOf m := by omega
  have aRp : Apart p (16 * lenOf m) (R 80 m) 88 := AllocZeroed.fresh_apart hF hn fM (by decide) fN
  have aop : Apart p (16 * lenOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF hn h.oMap (by decide) h.oNw
  have hk := hM.cf.kept
  have hd1 : (p + BitVec.ofNat 64 (16 * i)).toNat = p.toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hdm : Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * i)) 16 := hF.2.2.1.shift (by omega)
  have hdn : NoWrap (p + BitVec.ofNat 64 (16 * i)) 16 := hF.1.shift (by omega) (by decide)
  have fM1 := fM.of_kept hk
  have oM1 := h.oMap.of_kept hk
  have a7 : Apart (R 80 m) 88 (p + BitVec.ofNat 64 (16 * i)) 16 := by unfold Apart at aRp ⊢; rw [hd1]; omega
  have a8 : Apart base size (p + BitVec.ofNat 64 (16 * i)) 16 := by
    have g := hF.2.2.2
    unfold Apart at g ⊢
    rw [hd1]
    omega
  let E := Env.ofMachine st.data [(R 80 m, 88), (p + BitVec.ofNat 64 (16 * i), 16), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    have a1 := fO
    have a3 := aRp
    have a4 := aop
    unfold Apart at a1 a3 a4
    show (Env.ofMachine st.data [(R 80 m, 88), (p + BitVec.ofNat 64 (16 * i), 16), (outOf m, 24)] (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨fM1, fN⟩, ⟨hdm, hdn⟩, ⟨oM1, h.oNw⟩, trivial⟩ (by pairwise_apart)
  have hm : Match E SM st.data := by
    have h0 : Match E (init [88, 16, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show reg st.data .rbp = E.base 1 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := p + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hA.rbp,
        show (BitVec.ofInt 64 8 : BitVec 64) = BitVec.ofNat 64 8 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
    · show reg st.data .rbx = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := outOf m) (n := 24) rfl, hA.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
  ok_split wM0_ok with hbx0 h130 h140 h150 hbp0 hsp0 h120 hz8 hz0 hww0 hr0
  ok_split wM1_ok with hsp1 hpop1 hl0 hl8 hl16 hw8 hw0 hww1 hr1
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.reg .r12) (.lit 1)))).eval E =
      b → (b = true ↔ i + 1 ≠ lenOf m) := by
    intro b hb
    have e : (SBool.not (SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.reg .r12) (.lit 1)))).eval E =
        !(BitVec.ofNat 64 (lenOf m) == BitVec.ofNat 64 i + BitVec.ofNat 64 1) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
      rw [show E.regs .r15 = reg st.data .r15 from rfl, show E.regs .r12 = reg st.data .r12 from rfl, hA.r15,
        hA.r12]
    have hc : lenOf m < 2 ^ 64 := (reg m .rdx - reg m .rsi).isLt
    rw [← hb, e, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  -- Elements `0..i+1` after a turn whose other writes miss them.
  have after : ∀ (S : SState) (st' : MachineState) (X : BitVec 64 → Prop), Match E S st'.data →
      loadSym S.mem 1 0 8 = .reg .rax → loadSym S.mem 1 8 8 = .lit 0 → S.regions = [88, 16, 24] →
      SameOutside st.data.dmem st'.data.dmem (fun q => X q ∨ InRange (p + BitVec.ofNat 64 (16 * i)) 16 q) →
      (∀ t < lenOf m, ∀ j < 16, ¬X (p + BitVec.ofNat 64 (16 * t + j))) →
      ∀ t < i + 1, word st'.data.dmem (p + BitVec.ofNat 64 (16 * t)) = GPow.gLo m (bAt m t) ∧
        word st'.data.dmem (p + BitVec.ofNat 64 (16 * t + 8)) = 0 := by
    intro S st' X hm' hw0 hw8 hr hf hX t ht
    rcases Nat.lt_or_ge t i with hti | hti
    · have kw : ∀ o, o < 2 → word st'.data.dmem (p + BitVec.ofNat 64 (16 * t + 8 * o)) =
          word st.data.dmem (p + BitVec.ofNat 64 (16 * t + 8 * o)) := fun o ho => hf.word fun b hb hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        refine hx.elim (hX t (by omega) (8 * o + b) (by omega) ∘ by rw [Nat.add_assoc]; exact id) fun hx => ?_
        revert hx
        range_omega
      have k0 := kw 0 (by decide)
      have k1 := kw 1 (by decide)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at k0 k1
      rw [k0, k1]
      exact hM.done t hti
    · obtain rfl : t = i := by omega
      have e0 := hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (o := 0) (by omega)
      have e8 := hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (o := 8) (by omega)
      rw [BitVec.add_zero, hw0] at e0
      rw [hw8, BitVec.add_assoc, ← BitVec.ofNat_add] at e8
      exact ⟨e0.trans hA.rax, e8.trans rfl⟩
  have hL : ∀ o, o + 8 ≤ 88 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 80 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM1 ho
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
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
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj hx =>
      hx.elim id fun hx => not_inRange_of_apart a8 base_nw hdn hj hx
    have hfr : ∀ o, o + 8 ≤ 88 → word st'.data.dmem (R 80 m + BitVec.ofNat 64 o) =
        word st.data.dmem (R 80 m + BitVec.ofNat 64 o) := fun o ho => hf.word fun b hb hx => hx.elim id fun hx =>
      not_inRange_of_apart a7 fN hdn (i := o + b) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx)
    have hreg : ∀ q s, wM.S0.reg q = some s → reg st'.data q = s.eval E := fun q s hq => hm'.regs q s hq
    refine ⟨hpc', by omega, (hreg _ _ hbx0).trans hA.rbx, ?_, ?_, (hreg _ _ h130).trans hA.r13,
      (hreg _ _ h140).trans hA.r14, (hreg _ _ h150).trans hA.r15, (hreg _ _ hsp0).trans (eval_ptr rfl 8),
      ⟨hM.n0, by omega, (hfr 8 (by decide)).trans hM.cap,
        ((congrArg (word st'.data.dmem) (hsl m 8)).symm.trans (hfr 16 (by decide))).trans
          ((congrArg (word st.data.dmem) (hsl m 8)).trans hM.ptr), hM.p0,
        ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
        ⟨by rw [hlv]; exact hM.adds.1, fun q hq => (hlv q).trans (hM.adds.2 q hq), hM.adds.3⟩,
        after _ st' _ hm' hz0 hz8 hr0 hf (fun _ _ _ _ hx => hx), (hM.f.trans hf).mono fun q hq => ?_,
        hM.cf.walk hm' hwf hww0 (r := 0) (sz := 88) rfl rfl fun q hq hne b sz' hb => ?_⟩⟩
    · rw [hreg _ _ hbp0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rbp) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.rbp, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg _ (congrArg _ (by omega))
    · rw [hreg _ _ h120]
      show BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r12, ← BitVec.ofNat_add]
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
    have hlast : i + 1 = lenOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => (InRange (R 80 m + BitVec.ofNat 64 24) 8 q ∨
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
      · exact not_inRange_of_apart fG.symm base_nw fN hj (h'.widen0 (by decide : 24 + 8 ≤ 88) fN)
      · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hj h'
      · exact not_inRange_of_apart a8 base_nw hdn hj h'
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wM.S1.mem 2 o 8).eval E := fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [hr1]; rfl) rfl ho
    have hb8 : blk m st'.data = p := by
      unfold blk
      rw [hWo 8 (by decide), hl8, hL 16 (by decide)]
      exact (congrArg (word st.data.dmem) (hsl m 8)).trans hM.ptr
    refine ⟨exit_ret (r := 0) rfl fM1 (o := 80) (by decide) (hM.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 88) (r88 m), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, ?_, fun h' => absurd h' (by omega),
      fun _ => ⟨hM.p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
        ⟨by rw [hlv]; exact hM.adds.1, fun q hq => (hlv q).trans (hM.adds.2 q hq), hM.adds.3⟩,
        fun t ht => after _ st' _ hm' hw0 hw8 hr1 hf (fun t' ht' j hj hx => ?_) t (by omega)⟩,
      frameOut h hM.f hf fun q hq => ?_,
      exit_saved hm' rfl fM1 hpop1 (pops hM.cf) keepNone, hk.trans hk', hm'.df.trans hM.cf.df⟩
    · have e := hWo 0 (by decide)
      rw [BitVec.add_zero] at e
      rw [e, hl0, hL 8 (by decide)]
      exact hM.cap
    · rw [hWo 16 (by decide), hl16]
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1)) (reg st.data .r13) =
        _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r12, hA.r13, ← BitVec.ofNat_add, hlast]
      exact BitVec.add_zero _
    · rcases hx with hx | hx
      · exact not_inRange_of_apart (aRp.mono (Nat.le_refl _) (by omega)) hF.1 (fN.mono (by omega)) (by omega)
          (hx.widen0 (by decide : 24 + 8 ≤ 32) (fN.mono (by omega)))
      · exact not_inRange_of_apart aop hF.1 h.oNw (by omega) hx
    · rcases hq with (hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (hq.widen0 (by omega) hF.1))

/-- **A turn**: `g_pow(b_i)`, element `i` written; the head with `i + 1`, or `out` and the return. -/
theorem turn {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) {m : MachineData}
    (h : Pre m) {p : BitVec 64} {i : Nat} (st : MachineState) (hH : Head k m p i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (i + 1) st') st :=
  Eventually.bind (toG hp h hH) fun st1 hG =>
    call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 57) ⟨hG.pc, hG.ret⟩ hgp
      (gPre h hG) fun st2 hpc2 hsp2 hq => turnM hp h st2 (afterG h hG hpc2 hsp2 hq)

end

end

end X86.Pilot.FromIterGp
