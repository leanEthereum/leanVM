module

public import X86.Pilot.FromIter2Defs
public meta import X86.Sym

/-!
# `Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter`: a turn of the copy loop

Element `i` moved from the slice to the block through the frame's scratch; the head with `i + 1`, or `out` and the
return.
-/

namespace X86.Pilot.FromIter2

open X86.Sym X86.Code.F.From_iter_c8371441 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A turn**: element `i` moved; the head with `i + 1`, or `out` and the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat}
    (st : MachineState) (hH : Head k m p i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (i + 1) st') st := by
  obtain ⟨hW, hR, hR8, hE, h0, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hst := h.stk
  have hal := h.al
  have hl64 := h.l64
  have hlt := hH.lt
  have hF := hH.fresh
  have hFn := hF.1
  have sN := sNw h
  have o0 := h.oNw
  have r0 := fN
  unfold NoWrap at hFn sN o0 r0
  have hn : 0 < lenOf m := by unfold cntOf at hlt; omega
  have h64 : 64 * i + 64 ≤ lenOf m := by unfold cntOf at hlt; omega
  have aRp : Apart p (lenOf m) (R 136 m) 144 := AllocZeroed.fresh_apart hF hn fM (by decide) fN
  have aop : Apart p (lenOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF hn h.oMap (by decide) h.oNw
  have asp : Apart p (lenOf m) (srcOf m) (lenOf m) := AllocZeroed.fresh_apart hF hn h.sMap hn (sNw h)
  have hk := hH.cf.kept
  have hs1 : (srcOf m + BitVec.ofNat 64 (64 * i)).toNat = (srcOf m).toNat + 64 * i := toNat_add_ofNat _ _ (by omega)
  have hd1 : (p + BitVec.ofNat 64 (64 * i)).toNat = p.toNat + 64 * i := toNat_add_ofNat _ _ (by omega)
  have hsm : Mapped st.data.dmem (srcOf m + BitVec.ofNat 64 (64 * i)) 64 := (h.sMap.shift (by omega)).of_kept hk
  have hdm : Mapped st.data.dmem (p + BitVec.ofNat 64 (64 * i)) 64 := hF.2.2.1.shift (by omega)
  have hsn : NoWrap (srcOf m + BitVec.ofNat 64 (64 * i)) 64 := (sNw h).shift (by omega) (by decide)
  have hdn : NoWrap (p + BitVec.ofNat 64 (64 * i)) 64 := hF.1.shift (by omega) (by decide)
  have fM1 := fM.of_kept hk
  have oM1 := h.oMap.of_kept hk
  -- The slice as at the entry.
  have srcK : ∀ o, o + 8 ≤ lenOf m → word st.data.dmem (srcOf m + BitVec.ofNat 64 o) =
      word m.dmem (srcOf m + BitVec.ofNat 64 o) := fun o ho => hH.frame.word fun b hb hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact not_inRange_of_apart asp.symm (sNw h) hF.1 (by omega) hx
    · exact not_inRange_of_apart h.sG (sNw h) base_nw (by omega) hx
    · exact not_inRange_of_apart (h.sW.mono (Nat.le_refl _) (by omega)) (sNw h) (hst.wNw.mono (by omega))
        (by omega) hx
  let E := Env.ofMachine st.data [(R 136 m, 144), (srcOf m + BitVec.ofNat 64 (64 * i), 64),
    (p + BitVec.ofNat 64 (64 * i), 64), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    have a1 := fO
    have a2 := fS
    have a3 := aRp
    have a4 := aop
    have a5 := asp
    have a6 := h.sO
    unfold Apart at a1 a2 a3 a4 a5 a6
    show (Env.ofMachine st.data [(R 136 m, 144), (srcOf m + BitVec.ofNat 64 (64 * i), 64),
      (p + BitVec.ofNat 64 (64 * i), 64), (outOf m, 24)] (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨fM1, fN⟩, ⟨hsm, hsn⟩, ⟨hdm, hdn⟩, ⟨oM1, h.oNw⟩, trivial⟩ (by pairwise_apart)
  have hm : Match E SL st.data := by
    have h0 : Match E (init [144, 64, 64, 24] [(.rdx, .ptr 0 80), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rdx.trans (eval_ptr rfl 80).symm,
        hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (by align_omega)).withAlias ?_).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (reg st.data .r15) (reg st.data .rsi) = E.base 1 + BitVec.ofInt 64 32
      rw [Env.base_eq (b := srcOf m + BitVec.ofNat 64 (64 * i)) (n := 64) rfl, hH.r15, hH.rsi,
        show (BitVec.ofInt 64 32 : BitVec 64) = BitVec.ofNat 64 32 by decide]
      simp only [BinOp.apply, low_W64, ext_W64]
      ac_rfl
    · show BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .rsi) = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := p + BitVec.ofNat 64 (64 * i)) (n := 64) rfl, hH.rax, hH.rsi,
        show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show reg st.data .rbx = E.base 3 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := outOf m) (n := 24) rfl, hH.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
  ok_split wL0_ok with hax0 hbx0 hcx0 hdx0 hsi0 hsp0 h140 h150 hkk0 hmv0 h24 h32 hww0 hr0
  ok_split wL1_ok with hsp1 hpop1 hl8 hl0 hl16 hmv1 hww1 hr1
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval E =
      b → (b = true ↔ i + 1 ≠ cntOf m) := by
    intro b hb
    have e : (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval E =
        !(BitVec.ofNat 64 (cntOf m) == BitVec.ofNat 64 i + BitVec.ofNat 64 1) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
      rw [show E.regs .r14 = reg st.data .r14 from rfl, show E.regs .rcx = reg st.data .rcx from rfl, hH.r14,
        hH.rcx]
    have hc := hlt
    unfold cntOf at hc
    rw [← hb, e, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold cntOf
    omega
  -- Elements `0..i+1` after a turn whose other writes miss them.
  have after : ∀ (S : SState) (st' : MachineState) (X : BitVec 64 → Prop), Match E S st'.data →
      movedOk S = true → S.regions = [144, 64, 64, 24] →
      SameOutside st.data.dmem st'.data.dmem (fun q => X q ∨ InRange (p + BitVec.ofNat 64 (64 * i)) 64 q) →
      (∀ t < cntOf m, ∀ j < 64, ¬X (p + BitVec.ofNat 64 (64 * t + j))) →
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
      have hmem : 8 * j ∈ [0, 8, 16, 24, 32, 40, 48, 56] := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hj' : loadSym S.mem 2 (8 * j) 8 = .load 1 (8 * j) 8 := beq_iff_eq.mp (List.all_eq_true.mp hw _ hmem)
      rw [show p + BitVec.ofNat 64 (64 * t + 8 * j) = p + BitVec.ofNat 64 (64 * t) + BitVec.ofNat 64 (8 * j) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add], hm'.word hwf (r := 2) (sz := 64) (by rw [hr]; rfl) rfl
        (o := 8 * j) (by omega), hj']
      show E.load 1 (8 * j) 8 = _
      rw [load_eq (r := 1) rfl hsm (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact srcK _ (by omega)
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Back to the head.
    have hne := (hc0 _ hc.1).mp rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (R 136 m + BitVec.ofNat 64 48) 64 q ∨
        InRange (p + BitVec.ofNat 64 (64 * i)) 64 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff (fN.shift (by omega) (by decide))).mpr
            ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff hdn).mpr ⟨by omega, by omega⟩)
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => by
      have g := fG
      have b0 := base_nw (self := ‹AllocModel›)
      have gF := hF.2.2.2
      unfold NoWrap at b0
      unfold Apart at g gF
      rcases hx with hx | hx
      · revert hx
        range_omega
      · revert hx
        range_omega
    have hW0 : ∀ o, o + 8 ≤ 144 → word st'.data.dmem (R 136 m + BitVec.ofNat 64 o) =
        (loadSym wL.S0.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 144) (by rw [hr0]; rfl) rfl ho
    refine ⟨hpc', by omega, (hm'.regs .rax _ hax0).trans hH.rax, ?_, ?_, (hm'.regs .r15 _ h150).trans hH.r15,
      (hm'.regs .r14 _ h140).trans hH.r14, (hm'.regs .rdx _ hdx0).trans (eval_ptr rfl 80),
      (hm'.regs .rbx _ hbx0).trans hH.rbx,
      fun r hr => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hkk0 r hr))).trans (hH.ks r hr),
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 16),
      hH.cf.walk hm' hwf hww0 (r := 0) (sz := 144) rfl rfl fun q hq hne b sz' hb => ?_, ?_, ?_, hH.p0,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩,
      after _ st' _ hm' hmv0 hr0 hf (fun t ht j hj hx => ?_),
      (hH.frame.trans hf).mono fun q h => ?_⟩
    · rw [show reg st'.data .rcx = _ from hm'.regs .rcx _ hcx0]
      show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx, ← BitVec.ofNat_add]
    · rw [show reg st'.data .rsi = _ from hm'.regs .rsi _ hsi0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (reg st.data .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rsi]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        rw [← hb.1]
        have h' : Apart (p + BitVec.ofNat 64 (64 * i)) 64 (R 136 m) 144 := by unfold Apart at aRp ⊢; omega
        exact h'
    · rw [hW0 24 (by decide), h24]
      show E.load 0 24 8 = _
      rw [load_eq (r := 0) rfl fM1 (by decide)]
      exact hH.l24
    · rw [hW0 32 (by decide), h32]
      show E.load 0 32 8 = _
      rw [load_eq (r := 0) rfl fM1 (by decide)]
      exact hH.l32
    · unfold cntOf at ht
      rw [inRange_iff (fN.shift (by omega) (by decide)), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      unfold Apart at aRp
      omega
    · rcases h with (h | h | h) | (h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · rw [inRange_iff (fN.shift (by omega) (by decide)), toNat_add_ofNat _ _ (by omega)] at h
        exact .inr (.inr ((inRange_iff (hst.wNw.mono (by omega))).mpr (by rw [hW]; omega)))
      · exact .inl (h.widen (by omega) hF.1 (by decide))
  · -- The last element: `out` and the return.
    have hlast : i + 1 = cntOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => (InRange (R 136 m + BitVec.ofNat 64 40) 72 q ∨
        InRange (outOf m) 24 q) ∨ InRange (p + BitVec.ofNat 64 (64 * i)) 64 q) :=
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
      have g := fG
      have b0 := base_nw (self := ‹AllocModel›)
      have gF := hF.2.2.2
      unfold NoWrap at b0
      unfold Apart at g gF
      rcases h' with (h' | h') | h'
      · revert h'
        range_omega
      · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hj h'
      · revert h'
        range_omega
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wL.S1.mem 3 o 8).eval E := fun o ho => hm'.word hwf (r := 3) (sz := 24) (by rw [hr1]; rfl) rfl ho
    have hL : ∀ o, o + 8 ≤ 144 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 136 m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl fM1 ho
    have hb8 : blk m st'.data = p := by unfold blk; rw [hWo 8 (by decide), hl8, hL 32 (by decide), hH.l32]
    refine ⟨exit_ret (r := 0) rfl fM1 (o := 136) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 144) (r144 m), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, ?_, fun h' => absurd h' (by omega),
      fun _ => ⟨hH.p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
        ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩,
        fun t ht => after _ st' _ hm' hmv1 hr1 hf (fun t' ht' j hj hx => ?_) t (by omega)⟩,
      (hH.frame.trans hf).mono fun q hq => ?_,
      exit_saved hm' rfl fM1 hpop1 (fun pr hpr => ?_) (fun q hq hq' => ?_), hk.trans hk', hm'.df.trans hH.cf.df⟩
    · have e := hWo 0 (by decide)
      rw [BitVec.add_zero] at e
      rw [e, hl0, hL 24 (by decide), hH.l24]
    · rw [hWo 16 (by decide), hl16]
      show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx, ← BitVec.ofNat_add, hlast]
    · unfold cntOf at ht'
      rcases hx with hx | hx
      · rw [inRange_iff (fN.shift (by omega) (by decide)), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        unfold Apart at aRp
        omega
      · exact not_inRange_of_apart (i := 64 * t' + j) aop hF.1 h.oNw (by omega) hx
    · rcases hq with (hq | hq | hq) | ((hq | hq) | hq)
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
      · rw [inRange_iff (fN.shift (by omega) (by decide)), toNat_add_ofNat _ _ (by omega)] at hq
        exact .inr (.inr (.inr ((inRange_iff (hst.wNw.mono (by omega))).mpr (by rw [hW]; omega))))
      · exact .inl hq
      · exact .inr (.inl (hq.widen (by omega) hF.1 (by decide)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hq'
      · exact hH.ks _ (by simp [kept3])
      · exact hH.ks _ (by simp [kept3])
      · exact hH.ks _ (by simp [kept3])
      · exact absurd (by simp) hq'
      · exact absurd (by simp) hq'

end

end

end X86.Pilot.FromIter2
