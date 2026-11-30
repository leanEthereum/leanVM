module

public import X86.Pilot.FvPNodeOwn
public import X86.Pilot.FvPNodeErr

/-!
# `leanvm_fv_prove`: the node's call

`atCall_of`: `w1480`'s call leaf is the node's entry (`AtCall`): the arguments, the raw headers' copies, the rate, the
walk's writes within `Wr`; RBX the slot, RBP the children's capacity, R12 to R15 kept.
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPCuts
open X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPNodeWalks

@[expose] public section

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- 1480's frame words. -/
def wsE (m : MachineData) (rate cs ps cx px a n c : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, a), (40, n), (80, rate), (120, c), (128, a), (136, n), (144, cx), (152, px), (168, cs), (176, ps),
    (256, oP m), (264, reg m .r9)]

/-- **The node's entry** from `w1480`'s call leaf. -/
theorem atCall_of (hpre : Pre K Kn M m) {st st1 : MachineState} (hbd : Body K m st) {ret : BitVec 64}
    (hm1 : Match (E m st.data ret) w1480.S2 st1.data) {rate cs ps cx px a n c : BitVec 64}
    (hws : WordsAt st.data.dmem (G m) (wsE m rate cs ps cx px a n c)) :
    AtCall m st.data.dmem st1.data ∧ reg st1.data .rbx = fa m 11792 ∧ reg st1.data .rbp = c ∧
      ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hk := hbd.kept
  have hwf := E_wf hpre hk ret
  ok_split f1480 with a0 m0 k0 rg sp ww di si dx cx' r8 r9 bx bp kp l16 l416 l424 l432 l448 l456 l464
  have h16 : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by rw [toNat_below (by rw [n5]; omega), n5]; omega
  have hw : ∀ o v, (o, v) ∈ wsE m rate cs ps cx px a n c → word st.data.dmem (fa m o) = v := fun o v h => hws _ h
  have hr0 : w1480.S2.regions[0]? = some 19680 := by rw [rg]; rfl
  have hb0 : (E m st.data ret).regions[0]? = some (G m - 16#64, 19680) := rfl
  have wd : ∀ o, o + 8 ≤ 19680 → word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) =
      (loadSym w1480.S2.mem 0 o 8).eval (E m st.data ret) := fun o ho => Sym.Match.word hm1 hwf hr0 hb0 ho
  have ld' : ∀ o, o + 24 ≤ 19680 → (Sym.load 0 (o + 16) 8).eval (E m st.data ret) = word st.data.dmem (fa m o) :=
    fun o ho => E_load hpre hk ret ho
  have wf : ∀ o, word st1.data.dmem (fa m o) = word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 (o + 16)) :=
    fun o => by rw [fa_ptr]
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 8).trans (by bv_omega))
  have hpa : ptrAt st.data.dmem (fa m 120) = a := by unfold ptrAt; rw [fa_add]; exact hw 128 a (by simp [wsE])
  have hln : lenAt st.data.dmem (fa m 120) = n.toNat := by
    unfold lenAt; rw [fa_add, hw 136 n (by simp [wsE])]
  refine ⟨⟨hsp1, (hm1.regs .rdi _ di).trans ((E_base _ _ _ _).trans (fa_ptr m 11792)),
    (hm1.regs .rsi _ si).trans ((E_base _ _ _ _).trans (fa_ptr m 6152)), ?_, ?_,
    (hm1.regs .r8 _ r8).trans ((E_base _ _ _ _).trans (fa_ptr m 400)),
    (hm1.regs .r9 _ r9).trans ((E_base _ _ _ _).trans (fa_ptr m 432)), hm1.df.trans (hbd.df.trans hpre.stk.df),
    ?_, hm1.kept hwf, ?_, ?_, ?_⟩, (hm1.regs .rbx _ bx).trans ((E_base _ _ _ _).trans (fa_ptr m 11792)), ?_, ?_⟩
  · rw [hpa]
    exact (hm1.regs .rdx _ dx).trans ((ld' 24 (by decide)).trans (hw 24 a (by simp [wsE])))
  · rw [hln, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (hm1.regs .rcx _ cx').trans ((ld' 40 (by decide)).trans (hw 40 n (by simp [wsE])))
  · refine (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp', b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    have hb' : b = G m - 16#64 := by
      rcases hp' with rfl | rfl | rfl <;>
        · change [(G m - 16#64, 19680)][0]? = some (b, sz) at hb
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          exact hb.1.symm
    subst hb'
    have h8 := g8_nat hpre
    have f1 := fa_nat hpre (o := 272) (by omega)
    have f2 := fa_nat hpre (o := 400) (by omega)
    rcases hp' with rfl | rfl | rfl
    · dsimp only at h1 h2
      exact .inl (by rw [inRange_iff (by rw [h8]; omega), h8]; omega)
    · dsimp only at h1 h2
      exact .inr (.inl (by rw [inRange_iff (by rw [f1]; omega), f1]; omega))
    · dsimp only at h1 h2
      exact .inr (.inr (by rw [inRange_iff (by rw [f2]; omega), f2]; omega))
  · rw [hsp1, show G m - 8#64 + 8#64 = G m - 16#64 + BitVec.ofNat 64 16 by bv_omega, wd 16 (by decide), l16]
    exact ld' 80 (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · rw [wf, wd 416 (by decide), l416]; exact ld' 144 (by decide)
    · unfold ptrAt; rw [fa_add, fa_add, wf, wd 424 (by decide), l424]; exact ld' 152 (by decide)
    · unfold lenAt; rw [fa_add, fa_add, wf, wd 432 (by decide), l432]; exact congrArg _ (ld' 160 (by decide))
  · refine ⟨?_, ?_, ?_⟩
    · rw [wf, wd 448 (by decide), l448]; exact ld' 168 (by decide)
    · unfold ptrAt; rw [fa_add, fa_add, wf, wd 456 (by decide), l456]; exact ld' 176 (by decide)
    · unfold lenAt; rw [fa_add, fa_add, wf, wd 464 (by decide), l464]; exact congrArg _ (ld' 184 (by decide))
  · exact (hm1.regs .rbp _ bp).trans ((ld' 120 (by decide)).trans (hw 120 c (by simp [wsE])))
  · intro r hr
    have hk' := List.all_eq_true.mp kp r hr
    exact hm1.regs r (.reg r) (beq_iff_eq.mp hk')

end

end

end X86.Pilot.FvPNode
