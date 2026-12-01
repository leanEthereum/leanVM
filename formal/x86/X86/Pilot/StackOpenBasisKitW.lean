module

public import X86.Pilot.StackOpenBasis353Kit

/-!
# `stack_open::open`'s basis: `FixB` through a step writing frame 64 or 96

`FixB.moveW`: `FixB.moveC` asking the frame words `KeepB` but 64 and 96 (the head's `n + 1 + p` and `n`, which
`FixB` does not read: `basWs` drops them).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead

@[expose] public section

theorem bas_ne [XHostV] (m : MachineData) : ∀ p ∈ basWs m, p.1 ≠ 64 ∧ p.1 ≠ 96 := fun p hp => by
  unfold basWs headWs loopWs at hp
  simp only [List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

section
variable [XHostV] [AllocModel]

/-- **`FixB` through a step** writing the stack, the registry and bytes that were not data memory, the frame words
`KeepB` but 64 and 96, 136, 624 and the powers' header kept. -/
theorem FixB.moveW {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st st' : MachineState}
    (hpre : Pre C K m) (h : FixB C K m lam phi st)
    (hf : SameOutside st.data.dmem st'.data.dmem (WrC K m st.data.dmem))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = B m)
    (hcf : CallFrame (mE m) (B m) (svWs m) st'.data)
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hri : Alloc.RegInv st'.data.dmem)
    (kw : ∀ o, KeepB o → o ≠ 64 → o ≠ 96 → word st'.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o))
    (k136 : word st'.data.dmem (at' (B m) 136) = word st.data.dmem (at' (B m) 136))
    (k624 : word st'.data.dmem (at' (B m) 624) = word st.data.dmem (at' (B m) 624))
    (k1128 : ∀ q, InRange (at' (B m) 1128) 24 q → st'.data.dmem.get? q = st.data.dmem.get? q) :
    FixB C K m lam phi st' := by
  have hkE := h.bd.cf.kept
  have hpsD : ∀ q, InRange (psP m) 280 q → (st.data.dmem.get? q).isSome := fun q hq => by
    have hx : ¬OutX m q := fun hx => by
      have := hpre.psX q hq
      exact hx.elim this.1 this.2
    exact hkE q (by rw [mE_out hx]; exact psByte_some hpre hq)
  have hps : ∀ q, InRange (psP m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hx => by
      rcases hx with hx | hx | hx
      · exact inStk_ps hpre hx hq
      · exact notIn_of_apart hpre.psG hpre.psN base_nw hq hx
      · have := hpsD q hq; rw [hx] at this; exact absurd this (by decide)
  have hwb : ∀ q, WrC K m st.data.dmem q → Wb m st.data.dmem q := fun q hx => by
    rcases hx with hx | hx | hx
    · exact inStk_wb hpre hx
    · exact .inl hx
    · exact .inr (.inl hx)
  have hfb : SameOutside st.data.dmem st'.data.dmem (Wb m st.data.dmem) := hf.mono hwb
  obtain ⟨dg, hdg⟩ := h.sep
  have hX : ∀ q, WrC K m st.data.dmem q → InRange (psP m) 232 q ∨ InRange (Stack K m).1 (Stack K m).2 q ∨
      InRange base size q ∨ st.data.dmem.get? q = none := fun q hx => by
    rcases hx with hx | hx | hx
    · exact .inr (.inl (inStk_stack hpre hx))
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
  have hdg' := PsSep.keepC hdg hf hX
  have hpsOf : psOf st'.data.dmem (psP m) = psOf st.data.dmem (psP m) :=
    psOf_eq (fun q hq => hps q (inR_shift (o := 0) (by rwa [BitVec.add_zero]) (by decide)))
      ((PsSep.stream hdg').trans (PsSep.stream hdg).symm)
      ((PsSep.merkle hdg').trans (PsSep.merkle hdg).symm)
  obtain ⟨lo, hel⟩ := OwnV.keepC hpre h.lamO (by decide) hf hk hl k1128
  obtain ⟨hp1128, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) k1128
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at hp1128
  refine ⟨⟨hsp, hcf, (h.bd.fr.trans hf).mono fun q hq => ?_,
    fun q hq h1 h2 => (hl q (h.bd.ko q (fun h => h.elim h1 h2) hq)).trans (h.bd.lv q hq h1 h2),
    psOk_keep2 h.bd.psOk (fun q hq => hps q (inR_shift (o := 232) hq (by decide))) hk hl, hri,
    OodK.stepW hpre h.bd.ood hf fun q hx => by
      rcases hx with hx | hx | hx
      · exact .inl (inStk_stack hpre hx)
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))⟩, ?_, ?_,
    ⟨dg, hdg'⟩, fun p hp => (kw p.1 (.inl (List.mem_append_left _ (bas_off m p hp))) (bas_ne m p hp).1
      (bas_ne m p hp).2).trans (h.ws p hp), ?_,
    k624.trans h.w624, (vecE_keep h.lamO.vec k1128 hel).trans h.lams, lo, ?_, by rw [hpsOf]; exact h.cont⟩
  · rcases hq with hq | hq
    · exact hq
    · rcases hq with hq | hq | hq
      · exact inStk_wr hpre hq
      · exact .inr (.inr (.inl hq))
      · exact cls_wrE hkE (.inr (.inr hq))
  · refine CfgAt.move h.cfg hfb hk hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact kw _ (.inl (by decide)) (by decide) (by decide)
  · refine ClV.keep h.clv hfb hk hl ?_ ?_ ?_
    all_goals exact kw _ (.inl (by decide)) (by decide) (by decide)
  · rw [← h.phiAt]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    exact kw _ (.inr (by omega)) (by omega) (by omega)
  · rw [k136, hp1128]; exact h.w136

end

end

end X86.Pilot.StackOpenBasis
