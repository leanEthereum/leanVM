module

public import X86.Pilot.StackOpenBasis373

/-!
# `stack_open::open`'s basis: moving the patterns' loop's cuts through a call

`FixB.moveC`: `FixB` through a step writing the stack, the registry and bytes that were not data memory, keeping the
frame words it reads. `terms_keepC`: the terms (`TermsAt`, ringless) and their owned blocks (`TermsOwn`) through such a
step keeping their 80-byte header: owned blocks are no stack, registry or fresh bytes, so they are kept.
`Fix353.moveC` combines them.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead

@[expose] public section

theorem inR_mono {a q : BitVec 64} {n N : Nat} (h : InRange a n q) (hle : n ≤ N) : InRange a N q := by
  unfold InRange at *; omega

theorem wsAt_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ q, InRange p (8 * n) q → d'.get? q = d.get? q) : wsAt d' p n = wsAt d p n := by
  unfold wsAt
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  exact word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (inR (by omega))

theorem bas_off [XHostV] (m : MachineData) : ∀ p ∈ basWs m, p.1 ∈ fwO := fun p hp => fw_off m p (by
  unfold basWs at hp
  unfold frameWs
  rcases List.mem_append.mp hp with hp | hp
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (List.mem_of_mem_drop hp))

section
variable [XHostV] [AllocModel]

/-- **`FixB` through a step** writing the stack, the registry and bytes that were not data memory, the frame words
`KeepB`, 136, 624 and the powers' header kept. -/
theorem FixB.moveC {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st st' : MachineState}
    (hpre : Pre C K m) (h : FixB C K m lam phi st)
    (hf : SameOutside st.data.dmem st'.data.dmem (WrC K m st.data.dmem))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = B m)
    (hcf : CallFrame (mE m) (B m) (svWs m) st'.data)
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hri : Alloc.RegInv st'.data.dmem)
    (kw : ∀ o, KeepB o → word st'.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o))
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
    ⟨dg, hdg'⟩, fun p hp => (kw p.1 (.inl (List.mem_append_left _ (bas_off m p hp)))).trans (h.ws p hp), ?_,
    k624.trans h.w624, (vecE_keep h.lamO.vec k1128 hel).trans h.lams, lo, ?_, by rw [hpsOf]; exact h.cont⟩
  · rcases hq with hq | hq
    · exact hq
    · rcases hq with hq | hq | hq
      · exact inStk_wr hpre hq
      · exact .inr (.inr (.inl hq))
      · exact cls_wrE hkE (.inr (.inr hq))
  · refine CfgAt.move h.cfg hfb hk hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact kw _ (.inl (by decide))
  · refine ClV.keep h.clv hfb hk hl ?_ ?_ ?_
    all_goals exact kw _ (.inl (by decide))
  · rw [← h.phiAt]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    exact kw _ (.inr (by omega))
  · rw [k136, hp1128]; exact h.w136

/-- **The ringless terms and their owned blocks through a step** writing the stack, the registry and bytes that were
not data memory, keeping their 80-byte header. -/
theorem terms_keepC {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem} {a : BitVec 64}
    {t : Terms} (ho : TermsOwn m d a) (ht : TermsAt d a t) (hr0 : t.rings = [])
    (hf : SameOutside d d' (WrC K m d)) (hk : Kept d d') (hl : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (h80 : ∀ q, InRange a 80 q → d'.get? q = d.get? q) : TermsOwn m d' a ∧ TermsAt d' a t := by
  have hA : ∀ o, o + 24 ≤ 80 → ∀ q, InRange (at' a o) 24 q → d'.get? q = d.get? q :=
    fun o ho q hq => h80 q (inR_shift (o := o) hq ho)
  -- the claims
  obtain ⟨oc, ec⟩ := OwnV.keepC hpre ho.claims (by decide) hf hk hl fun q hq => h80 q (inR_mono hq (by decide))
  obtain ⟨pc, lc⟩ := hdr_in (a := a) (o := 0) (by decide) (n := 80) h80
  rw [show at' a 0 = a from BitVec.add_zero _] at pc lc
  have hcl := ho.claims.vec.le
  have hcB : ∀ c < lenAt d a, ∀ o, o + 24 ≤ 40 → ∀ q, InRange (at' (at' (ptrAt d a) (40 * c)) o) 24 q →
      d'.get? q = d.get? q := fun c hc o ho q hq => ec q (by
    rw [at2] at hq
    exact inR_shift (o := 40 * c + o) hq (by
      have := Nat.mul_le_mul_left 40 (show c + 1 ≤ capAt d a by omega); omega))
  have gK : ∀ c < lenAt d a, OwnV m d' (at' (ptrAt d a) (40 * c)) 16 ∧
      ∀ q, InRange (ptrAt d (at' (ptrAt d a) (40 * c))) (capAt d (at' (ptrAt d a) (40 * c)) * 16) q →
        d'.get? q = d.get? q := fun c hc =>
    OwnV.keepC hpre (ho.gamma c hc) (by decide) hf hk hl fun q hq => hcB c hc 0 (by decide) q (by
      rwa [show at' (at' (ptrAt d a) (40 * c)) 0 = at' (ptrAt d a) (40 * c) from BitVec.add_zero _])
  -- the patterns
  obtain ⟨op, ep⟩ := OwnV.keepC hpre ho.pats (by decide) hf hk hl (hA 24 (by decide))
  obtain ⟨pp, lp⟩ := hdr_in (a := a) (o := 24) (by decide) (n := 80) h80
  have hpl := ho.pats.vec.le
  have hpB : ∀ p < lenAt d (at' a 24), ∀ q, InRange (at' (ptrAt d (at' a 24)) (1048 * p)) 1048 q →
      d'.get? q = d.get? q := fun p hp q hq => ep q (inR_shift (o := 1048 * p) hq (by
        have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by omega); omega))
  have pK : ∀ p < lenAt d (at' a 24), OwnV m d' (at' (ptrAt d (at' a 24)) (1048 * p)) 8 ∧
      ∀ q, InRange (ptrAt d (at' (ptrAt d (at' a 24)) (1048 * p)))
        (capAt d (at' (ptrAt d (at' a 24)) (1048 * p)) * 8) q → d'.get? q = d.get? q := fun p hp =>
    OwnV.keepC hpre (ho.patCl p hp) (by decide) hf hk hl fun q hq => hpB p hp q (inR_mono hq (by decide))
  -- the rings: none
  obtain ⟨or, -⟩ := OwnV.keepC hpre ho.rings (by decide) hf hk hl (hA 48 (by decide))
  obtain ⟨-, lr⟩ := hdr_in (a := a) (o := 48) (by decide) (n := 80) h80
  have hnr : lenAt d (at' a 48) = 0 := by rw [ht.nr, hr0]; rfl
  refine ⟨⟨oc, fun c hc => ?_, op, fun p hp => ?_, or, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩,
    ⟨?_, by rw [lc]; exact ht.nc, by rw [lp]; exact ht.np, by rw [lr]; exact ht.nr, fun c hc => ?_, fun p hp => ?_,
      fun b hb => ?_⟩⟩
  · rw [lc] at hc; rw [pc]; exact (gK c hc).1
  · rw [lp] at hp; rw [pp]; exact (pK p hp).1
  · rw [lr, hnr] at hb; exact absurd hb (Nat.not_lt_zero _)
  · rw [lr, hnr] at hb; exact absurd hb (Nat.not_lt_zero _)
  · rw [lr, hnr] at hb; exact absurd hb (Nat.not_lt_zero _)
  · rw [word_in (o := 72) (by decide) h80]; exact ht.lv
  · have hc' : c < lenAt d a := by rw [ht.nc]; exact hc
    obtain ⟨g1, g2, g3⟩ := ht.claim c hc
    obtain ⟨gO, gE⟩ := gK c hc'
    simp only
    rw [pc]
    refine ⟨(vecE_keep (ho.gamma c hc').vec (fun q hq => hcB c hc' 0 (by decide) q (by
      rwa [show at' (at' (ptrAt d a) (40 * c)) 0 = at' (ptrAt d a) (40 * c) from BitVec.add_zero _])) gE).trans g1,
      ?_, ?_⟩
    · rw [word_in (o := 24) (by decide) (n := 40) fun q hq => ec q (inR_shift (o := 40 * c) hq (by
        have := Nat.mul_le_mul_left 40 (show c + 1 ≤ capAt d a by omega); omega))]
      exact g2
    · rw [word_in (o := 32) (by decide) (n := 40) fun q hq => ec q (inR_shift (o := 40 * c) hq (by
        have := Nat.mul_le_mul_left 40 (show c + 1 ≤ capAt d a by omega); omega))]
      exact g3
  · have hp' : p < lenAt d (at' a 24) := by rw [ht.np]; exact hp
    obtain ⟨q1, q2⟩ := ht.pat p hp
    obtain ⟨pO, pE⟩ := pK p hp'
    have hb := hpB p hp'
    simp only
    rw [pp]
    refine ⟨?_, ?_⟩
    · obtain ⟨hp0, hl0⟩ := hdr_in (o := 0) (by decide) (n := 1048) hb
      rw [show at' (at' (ptrAt d (at' a 24)) (1048 * p)) 0 = at' (ptrAt d (at' a 24)) (1048 * p) from
        BitVec.add_zero _] at hp0 hl0
      unfold vecW
      rw [hp0, hl0, wsAt_congr fun q hq => pE q (inR_mono hq (by
        have := (ho.patCl p hp').vec.le; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 8 this))]
      exact q1
    · rw [← q2]
      refine esAt_congr fun o ho => ?_
      rw [atAdd]
      exact word_in (o := 24 + o) (by omega) hb
  · rw [hr0] at hb; exact absurd hb (Nat.not_lt_zero _)


/-- **`Fix353` and the terms through a step** writing the stack, the registry and bytes that were not data memory,
keeping the frame words `FixB.moveC` needs, frame 8 and the terms' header. -/
theorem Fix353.moveC {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {c : Nat}
    {st st' : MachineState} (hpre : Pre C K m) (h : Fix353 C K m lam phi c st)
    (ht : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0))
    (hf : SameOutside st.data.dmem st'.data.dmem (WrC K m st.data.dmem))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = B m)
    (hcf : CallFrame (mE m) (B m) (svWs m) st'.data)
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hri : Alloc.RegInv st'.data.dmem)
    (kw : ∀ o, KeepB o → word st'.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o))
    (k8 : word st'.data.dmem (at' (B m) 8) = word st.data.dmem (at' (B m) 8))
    (k136 : word st'.data.dmem (at' (B m) 136) = word st.data.dmem (at' (B m) 136))
    (k624 : word st'.data.dmem (at' (B m) 624) = word st.data.dmem (at' (B m) 624))
    (k1128 : ∀ q, InRange (at' (B m) 1128) 24 q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (h80 : ∀ q, InRange (at' (B m) 304) 80 q → st'.data.dmem.get? q = st.data.dmem.get? q) :
    Fix353 C K m lam phi c st' ∧ TermsAt st'.data.dmem (at' (B m) 304) (tAt m c 0) := by
  obtain ⟨ho, ht'⟩ := terms_keepC hpre h.own ht rfl hf hk hl h80
  refine ⟨⟨FixB.moveC hpre h.fx hf hk hsp hcf hl hri kw k136 k624 k1128, h.lt, ?_, ?_, ho, ?_⟩, ht'⟩
  · rw [k8, h.w8]; unfold slotP; rw [kw 296 (.inl (by decide))]
  · rw [kw 96 (.inl (by decide))]; exact h.w96
  · obtain ⟨sb, hb⟩ := h.base
    have h24 : ∀ q, InRange (at' (at' (B m) 304) 24) 24 q → st'.data.dmem.get? q = st.data.dmem.get? q :=
      fun q hq => h80 q (inR_shift (o := 24) hq (by decide))
    obtain ⟨-, hel⟩ := OwnV.keepC hpre h.own.pats (by decide) hf hk hl h24
    refine ⟨sb, hb.fx, hb.own, hb.since.step (hf.mono fun q h => .inl h) (fun q _ h => hk q h)
      (fun q hq => hl q (hb.since.kp q hq)) (fun o ho _ _ => kw o ho) k136 k624 fun q hq => ?_,
      hb.pf.keep h.own.pats.vec h24 hel⟩
    rcases hq with hq | hq | hq
    · exact k1128 q hq
    · exact h80 q (inR_mono hq (by decide))
    · exact h80 q (inR_shift (a := at' (B m) 304) (o := 48) (m := 24) (by rw [atAdd]; exact hq) (by decide))

end

end

end X86.Pilot.StackOpenBasis
