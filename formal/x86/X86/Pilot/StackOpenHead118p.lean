module

public import X86.Pilot.StackOpenHead118q
public import X86.Pilot.GFrGrind
public import X86.Pilot.WdcRgKit

/-!
# `stack_open::open`'s head: back from `grind(13)` (`post118`), the claims' loop's exit (`h118x`), `h118`

After the grind: `Body` (the call frame over the erased entry: the old stream block is in `PsBlocks`), the config and
the claims' `Vec` (their blocks fresh since the entry, apart from the old block), the vectors' bytes apart (`PsSep` of
the memory itself), the grind as the program's first move (`grind_runs`, `Cont.bind`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `grind(13)`**: cut 142. -/
theorem post118 {C : Callees} {K k KG : Nat} {m : MachineData} (hpre : Pre C K m) (hK : KG ≤ K + 8) {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {st1 : MachineState} (c : C118 K m st st1.data) (hP : GrindN.Pre KG st1.data)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + 142)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : GrindN.Post KG st1.data st2.data)
    (hcf2 : CallFrameOut (mE m) (B m) (svWs m) (InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
      st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : At142 C K k m st2 := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  have hsel : AddScalar.selfOf st1.data = psP m := c.rdi
  have hv := vOf118 c
  have hq' := hq
  obtain ⟨n, -, -, hvec, hel, hre, -, hsv⟩ := id hq'
  have hf2 := fr118 hq
  have hold : ∀ q, InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data) q →
      PsBlocks m q ∧ (m.dmem.get? q).isSome := fun q h => old118 hpre a c h
  -- the bytes `grind` keeps
  have hm1 : ∀ q, PsBytes m.dmem (psP m) q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq =>
    (c.fr q fun h => (hpre.psR q hq).2.1 (inStk_stack hpre h)).trans (a.fx.psb q hq)
  have hmk1 : ∀ q, MkBytes m.dmem (psP m) q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq => hm1 q (mk_sub hq)
  have hmkX : ∀ q, MkBytes m.dmem (psP m) q → ¬X118 KG st1.data q := fun q hq h => by
    obtain ⟨hs, hnS, hnG⟩ := hpre.psR q (mk_sub hq)
    obtain ⟨a1, a2⟩ := hpre.mkA q hq
    rcases h with h | h | h | h | h
    · rw [hsel] at h; exact a1 h
    · refine a2 ?_
      have h' := h
      obtain ⟨ep, -, ec⟩ := hdr118 hpre a c
      unfold AddScalar.blkM AddScalar.ptrM blkAt at h'
      rw [hv, ec, ep] at h'
      split at h'
      · exact absurd h' (by unfold InRange; omega)
      · exact h'
    · exact hnG h
    · exact hnS (w118 hpre hK c h)
    · rw [hmk1 q hq] at h; rw [h] at hs; exact absurd hs (by decide)
  have hmk : ∀ q, MkBytes st1.data.dmem (psP m) q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq =>
    hf2 q (hmkX q ((mk_congr hmk1 q).mp hq))
  -- the call frame
  have hcf : CallFrame (mE m) (B m) (svWs m) st2.data := ⟨hcf2.words, hcf2.df, fun q hq => hcf2.kept q (fun hr => by
    have := (hold q hr).1
    rw [mE_none (.inr this)] at hq
    exact absurd hq (by decide)) hq⟩
  have hsp : rspOf st2.data = B m := by
    rw [hsp2, c.rsp, BitVec.add_assoc, bG hpre]; rfl
  -- data memory and the registry at bytes fresh since the entry
  have hkF : KeptF m st1.data.dmem st2.data.dmem := fun q hn hs =>
    hsv.2.1 q (fun hr => by have := (hold q hr).2; rw [hn] at this; exact absurd this (by decide)) hs
  have hlF : ∀ q, m.dmem.get? q = none → (st1.data.dmem.get? q).isSome →
      live st2.data.dmem q = live st1.data.dmem q := fun q hn hs =>
    live118 hq hs fun hr => by have := (hold q hr).2; rw [hn] at this; exact absurd this (by decide)
  have hfWb : SameOutside st1.data.dmem st2.data.dmem (Wb m st1.data.dmem) :=
    hf2.mono fun q h => x118_wb hpre hK a c h
  have kw2 : ∀ o, o + 8 ≤ 5424 → word st2.data.dmem (at' (B m) o) = word st1.data.dmem (at' (B m) o) :=
    fun o ho => hf2.word fun i hi => x118_frame hpre hK a c ho hi
  -- the prover state's vectors
  have hpsOk1 : PSOk st1.data.dmem (psP m) := psOk_stk hpre c.fr c.kp a.fx.bd.psOk
  have h280 := ps118 hpre a c
  have hdata : ∀ q, InRange (psP m) 280 q → (st1.data.dmem.get? q).isSome := fun q hq => by
    rw [h280 q hq]; exact psByte_some hpre hq
  have hpN := hpre.psN
  unfold NoWrap at hpN
  have h256 : ∀ q, InRange (at' (psP m) 256) 24 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq => by
    have hq' : InRange (psP m) 280 q := inR_shift (o := 256) hq (by decide)
    refine hf2 q fun h => ?_
    rcases h with h | h | h | h | h
    · rw [hsel] at h
      have e256 : (at' (psP m) 256).toNat = (psP m).toNat + 256 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e256]; omega), e256] at hq
      rw [inRange_iff (by omega)] at h
      omega
    · exact (hpre.psX q hq').2 (hold q h).1
    · exact notIn_of_apart hpre.psG hpre.psN base_nw hq' h
    · exact inStk_ps hpre (inStk_of hpre (w118 hpre hK c h)) hq'
    · have := hdata q hq'; rw [h] at this; exact absurd this (by decide)
  have hvH : VecAt st2.data.dmem (at' (psP m) 256) 24 := by
    obtain ⟨hpH, -⟩ := hdr_in (a := psP m) (o := 256) (by decide) h280
    have hcH : capAt st1.data.dmem (at' (psP m) 256) = capAt m.dmem (at' (psP m) 256) := by
      unfold capAt; rw [word_in (a := psP m) (o := 256) (by decide) h280]
    refine vecAt_keepO hpsOk1.merkle h256 (fun q hr hs => hsv.2.1 q hr hs) (fun h0 q hq hr => ?_) (fun h0 => ?_)
    · obtain ⟨c0, hr'⟩ := old118m hpre a c hr
      rw [hpH, hcH] at hq
      rw [hcH] at h0
      obtain ⟨-, -, -, nS, -, -⟩ := hpre.psOk.stream.own c0
      obtain ⟨-, -, -, nH, -, -⟩ := hpre.psOk.merkle.own h0
      exact notIn_of_apart (hpre.sbH c0 h0) nS nH hr' hq
    · obtain ⟨-, -, o3, o4, -, -⟩ := hpsOk1.merkle.own h0
      have h1 := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide))
      rw [BitVec.add_zero] at h1
      refine live118 hq h1 fun hr => ?_
      obtain ⟨c0, hr'⟩ := old118m hpre a c hr
      have h0' := h0
      rw [hcH] at h0'
      obtain ⟨-, -, -, nS, -, -⟩ := hpre.psOk.stream.own c0
      obtain ⟨-, -, -, nH, -, -⟩ := hpre.psOk.merkle.own h0'
      have hin : InRange (ptrAt m.dmem (at' (psP m) 256)) (capAt m.dmem (at' (psP m) 256) * 24)
          (ptrAt st1.data.dmem (at' (psP m) 256)) := by
        rw [hpH]; exact inR0' (Nat.mul_pos (Nat.pos_of_ne_zero h0') (by decide))
      exact notIn_of_apart (hpre.sbH c0 h0') nS nH hr' hin
  -- the body
  have hlv : ∀ q, (m.dmem.get? q).isSome → ¬Freed m q → ¬PsBlocks m q → live st2.data.dmem q = live m.dmem q :=
    fun q hq h1 h2 => by
      have hs : (st1.data.dmem.get? q).isSome := c.cf.kept q (by rw [mE_out fun h => h.elim h1 h2]; exact hq)
      exact (live118 hq' hs fun hr => h2 (hold q hr).1).trans ((c.lv q).trans (a.fx.bd.lv q hq h1 h2))
  -- the registry's invariant through the stream's resize
  have hri : Alloc.RegInv st2.data.dmem := by
    have h1 := Reg0Alloc.regInv_same a.fx.bd.ri c.lv c.kp
    have hc0 : capAt st2.data.dmem (AddScalar.vOf st1.data) ≠ 0 := by
      have hl := congrArg List.length hel
      simp only [elems, List.length_map, List.length_range, List.length_append, List.length_cons,
        List.length_nil] at hl
      have := hvec.le
      omega
    obtain ⟨-, hl2, hM2, -⟩ := hvec.own hc0
    refine Reg0Alloc.regInv_resized h1 hre hM2 hl2 (by omega) (fun h0 => ?_) hsv.2.1
    have hs1 : VecAt st1.data.dmem (AddScalar.vOf st1.data) 16 := by rw [hv]; exact hpsOk1.stream
    by_cases hc : capAt st1.data.dmem (AddScalar.vOf st1.data) = 0
    · exfalso; apply h0; simp only [AddScalar.blkM, blkAt, hc, ite_true]
    · have e : AddScalar.blkM st1.data = capAt st1.data.dmem (AddScalar.vOf st1.data) * 16 := by
        simp only [AddScalar.blkM, blkAt, hc, ite_false]
      rw [e]
      exact (hs1.own hc).2.1
  have hood : OodK m st2.data.dmem := by
    have o1 : OodK m st1.data.dmem := OodK.stepW hpre a.fx.bd.ood c.fr fun _ h => .inl (inStk_stack hpre h)
    refine OodK.stepW hpre o1 hf2 fun q h => ?_
    rcases h with h | h | h | h | h
    · rw [hsel] at h; exact .inr (.inr (.inr (.inl (Nat.lt_of_lt_of_le h (by decide)))))
    · exact .inr (.inr (.inr (.inr (hold q h).1)))
    · exact .inr (.inl h)
    · exact .inl (inStk_stack hpre (inStk_of hpre (w118 hpre hK c h)))
    · exact .inr (.inr (.inl h))
  have hbd : Body K m st2 := ⟨hsp, hcf, (a.fx.bd.fr.trans (c.fr.trans hf2)).mono fun q h => by
      rcases h with h | h | h
      · exact h
      · exact inStk_wr hpre h
      · exact x118_wr hpre hK a c h,
    hlv, ⟨hv ▸ hvec, hvH⟩, hri, hood⟩
  have hcfg : CfgF m st2.data.dmem :=
    CfgAt.moveF c.cfg hfWb hkF hlF (kw2 _ (by decide)) (kw2 _ (by decide)) (kw2 _ (by decide)) (kw2 _ (by decide))
      (kw2 _ (by decide)) (kw2 _ (by decide)) (kw2 _ (by decide)) (kw2 _ (by decide))
  have hclv : ClV m st2.data.dmem := ClV.keepF c.clv hfWb hkF hlF (kw2 _ (by decide)) (kw2 _ (by decide))
    (kw2 _ (by decide))
  -- the stream's new block: the old block's bytes, or bytes that were not data memory
  have hnew : ∀ q, InRange (ptrAt st2.data.dmem (AddScalar.vOf st1.data))
      (capAt st2.data.dmem (AddScalar.vOf st1.data) * 16) q →
      InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data) q ∨ st1.data.dmem.get? q = none := fun q hq => by
    by_cases hr : InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data) q
    · exact .inl hr
    · refine .inr ?_
      have := hre.1 _ hq (by rw [add_sub']; exact hr)
      rwa [add_sub'] at this
  have hstk1 : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (st1.data.dmem.get? q).isSome := fun q hs => by
    have h1 := stack_some hpre hs
    have hx : ¬OutX m q := fun hx => by
      have := hpre.stkX q hs
      exact hx.elim this.1 this.2
    rw [← mE_out hx] at h1
    exact c.cf.kept _ h1
  have hsep : PsSep K m st2.data.dmem st2.data.dmem := fun q hq => by
    refine ⟨rfl, ?_⟩
    rcases hq with hq | hq | hq
    · have hm1' := (mk_congr hmk q).mp hq
      have hm := (mk_congr hmk1 q).mp hm1'
      have hR := hpre.psR q (mk_sub hm)
      have e : st2.data.dmem.get? q = m.dmem.get? q := (hmk q hm1').trans (hmk1 q hm)
      exact ⟨fun h => (hpre.mkA q hm).1 (inR_shift (o := 0) (m := 232) (by rwa [BitVec.add_zero]) (by decide)),
        hR.2.1, hR.2.2, by rw [e]; exact hR.1⟩
    · have hq' : InRange (psP m) 280 q := inR_shift (o := 232) hq (by decide)
      have hx : ¬OutX m q := fun hx => by
        have := hpre.psX q hq'
        exact hx.elim this.1 this.2
      refine ⟨fun h => ?_, fun hs => inStk_ps hpre (inStk_of hpre hs) hq',
        notIn_of_apart hpre.psG hpre.psN base_nw hq',
        hcf.kept q (by rw [mE_out hx]; exact psByte_some hpre hq')⟩
      have e232 : (at' (psP m) 232).toNat = (psP m).toNat + 232 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e232]; omega), e232] at hq
      rw [inRange_iff (by omega)] at h
      omega
    · have hl : lenAt st2.data.dmem (at' (psP m) 232) ≤ capAt st2.data.dmem (at' (psP m) 232) := (hv ▸ hvec).le
      have hq2 : InRange (ptrAt st2.data.dmem (AddScalar.vOf st1.data))
          (capAt st2.data.dmem (AddScalar.vOf st1.data) * 16) q := by
        rw [hv]; unfold InRange at hq ⊢; omega
      have hc0 : capAt st2.data.dmem (AddScalar.vOf st1.data) ≠ 0 := fun h0 => by
        rw [h0] at hq2; unfold InRange at hq2; omega
      obtain ⟨-, -, oM, oN, oA, -⟩ := hvec.own hc0
      have hsm : (st2.data.dmem.get? q).isSome := by
        have := oM (q - ptrAt st2.data.dmem (AddScalar.vOf st1.data)).toNat hq2
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      have hnb : ¬InRange base size q := notIn_of_apart oA oN base_nw hq2
      rcases hnew q hq2 with h | h
      · have hb := (hold q h).1
        exact ⟨fun h' => (hpre.psX q (inR_shift (o := 0) (m := 232) (by rwa [BitVec.add_zero]) (by decide))).2 hb,
          fun hs => (hpre.stkX q hs).2 hb, hnb, hsm⟩
      · refine ⟨fun h' => ?_, fun hs => ?_, hnb, hsm⟩
        · have := hdata q (inR_shift (o := 0) (m := 232) (by rwa [BitVec.add_zero]) (by decide))
          rw [h] at this; exact absurd this (by decide)
        · have := hstk1 q hs
          rw [h] at this; exact absurd this (by decide)
  -- the grind as the program's first move
  have hps1 : psOf st1.data.dmem (psP m) = psOf m.dmem (psP m) := psOf_congr hm1
  have hps0 : psOf st.data.dmem (psP m) = psOf m.dmem (psP m) := psOf_congr a.fx.psb
  have hc : Cont (whole C m) (psOf m.dmem (psP m)) ((Mv.grindE 13).bind fun _ => restSamples C m [] 16)
      (psOf st1.data.dmem (psP m)) := by
    have := a.cont
    rw [hps0] at this
    rw [hps1]
    exact this
  have hw0 : word st1.data.dmem (psP m) = 0 := by have := hP.ground; rwa [hsel] at this
  have hm8 : Mapped st1.data.dmem (psP m) 8 := by have := hP.sM; rw [hsel] at this; exact this.mono (by decide)
  have hb13 : GrindN.bitsOf st1.data = 13 := by unfold GrindN.bitsOf; rw [c.rsi]; rfl
  have hrun := grind_runs hsel (((psME hpre).mono (by decide)).of_kept hcf.kept) hq hmk (by rw [hb13]; decide)
    (by rw [hb13]; decide) (ground_none hm8 hw0)
  rw [hb13] at hrun
  have hfw : WordsAt st2.data.dmem (B m) (frameWs m) :=
    fw_keep (fun p hp => (List.mem_append.mp hp).elim (c.ws p) (c.lw p)) fun o ho => kw2 o (by
      have := fwO_le o ho; omega)
  exact ⟨hpc2, hbd, hcfg, (hcs2 .r14 rfl).trans c.r14, ⟨_, hsep⟩, hclv,
    Cont.bind (f := fun _ => restSamples C m [] 16) hc hrun, hfw⟩

/-- **What `grind`'s contract adds at the call** to `GrindN.Pre` (`GrindN.Pre'`: `D + 3696 ≤ KG`, a passing nonce below
`2 ^ 64 - 1`, `Reg0`, `first_nonce`'s mask tables): an obligation for the precondition. -/
def GrindX (C : Callees) (K k KG D : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At118 C K k m (clN m + 1) st → ∀ d, C118 K m st d → GrindN.Pre KG d → GrindN.Pre' KG D d

/-- **The claims' loop's exit and `grind(13)`**, `216 ≤ KG ≤ K + 8`. -/
theorem h118x {C : Callees} {K k KG D : Nat} (hp : Placed code k) (hKG : 216 ≤ KG) (hK : KG ≤ K + 8)
    (hg : Spec (Labels.label grindL) (GrindN.Pre' KG D) (GrindN.Post KG)) (hx : GrindX C K k KG D) :
    ∀ m, Pre C K m → ∀ st, At118 C K k m (clN m + 1) st → Eventually stepX (At142 C K k m) st := by
  intro m hpre st a
  refine walk118 hp hpre a fun st1 c hpc1 => ?_
  refine CallFrame.free (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 hg
    (hx m hpre st a st1.data c (pre118 hpre hKG hK a c))
    (X := X118 KG st1.data) (Rf := InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
    (fun _ hq => ⟨fr118 hq, by obtain ⟨_, -, -, -, -, -, -, hsv⟩ := hq; exact hsv⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 =>
      .done _ (post118 hpre hK a c (pre118 hpre hKG hK a c) hpc2 hsp2 hq hcf2 hcs2)
  intro p hp j hj
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hp8 : p.1 + 8 ≤ 5424 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact x118_frame hpre hK a c hp8 hj

/-- **A claim's range checked**, or after the last the count's check and the grind. -/
theorem h118 {C : Callees} {K k KG D : Nat} (hp : Placed code k) (hKG : 216 ≤ KG) (hK : KG ≤ K + 8)
    (hg : Spec (Labels.label grindL) (GrindN.Pre' KG D) (GrindN.Post KG)) (hx : GrindX C K k KG D) :
    H118 C K k := fun m hpre t st a => by
  rcases Nat.lt_or_ge t (clN m) with ht | ht
  · exact Eventually.mono (h118c hp m hpre t st a ht) fun _ h => .inl h
  · rcases Nat.eq_or_lt_of_le ht with e | e
    · subst e
      exact Eventually.mono (h118o hp m hpre st a) fun _ h => .inl h
    · have e' : t = clN m + 1 := Nat.le_antisymm a.le e
      subst e'
      exact Eventually.mono (h118x hp hKG hK hg hx m hpre st a) fun _ h => .inr h

end

end

end X86.Pilot.StackOpenHead
