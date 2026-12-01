module

public import X86.Pilot.SOCS70c

/-!
# `stack_open::commit`: what `add_scalar` keeps (`S70`)

The bytes the step keeps (`kp70`): the frame from 24 on, and data bytes outside `ps`'s first 256, the stream's block,
the stack and the registry; a new vector's block is such (`nv70`).
-/

namespace X86.Pilot.SOCS70

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

theorem fp_lo (a b : BitVec 64) : FieldPowers.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem fp_hi (a b : BitVec 64) : FieldPowers.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

section
variable [XHostV] [AllocModel]

/-- **What the step keeps.** -/
theorem kp70 {K : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState} (bd : Body K m st)
    {d d' : MachineData} (c : C70 m st d) (hq : AddScalar.Post d d') {q : BitVec 64}
    (h : (InRange (Stack K m).1 (Stack K m).2 q ∧ (rspOf m).toNat - 200 ≤ q.toNat) ∨
      ((st.data.dmem.get? q).isSome ∧ ¬InRange (psA m) 256 q ∧ ¬SB m st.data.dmem q ∧
        ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q)) :
    d'.dmem.get? q = st.data.dmem.get? q :=
  (c.fr.trans (fr70 hq)) q fun hx => by
    obtain ⟨t, hs⟩ := tx70 hpre hK bd c hx
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact hs h1 h2
    · rcases t with t | t | t | t | t
      · exact h2 t
      · exact h3 t
      · exact h4 (sw t.1)
      · exact h5 t
      · rw [t] at h1; exact absurd h1 (by decide)

/-- A frame byte from 24 on. -/
theorem fr24 {K : Nat} {m : MachineData} (hpre : Pre K m) {o n : Nat} (ho : 24 ≤ o) (hn : o + n ≤ 232) (h0 : 0 < n)
    {q : BitVec 64} (hq : InRange (at' (B m) o) n q) :
    InRange (Stack K m).1 (Stack K m).2 q ∧ (rspOf m).toNat - 200 ≤ q.toNat := by
  obtain ⟨hB, hS1, hS2, h0', h8⟩ := geo hpre
  have e : (at' (B m) o).toNat = (rspOf m).toNat - 224 + o := by
    show (B m + BitVec.ofNat 64 o).toNat = _
    rw [toNat_add_ofNat _ _ (by omega), hB]
  refine ⟨frame_stk hpre hn h0 hq, ?_⟩
  rw [inRange_iff (by rw [e]; omega), e] at hq
  omega

/-- A byte of a new vector's block, apart from the stream's block. -/
theorem nv70 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {v : BitVec 64}
    (h : NewV m st.data.dmem v) {q : BitVec 64} (hq : InRange (ptrAt st.data.dmem v) (blkAt st.data.dmem v 16) q)
    (hS : ¬SB m st.data.dmem q) :
    (st.data.dmem.get? q).isSome ∧ ¬InRange (psA m) 256 q ∧ ¬SB m st.data.dmem q ∧
      ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q :=
  ⟨newv_data h hq, fun hp => freshO_not h.fresh hq (hpre.psR q (.inl (hp.mono (by decide)))).1
      (ps_notB hpre (hp.mono (by decide))), hS,
    fun hs => freshO_not h.fresh hq (stk_m hpre hs) (stk_notB hpre hs),
    fun hg => not_both h.fresh.2.2.2 h.fresh.1 base_nw hq hg⟩

/-- **A new vector kept** through the step. -/
theorem nvk70 {K : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState} (bd : Body K m st)
    {d d' : MachineData} (c : C70 m st d) (hq : AddScalar.Post d d') {o : Nat} (ho : 24 ≤ o) (ho2 : o + 24 ≤ 232)
    (h : NewV m st.data.dmem (at' (B m) o))
    (hS : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) o)) (blkAt st.data.dmem (at' (B m) o) 16) q →
      ¬SB m st.data.dmem q)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SB m st.data.dmem q → live d'.dmem q = live st.data.dmem q)
    (hk : ∀ q, ¬SB m st.data.dmem q → (st.data.dmem.get? q).isSome → (d'.dmem.get? q).isSome) :
    NewV m d'.dmem (at' (B m) o) ∧ ptrAt d'.dmem (at' (B m) o) = ptrAt st.data.dmem (at' (B m) o) ∧
      blkAt d'.dmem (at' (B m) o) 16 = blkAt st.data.dmem (at' (B m) o) 16 ∧
      lenAt d'.dmem (at' (B m) o) = lenAt st.data.dmem (at' (B m) o) ∧
      vecE d'.dmem (at' (B m) o) = vecE st.data.dmem (at' (B m) o) := by
  have h24 : ∀ q, InRange (at' (B m) o) 24 q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq2 =>
    kp70 hpre hK bd c hq (.inl (fr24 hpre ho ho2 (by decide) hq2))
  have hb : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) o)) (blkAt st.data.dmem (at' (B m) o) 16) q →
      d'.dmem.get? q = st.data.dmem.get? q := fun q hq2 =>
    kp70 hpre hK bd c hq (.inr (nv70 hpre h hq2 (hS q hq2)))
  obtain ⟨n2, hp, hbk, hl⟩ := NewV.keep h h24 (fun h0 => by
      have hpos : 0 < blkAt st.data.dmem (at' (B m) o) 16 := by unfold blkAt; simp only [h0, ite_false]; omega
      exact hlv _ (newv_data h (inR0 hpos)) (hS _ (inR0 hpos))) fun q hq2 => hk q (hS q hq2) (newv_data h hq2)
  refine ⟨n2, hp, hbk, hl, SOCS60.vecE_keep h24 fun q hq2 => hb q ?_⟩
  have hle := h.vec.le
  have : (q - ptrAt st.data.dmem (at' (B m) o)).toNat < 16 * lenAt st.data.dmem (at' (B m) o) := hq2
  show (q - ptrAt st.data.dmem (at' (B m) o)).toNat < blkAt st.data.dmem (at' (B m) o) 16
  unfold blkAt
  split
  · omega
  · omega

/-- `ps`'s first 24 bytes, which `add_scalar` keeps. -/
theorem h24_70 {K : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState} (bd : Body K m st)
    {d d' : MachineData} (c : C70 m st d) (hq : AddScalar.Post d d') {q : BitVec 64} (hq2 : InRange (psA m) 24 q) :
    d'.dmem.get? q = d.dmem.get? q := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hW : (W 384 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 384) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega_only [h0, hK]), eB 16 (by decide)]
  have h280 : InRange (psA m) 280 q := hq2.mono (by decide)
  refine fr70 hq q fun hx => ?_
  rcases hx with h | h | h | h | h
  · rw [show AddScalar.selfOf d = psA m from c.rdi] at h
    have pn := hpre.psN
    unfold NoWrap at pn
    rw [inRange_iff (show NoWrap (psA m + BitVec.ofNat 64 24) 232 by
      unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    rw [inRange_iff (show NoWrap (psA m) 24 by unfold NoWrap; omega)] at hq2
    omega
  · rw [blk70 hpre c] at h
    exact (kO bd (hpre.psR q (.inl h280)).1 (ps_notB hpre h280)).2 h
  · exact not_both hpre.psG hpre.psN base_nw h280 h
  · exact not_both hpre.psS hpre.psN (stk_ok hpre).2.1 h280
      (stack_in hpre (n := stack + 392) (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK])
        (h.mono (by omega)))
  · have := c.cf.kept q (ps_data hpre bd.cf h280)
    rw [h] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.SOCS70
