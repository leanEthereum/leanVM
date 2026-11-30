module

public import X86.Pilot.StackOpenBasis281Defs
public import X86.Pilot.StackOpenHead155Kit

/-!
# `stack_open::open`'s basis: a kit

`KeepB`: the frame words the basis' cuts read (`KeepO` and `phi` at 3320). `PsSep.keepC`: `PsSep` through writes in
the state's first 232 bytes, the stack, the registry and bytes that were not data memory. `Fix281.moveC`: `Fix281`
and the prover state through a step writing only the stack, the registry and fresh bytes.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenPs

@[expose] public section

/-- The frame words `Fix281` reads: the frame's values, the config's, the claims' `Vec`'s. -/
def kbO : List Nat := fwO ++ [952, 880, 960, 944, 280, 288, 968, 976, 296, 936, 168]

/-- The frame words the basis' cuts read: `kbO`'s and `phi`'s (3320 to 5368). -/
def KeepB (o : Nat) : Prop := o ∈ kbO ∨ 3320 ≤ o ∧ o + 8 ≤ 5368

/-- Their range: `64 ≤ o`, `o + 8 ≤ 5368`, and none from 1088 to 3320. -/
theorem keepB_le {o : Nat} (h : KeepB o) : 64 ≤ o ∧ o + 8 ≤ 5368 ∧ (o + 8 ≤ 1088 ∨ 3320 ≤ o) := by
  rcases h with h | h
  · simp only [kbO, fwO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

/-- A step's writes: the stack, the registry, bytes that were not data memory. -/
def WrC [AllocModel] (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InStk K m q ∨ InRange base size q ∨ d.get? q = none

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- **`PsSep` through writes** in the state's first 232 bytes, the stack, the registry and bytes that were not data
memory. -/
theorem PsSep.keepC {K : Nat} {m : MachineData} {dg d d' : DataMem} (h : PsSep K m dg d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (psP m) 232 q ∨ InRange (Stack K m).1 (Stack K m).2 q ∨
      InRange base size q ∨ d.get? q = none) : PsSep K m dg d' := fun q hq => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq
  refine ⟨(hf q fun hx => ?_).trans h1, h2, h3, h4, h5⟩
  rcases hX q hx with h' | h' | h' | h'
  · exact h2 h'
  · exact h3 h'
  · exact h4 h'
  · rw [← h1, h'] at h5; exact absurd h5 (by decide)

/-- **`Fix281` and the prover state through a step** writing the stack, the registry and fresh bytes, the frame
words `KeepB` kept. -/
theorem Fix281.moveC {C : Callees} {K : Nat} {m : MachineData} {phi : List V} {st st' : MachineState}
    (hpre : Pre C K m) (h : Fix281 K m phi st) (hf : SameOutside st.data.dmem st'.data.dmem (WrC K m st.data.dmem))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = B m)
    (hcf : CallFrame (mE m) (B m) (svWs m) st'.data)
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hri : Alloc.RegInv st'.data.dmem)
    (kw : ∀ o, KeepB o → word st'.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o)) :
    Fix281 K m phi st' ∧ psOf st'.data.dmem (psP m) = psOf st.data.dmem (psP m) := by
  have hkE := h.bd.cf.kept
  have hpsD : ∀ q, InRange (psP m) 280 q → (st.data.dmem.get? q).isSome := fun q hq => by
    have hx : ¬OutX m q := fun hx => by
      have := hpre.psX q hq
      exact hx.elim this.1 this.2
    exact hkE q (by rw [mE_out hx]; exact psByte_some hpre hq)
  have hps : ∀ q, InRange (psP m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hf q fun hx => by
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
  refine ⟨⟨⟨hsp, hcf, (h.bd.fr.trans hf).mono fun q hq => ?_,
    fun q hq h1 h2 => (hl q (h.bd.ko q (fun h => h.elim h1 h2) hq)).trans (h.bd.lv q hq h1 h2),
    psOk_keep2 h.bd.psOk (fun q hq => hps q (inR_shift (o := 232) hq (by decide))) hk hl, hri,
    OodK.stepW hpre h.bd.ood hf fun q hx => by
      rcases hx with hx | hx | hx
      · exact .inl (inStk_stack hpre hx)
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))⟩, ?_, ?_,
    ⟨dg, hdg'⟩, fw_keep h.fw fun o ho => kw o (.inl ?_), ?_⟩, ?_⟩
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
  · exact List.mem_append_left _ ho
  · rw [← h.phiAt]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    exact kw _ (.inr (by omega))
  · exact psOf_eq (fun q hq => hps q (inR_shift (o := 0) (by rwa [BitVec.add_zero]) (by decide)))
      ((PsSep.stream hdg').trans (PsSep.stream hdg).symm)
      ((PsSep.merkle hdg').trans (PsSep.merkle hdg).symm)

/-- A stack byte is data memory in the erased entry. -/
theorem inStk_mE {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64} (h : InStk K m q) :
    ((mE m).dmem.get? q).isSome := by
  have hs := inStk_stack hpre h
  have hx : ¬OutX m q := fun hx => by
    have := hpre.stkX q hs
    exact hx.elim this.1 this.2
  rw [mE_out hx]
  exact stack_some hpre hs

/-- **An owned vector through `WrC` writes** keeping its header: it stays owned, its elements' bytes kept. -/
theorem OwnV.keepC {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem} {v : BitVec 64}
    {e : Nat} (h : OwnV m d v e) (he : 0 < e) (hf : SameOutside d d' (WrC K m d))
    (hk : Kept d d') (hl : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q) :
    OwnV m d' v e ∧ ∀ q, InRange (ptrAt d v) (capAt d v * e) q → d'.get? q = d.get? q := by
  obtain ⟨hp, hlen⟩ := hdr_in (a := v) (o := 0) (by decide) h24
  have hw := word_in (a := v) (o := 0) (by decide) h24
  rw [show at' v 0 = v from BitVec.add_zero _] at hp hlen hw
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [hw]
  have hel : ∀ q, InRange (ptrAt d v) (capAt d v * e) q → d'.get? q = d.get? q := fun q hq => hf q fun hx => by
    have h0 : capAt d v ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hq; unfold InRange at hq; omega
    obtain ⟨-, -, oM, oN, oA, -⟩ := h.vec.own h0
    have hn := h.fr h0 q hq
    rcases hx with hx | hx | hx
    · have := inStk_mE hpre hx; rw [hn] at this; exact absurd this (by decide)
    · exact notIn_of_apart oA oN base_nw hq hx
    · have := oM (q - ptrAt d v).toNat hq
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, hx] at this
      exact absurd this (by decide)
  refine ⟨⟨vecAt_keep24 h.vec he h24 hk hl, fun h0 q hq => ?_⟩, hel⟩
  rw [hc] at h0
  rw [hc, hp] at hq
  exact h.fr h0 q hq

omit [XHost] in
/-- A vector's elements through a change keeping its header and its elements' bytes. -/
theorem vecE_keep {d d' : DataMem} {v : BitVec 64} (hv : VecAt d v 16)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (hel : ∀ q, InRange (ptrAt d v) (capAt d v * 16) q → d'.get? q = d.get? q) : vecE d' v = vecE d v := by
  obtain ⟨hp, hlen⟩ := hdr_in (a := v) (o := 0) (by decide) h24
  rw [show at' v 0 = v from BitVec.add_zero _] at hp hlen
  unfold vecE
  rw [hp, hlen]
  have hle := hv.le
  refine esAt_congr fun o ho => word_in (a := ptrAt d v) (o := o) (n := capAt d v * 16) (by omega) hel

end

end

end X86.Pilot.StackOpenBasis
