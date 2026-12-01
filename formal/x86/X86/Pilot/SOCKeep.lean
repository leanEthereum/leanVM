module

public import X86.Pilot.SOCTKit

/-!
# `stack_open::commit`: what the steps after `sample_vec` keep

The `ProverData`'s blocks through a step that misses the prover state (`pdb_keep`); a new vector through writes that
keep its header and its block (`NewV.keep`); a new block apart from the entry's data outside the stream's block
(`freshO_not`, `newv_apart`).
-/

namespace X86.Pilot.SOCKeep

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCImg X86.Pilot.SOCFresh X86.Pilot.SOCBody X86.Pilot.StackOpenPs
  X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk vecE esAt)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The `ProverData`'s blocks** through a step that misses the prover state. -/
theorem pdb_keep {K : Nat} {m : MachineData} (hpre : Pre K m) {st st' : MachineState} (bd : Body K m st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (InRange (Stack K m).1 (stack + 224 + K) q ∧ ¬InRange (at' (B m) 32) 8 q ∧
      ¬InRange (at' (B m) 96) 64 q) ∨ InRange base size q ∨ st.data.dmem.get? q = none)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem) :
    ∀ q, PDB (argsOf m) st'.data.dmem (at' (B m) 96) q ↔ PDB (argsOf m) st.data.dmem (at' (B m) 96) q := by
  have hpos : 0 < (argsOf m).cwLen := by
    show 0 < stN m * 2 ^ rtOf m
    have := hpre.lanes; have := hpre.nl1
    exact Nat.mul_pos (by rw [hpre.lanes]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  refine (PDAt.keep bd.pd hpos hf (fun q hx hq => ?_) (fun q hx hq => ?_) (fun q hq => hlv q (pdb_byte bd.pd hq).2.1)
    (fun q _ => hk q)).2
  · have hs := frame_stk hpre (by decide) (by decide) hq
    rcases hX q hx with h | h | h
    · exact h.2.2 hq
    · exact stk_notG hpre hs h
    · have := stk_data hpre bd.cf hs
      rw [h] at this
      exact absurd this (by decide)
  · obtain ⟨hn, hs, hg⟩ := pdb_byte bd.pd hq
    rcases hX q hx with h | h | h
    · have := mapped_q (stk_ok hpre).1 (h.1.mono (by show stack + 224 + K ≤ stack + 232 + K; omega))
        (Nat.le_refl _)
      rw [hn] at this
      exact absurd this (by decide)
    · exact hg h
    · rw [h] at hs
      exact absurd hs (by decide)

omit [XHostV] in
/-- **A new vector** through writes that keep its header and its block's data and registry entry. -/
theorem NewV.keep {m : MachineData} {d d' : DataMem} {v : BitVec 64} (h : NewV m d v)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hk : ∀ q, InRange (ptrAt d v) (blkAt d v 16) q → (d'.get? q).isSome) :
    NewV m d' v ∧ ptrAt d' v = ptrAt d v ∧ blkAt d' v 16 = blkAt d v 16 ∧ lenAt d' v = lenAt d v := by
  obtain ⟨hp, hl⟩ := hdr_in (a := v) (o := 0) (by decide) h24
  have hw := word_in (a := v) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at hp hl hw
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [hw]
  have hb : blkAt d' v 16 = blkAt d v 16 := by unfold blkAt; rw [hc]
  refine ⟨⟨SOCT.vecAt_keepR h.vec h24 hlive fun h0 i hi => ?_, ?_⟩, hp, hb, hl⟩
  · refine hk _ (inR ?_)
    unfold blkAt; simp only [h0, ite_false]; exact hi
  · rw [hp, hb]
    obtain ⟨f1, f2, -, f4⟩ := h.fresh
    exact ⟨f1, f2, fun i hi => hk _ (inR hi), f4⟩

omit [XHostV] in
/-- A byte of a new block is not a byte of the entry's data outside the stream's block. -/
theorem freshO_not {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (h : FreshO m d p n) {q : BitVec 64}
    (hq : InRange p n q) (hm : (m.dmem.get? q).isSome) (hb : ¬PsBlk m q) : False := by
  have e := add_sub_q p q
  rcases h.2.1 _ hq with h1 | h1
  · rw [e] at h1
    rw [h1] at hm
    exact absurd hm (by decide)
  · rw [e] at h1
    exact hb h1

omit [XHostV] in
/-- A new vector's block is apart from a range of the entry's data outside the stream's block. -/
theorem newv_apart {m : MachineData} {d : DataMem} {v a : BitVec 64} {k : Nat} (h : NewV m d v)
    (hc : capAt d v ≠ 0) (hna : NoWrap a k) (hk : 0 < k)
    (hr : ∀ q, InRange a k q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q) :
    Apart (ptrAt d v) (capAt d v * 16) a k := by
  have hb : blkAt d v 16 = capAt d v * 16 := by unfold blkAt; simp only [hc, ite_false]
  refine (apart_of_out hna hk (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) fun i hi ha => ?_).symm
  obtain ⟨h1, h2⟩ := hr _ ha
  exact freshO_not h.fresh (by rw [hb]; exact inR hi) h1 h2

omit [XHostV] in
/-- A byte of a new vector's block is data memory. -/
theorem newv_data {m : MachineData} {d : DataMem} {v : BitVec 64} (h : NewV m d v) {q : BitVec 64}
    (hq : InRange (ptrAt d v) (blkAt d v 16) q) : (d.get? q).isSome :=
  mapped_q h.fresh.2.2.1 hq (Nat.le_refl _)

end

end

end X86.Pilot.SOCKeep
