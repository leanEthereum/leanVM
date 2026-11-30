module

public import X86.Pilot.ExecScalarsKeep

/-!
# `cpu::execute::execute_scalars`: a `Mem` callee's effect

What the loop needs of a callee that changes the `Mem` (`Mem::put`, `Mem::read`, `bump_access_counts`, `Mem::link`):
`MemEff d d' M X mw`, the decoded `Mem` after it `mw`, its invariant (`MemInv`: `Rep`'s `Mem` fields, its blocks
apart, mapped, not wrapping), data memory kept outside the header, the `Mem`'s blocks, the window `X`, fresh bytes and
the allocator's registry,
its new blocks old ones' bytes or fresh, every other live block still live. Those callees' contracts (not proved
here) are to state their effect in this form. `keep_mem`: `Body` and the other decoded structures through it, with
`X` the scratch bytes.
-/

namespace X86.Pilot.ExecScalarsMemCall

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep

@[expose] public section

variable [AllocModel]

/-- A byte of the `Mem`'s blocks. -/
def InMem (d : DataMem) (M : BitVec 64) (q : BitVec 64) : Prop := ∃ b ∈ memBlocks d M, InRange b.1 b.2 q

/-- The `Mem`'s invariant at `M`. -/
structure MemInv (d : DataMem) (M : BitVec 64) : Prop where
  pages : PagesAt d M
  used : UsedOk d M
  links : GPowX.MapOk d (at' M 24)
  chains : VecAt d (at' M 56) 8
  edges : VecAt d (at' M 80) 8
  unread : VecAt d (at' M 104) 4
  apart : apartL (memBlocks d M)
  own : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Mapped d b.1 b.2 ∧ NoWrap b.1 b.2
  half : GPowX.mN d (at' M 24) ≠ 0 → 2 ≤ GPowX.mN d (at' M 24) ∧ GPowX.mL d (at' M 24) < GPowX.mN d (at' M 24)
  gh : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Apart b.1 b.2 base size

/-- **A `Mem` callee's effect** from `d` to `d'` on the `Mem` at `M`, writing also within `X`: see the module doc. -/
structure MemEff (d d' : DataMem) (M : BitVec 64) (X : BitVec 64 → Prop) (mw : MemW) : Prop where
  dec : memOf d' M = mw
  inv : MemInv d' M
  same : SameOutside d d' fun q => InRange M 144 q ∨ InMem d M q ∨ X q ∨ d.get? q = none ∨ InRange base size q
  new : ∀ b ∈ memBlocks d' M, ∀ i < b.2,
    InMem d M (b.1 + BitVec.ofNat 64 i) ∨ d.get? (b.1 + BitVec.ofNat 64 i) = none
  live : ∀ q n, 0 < n → live d q = some n → Mapped d q n → (∀ i < n, ¬InMem d M (q + BitVec.ofNat 64 i)) →
    live d' q = some n
  kept : KeptOut d d' (InMem d M)

omit [AllocModel] in
theorem apart_symm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := Or.symm h

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {mw : MemW}
  (bd : Body GR m st) (he : MemEff st.data.dmem st'.data.dmem (at' (Fr m) 272) (Scr m) mw)
include bd he

omit bd in
/-- The bytes `keep_mem` keeps: outside the header, the `Mem`'s blocks and the scratch, data memory. -/
theorem kept_byte {q : BitVec 64} (h1 : ¬InRange (at' (Fr m) 272) 144 q)
    (h2 : ¬InMem st.data.dmem (at' (Fr m) 272) q) (h3 : ¬Scr m q) (h4 : (st.data.dmem.get? q).isSome)
    (h5 : ¬InRange base size q) : st'.data.dmem.get? q = st.data.dmem.get? q :=
  he.same q fun h => by
    rcases h with h | h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · rw [h] at h4; exact absurd h4 (by decide)
    · exact h5 h

omit bd he in
/-- A byte of the stack window is not the allocator's registry. -/
theorem win_notBase (hs : Stk (1736 + cStk) m) {q : BitVec 64} (h : InRange (Wn m) nWn q) : ¬InRange base size q := by
  obtain ⟨hk, he⟩ := inRange_eq h
  rw [← he]
  exact not_inRange_of_apart (apart_symm (win_facts hs).2) (win_facts hs).1 base_nw hk

omit he in
/-- A byte of an old `Mem` block was not the entry's data memory. -/
theorem inMem_fresh {q : BitVec 64} (h : InMem st.data.dmem (at' (Fr m) 272) q) : m.dmem.get? q = none := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨hk, he⟩ := inRange_eq hin
  rw [← he]
  exact bd.rep.fresh b (List.mem_append_left _ hb) _ hk

omit he in
/-- The window is the entry's data memory. -/
theorem win_some {q : BitVec 64} (h : InRange (Wn m) nWn q) : (m.dmem.get? q).isSome := by
  obtain ⟨hk, he⟩ := inRange_eq h
  rw [← he]
  exact bd.stk.wMap _ (by unfold nWn at hk; omega)

omit he in
theorem hdr_win {q : BitVec 64} (h : InRange (at' (Fr m) 272) 144 q) : InRange (Wn m) nWn q := by
  have hs := bd.stk
  have hF := fr_nw hs
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hW := (win_facts hs).1
  unfold at' at h
  rw [inRange_add_iff (by omega)] at h
  unfold NoWrap at hW
  rw [X86.Sym.inRange_iff hW]
  unfold nWn
  omega

omit he in
/-- A byte of another block is not a byte of an old `Mem` block. -/
theorem oth_notInMem {o : BitVec 64 × Nat} (ho : o ∈ othBlocks GR st.data.dmem (Fr m) (ctx m).nops) {i : Nat}
    (hi : i < o.2) : ¬InMem st.data.dmem (at' (Fr m) 272) (o.1 + BitVec.ofNat 64 i) := by
  rintro ⟨a, ha, hin⟩
  have hr := bd.rep
  have hoB : o ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := List.mem_append_right _ ho
  have haB : a ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := List.mem_append_left _ ha
  have ha0 : a.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  have ho0 : o.2 ≠ 0 := by omega
  have hap := (List.pairwise_append.mp hr.apart).2.2 a ha o ho ha0 ho0
  exact not_inRange_of_apart (apart_symm hap) (hr.own o hoB ho0).2 (hr.own a haB ha0).2 hi hin

/-- Another block's bytes are kept. -/
theorem oth_agree {o : BitVec 64 × Nat} (ho : o ∈ othBlocks GR st.data.dmem (Fr m) (ctx m).nops) :
    Agree st.data.dmem st'.data.dmem o.1 o.2 := fun i hi => by
  have hs := bd.stk
  have hoB : o ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := List.mem_append_right _ ho
  have hf := bd.rep.fresh o hoB i hi
  refine kept_byte he (fun h => ?_) (oth_notInMem bd ho hi) (blk_out hs bd.rep hoB hi)
    ((bd.rep.own o hoB (by omega)).1 i hi)
    (not_inRange_of_apart (bd.rep.gh o hoB (by omega)) (bd.rep.own o hoB (by omega)).2 base_nw hi)
  have := win_some bd (hdr_win bd h)
  rw [hf] at this
  exact absurd this (by decide)

/-- A frame byte outside the header and the scratch is kept. -/
theorem fr_agree' {o n : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true) (hh : o + n ≤ 272 ∨ 416 ≤ o) :
    Agree st.data.dmem st'.data.dmem (at' (Fr m) o) n := fun i hi => by
  have hs := bd.stk
  have hF := fr_nw hs
  have hq : InRange (Wn m) nWn (at' (Fr m) o + BitVec.ofNat 64 i) := by
    have e1 := fr_nat hs
    have e2 := wn_nat hs
    have hsp := hs.sp
    have hW := (win_facts hs).1
    unfold NoWrap at hW
    unfold at'
    rw [X86.Sym.inRange_iff hW, BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
    unfold nWn
    omega
  refine kept_byte he (fun h => ?_) (fun h => ?_) (fr_out hs hon hav hi)
    (bd.cf.kept _ (win_some bd hq)) (win_notBase hs hq)
  · unfold at' at h
    rw [inRange_add_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
    omega
  · have := win_some bd hq
    rw [inMem_fresh bd h] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.ExecScalarsMemCall
