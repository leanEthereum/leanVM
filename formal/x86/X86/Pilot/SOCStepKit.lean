module

public import X86.Pilot.SOCBody
public import X86.Pilot.SOCWalks
public meta import X86.Pilot.SOCWalks

/-!
# `stack_open::commit`: what every step after the entry uses

The frame (region 0 of every walk) data memory at each cut (`frame_map`); the caller's words as a `CallFrame` from
the cut's machine and back (`cf_start`, `cf_back`); a range data memory at the entry apart from one that was not
(`apart_new`).
-/

namespace X86.Pilot.SOCStep

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Cfg
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The frame** at a cut: data memory, not wrapping, apart from the registry. -/
theorem frame_map {K : Nat} {m : MachineData} (hpre : Pre K m) {d : MachineData}
    (hcf : CallFrameOut m (B m) (ws m) (PsBlk m) d) :
    Mapped d.dmem (B m) 232 ∧ NoWrap (B m) 232 ∧ Apart (B m) 232 base size := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨-, hn, hg⟩ := stackPart hpre (b := B m) (n := 232) (by omega) (by omega)
  refine ⟨fun i hi => stk_data hpre hcf (frame_stk hpre (o := 0) (n := 232) (by decide) (by decide) ?_), hn, hg⟩
  simp only [at', add_ofNat_zero]
  exact StackOpenPs.inR hi

omit [XHostV] [AllocModel] in
/-- The caller's words from a cut's machine. -/
theorem cf_start {m d : MachineData} {Rf : BitVec 64 → Prop} {Bb : BitVec 64} {w : List (Nat × BitVec 64)}
    (h : CallFrameOut m Bb w Rf d) : CallFrame d Bb w d :=
  CallFrame.rebase h h.df (Kept.refl _)

omit [XHostV] [AllocModel] in
/-- Back to the entry's words. -/
theorem cf_back {m d d' : MachineData} {Rf : BitVec 64 → Prop} {Bb : BitVec 64} {w : List (Nat × BitVec 64)}
    (h : CallFrameOut m Bb w Rf d) (h' : CallFrame d Bb w d') : CallFrameOut m Bb w Rf d' :=
  ⟨h'.words, h'.df.trans h.df, fun q hq hm => h'.kept q (h.kept q hq hm)⟩

omit [XHostV] [AllocModel] in
/-- A register a walk keeps. -/
theorem keeps_reg {S : SState} {qs : List Reg64} (h : SOCWalks.keeps S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) :=
  beq_iff_eq.mp (List.all_eq_true.mp h q hq)

omit [XHostV] [AllocModel] in
/-- A list's element by `getD`. -/
theorem getD_range_map {α : Type} (f : Nat → α) {n t : Nat} (h : t < n) (z : α) :
    ((List.range n).map f).getD t z = f t := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

omit [XHostV] [AllocModel] in
/-- A range data memory at `d0` is apart from one whose bytes were not. -/
theorem apart_new {d0 : DataMem} {a b : BitVec 64} {n k : Nat} (ha : Mapped d0 a n) (hna : NoWrap a n) (hn : 0 < n)
    (hk : 0 < k) (hb : ∀ i < k, d0.get? (b + BitVec.ofNat 64 i) = none) : Apart a n b k :=
  apart_of_out hna hn hk fun i hi h => by
    have e := SOCFresh.add_sub_q a (b + BitVec.ofNat 64 i)
    have := ha _ (show (b + BitVec.ofNat 64 i - a).toNat < n from h)
    rw [e, hb i hi] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.SOCStep
