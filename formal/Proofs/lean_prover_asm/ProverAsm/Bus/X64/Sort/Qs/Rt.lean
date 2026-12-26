module

public import ProverAsm.Bus.X64.Sort.Qs.Base
import Elf.X64.Sym.Cfg.RtPost

/-!
# `quicksort<(usize, Placement)>`: the runtime now

`RtNow σc d` carries the runtime's state across the function's calls. It holds at the entry (`rtNow_entry`), across a
leaf that writes the frame and the slice (`RtNow.leaf`), across a callee entered at the frame's base whose `RtPost`
writes a part of the slice (`RtNow.call`), and gives a callee's runtime precondition (`RtNow.rtPre`), its slice's
regions (`RtNow.regions`) and, at a tail call, the `RtPost` from the entry (`RtNow.post`).
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Runtime.LibcWitness (LiveApart.kept GotSlots.frame)

set_option Elab.async false

@[expose] public section

section
variable [Host] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz F : Nat} {Le : α → α → Prop}
  {rt : Runtime} {S S' L c : Nat} {σ σc σc' : RtState} {xs : List α} {m0 d d' d1 d2 : MachineData}

/-- The stack below RSP at `d`, `c` below the entry's, of `S' + c ≤ S` bytes: the entry's. -/
theorem scratchRet_sub (hpre : Pre At sz Le rt S L σ xs m0) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 c)
    (hS : S' + c ≤ S) {a : BitVec 64} (h : scratchRet d S' a) :
    scratchRet m0 S a ∧ a.toNat + c < (rspOf m0).toNat + 8 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  unfold scratchRet at h ⊢
  have e1 : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - c - S' := by
    rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  have e2 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub hS0
  rw [inRange_iff (by rw [e1]; omega), e1] at h
  rw [inRange_iff (by rw [e2]; omega), e2]
  omega

theorem scratch_sub (hpre : Pre At sz Le rt S L σ xs m0) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 c)
    (hS : S' + c ≤ S) {a : BitVec 64} (h : scratch d S' a) : scratch m0 S a := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  unfold scratch at h ⊢
  have e1 : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - c - S' := by
    rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  have e2 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub hS0
  rw [inRange_iff (by rw [e1]; omega), e1] at h
  rw [inRange_iff (by rw [e2]; omega), e2]
  omega

/-- A byte of the stack at the entry is data memory and none of the runtime's. -/
theorem stack_byte (hpre : Pre At sz Le rt S L σ xs m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    ¬σ.own a ∧ (m0.dmem.get? a).isSome := by
  refine ⟨hpre.1.1.1.2.2.2.1 a h, ?_⟩
  obtain ⟨i, hi, rfl⟩ := inRange_elim' h
  exact hpre.1.1.1.1.2.2 i hi

/-- A frame byte is on the stack. -/
theorem fr_scratch (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) {a : BitVec 64} (h : Fr F m0 a) : scratch m0 S a := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  unfold Fr at h; unfold scratch
  rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)] at h
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit [Host] in
theorem scratch_scratchRet' {a : BitVec 64} (h : scratch m0 S a) : scratchRet m0 S a :=
  ProverAsm.Runtime.LibcWitness.scratch_scratchRet h

omit [Host] in
/-- A slice byte, as the slice's base and an index. -/
theorem sl_elim {a : BitVec 64} (h : Sl sz xs m0 a) : ∃ i < sz * xs.length, a = reg m0 .rdi + BitVec.ofNat 64 i :=
  inRange_elim' h

/-- A slice byte is none of the runtime's, data memory, not a GOT slot's, off the stack. -/
theorem sl_byte (hpre : Pre At sz Le rt S L σ xs m0) {a : BitVec 64} (h : Sl sz xs m0 a) :
    ¬σ.own a ∧ (m0.dmem.get? a).isSome ∧ ¬scratchRet m0 S a := by
  obtain ⟨i, hi, rfl⟩ := sl_elim h
  have hoff := (slice_facts hpre.1.1).1
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hend := slice_end hpre.1.1
  refine ⟨slice_not_own hpre.1.1 hi, hpre.2 i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold OffStack NoWrap Apart at hoff
  rw [rsp_sub hS0] at hoff
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  omega

/-- The GOT slots are off the stack and the slice. -/
theorem got_off (hpre : Pre At sz Le rt S L σ xs m0) : ∀ l ∈ runtimeSyms, ∀ i < 8,
    ¬scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) ∧ ¬Sl sz xs m0 (gotAddr l + BitVec.ofNat 64 i) :=
  fun l hl i hi => ⟨hpre.1.1.1.2.2.2.2.2 l hl i hi, (hpre.1.1.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.2 l hl i hi⟩

/-- **At the entry.** -/
theorem rtNow_entry (hpre : Pre At sz Le rt S L σ xs m0) : RtNow sz rt S σ xs m0 σ m0 :=
  ⟨hpre.1.1.1.2.1, hpre.1.1.1.2.2.1, fun _ _ => rfl, fun _ h => .inl h, hpre.1.1.1.2.2.2.2.1, rfl,
    fun _ h => (sl_byte hpre h).1, rfl, rfl⟩

/-- **A leaf writing the frame and the slice** keeps the runtime now. -/
theorem RtNow.leaf (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (h : RtNow sz rt S σ xs m0 σc d)
    (hk : Kept d.dmem d'.dmem) (hso : SameOutside d.dmem d'.dmem (fun a => Fr F m0 a ∨ Sl sz xs m0 a)) :
    RtNow sz rt S σ xs m0 σc d' := by
  obtain ⟨hinv, hla, hso0, hown, hgot, hlive, hno, hth⟩ := h
  have nown : ∀ a, Fr F m0 a ∨ Sl sz xs m0 a → ¬σc.own a := fun a ha ho => by
    rcases ha with ha | ha
    · obtain ⟨h1, h2⟩ := stack_byte hpre (scratch_scratchRet' (fr_scratch hpre hS ha))
      rcases hown a ho with h | h
      · exact h1 h
      · revert h h2; cases m0.dmem.get? a <;> simp
    · exact hno a ha ho
  refine ⟨rt.inv_frame σc _ _ hinv fun a ho => hso a fun ha => nown a ha ho, LiveApart.kept hla hk,
    (hso0.trans hso).mono fun a h => ?_, hown, GotSlots.frame hgot fun l hl i hi => hso _ fun ha => ?_, hlive, hno, hth⟩
  · rcases h with h | h
    · exact h
    · rcases h with h | h
      · exact .inr (.inl (fr_scratch hpre hS h))
      · exact .inr (.inr (.inl h))
  · obtain ⟨h1, h2⟩ := got_off hpre l hl i hi
    rcases ha with ha | ha
    · exact h1 (scratch_scratchRet' (fr_scratch hpre hS ha))
    · exact h2 ha

/-- **A callee's runtime precondition**, RSP `c` below the entry's, with `S' + c ≤ S` bytes of stack. -/
theorem RtNow.rtPre (hpre : Pre At sz Le rt S L σ xs m0) (h : RtNow sz rt S σ xs m0 σc d)
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 c) (hS : S' + c ≤ S) : RtPre rt S' σc d := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have er : (rspOf d).toNat = (rspOf m0).toNat - c := by rw [hrsp, rsp_sub (by omega)]
  refine ⟨⟨by omega, by omega, fun i hi => ?_⟩, h.1, h.2.1, fun a ha ho => ?_, h.2.2.2.2.1,
    fun l hl i hi hs => (got_off hpre l hl i hi).1 (scratchRet_sub hpre hrsp hS hs).1⟩
  · have hsr : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - c - S' + i)) :=
      (by unfold scratchRet InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
    have hown := (stack_byte hpre hsr).1
    have := hpre.1.1.1.1.2.2 (S - c - S' + i) (by omega)
    have e : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - c - S' + i) =
        rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
        toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), er]; omega), rsp_sub (by omega), er]
      omega
    rw [e] at hown this
    exact hk.getRt hown this
  · obtain ⟨h1, h2⟩ := stack_byte hpre (scratchRet_sub hpre hrsp hS ha).1
    rcases h.2.2.2.1 a ho with h | h
    · exact h1 h
    · revert h h2; cases m0.dmem.get? a <;> simp

/-- **A part of the slice is a callee's region**: `n` elements from `j`, off its stack (RSP `c` below the entry's,
`S' + c ≤ S`), none of the runtime's. -/
theorem RtNow.region (hpre : Pre At sz Le rt S L σ xs m0) (h : RtNow sz rt S σ xs m0 σc d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 c) (hS : S' + c ≤ S) {j n : Nat} (hj : j + n ≤ xs.length) :
    OffStack d S' (off (reg m0 .rdi) (sz * j)) (sz * n) ∧ (∀ i < sz * n, ¬σc.own (off (off (reg m0 .rdi) (sz * j)) i)) ∧
      GotApart (off (reg m0 .rdi) (sz * j)) (sz * n) := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hend := slice_end hpre.1.1
  have hoff := (slice_facts hpre.1.1).1
  unfold OffStack NoWrap Apart at hoff
  rw [rsp_sub hS0] at hoff
  have hjn : sz * (j + n) ≤ sz * xs.length := Nat.mul_le_mul_left sz hj
  rw [Nat.mul_add] at hjn
  have e : (off (reg m0 .rdi) (sz * j)).toNat = (reg m0 .rdi).toNat + sz * j := toNat_add_ofNat _ _ (by omega)
  have er : (rspOf d).toNat = (rspOf m0).toNat - c := by rw [hrsp, rsp_sub (by omega)]
  have hsub : ∀ i < sz * n, Sl sz xs m0 (off (off (reg m0 .rdi) (sz * j)) i) := fun i hi => by
    unfold Sl; rw [off, off, addr_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  refine ⟨⟨by unfold NoWrap; omega, by unfold Apart; rw [rsp_sub (by omega), er, e]; omega⟩,
    fun i hi => h.2.2.2.2.2.2.1 _ (hsub i hi), fun l hl i hi hr => (got_off hpre l hl i hi).2 ?_⟩
  obtain ⟨t, ht, he⟩ := inRange_elim' hr
  rw [he]
  have := hsub t ht
  rwa [off] at this

/-- **Across a callee** entered at the frame's base with `S' + F ≤ S` bytes of stack, whose `RtPost` writes `G`, a
part of the slice it leaves none of the runtime's. -/
theorem RtNow.call (hpre : Pre At sz Le rt S L σ xs m0) (hS : S' + F ≤ S) (h : RtNow sz rt S σ xs m0 σc d1)
    (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → Sl sz xs m0 a) (hpost : RtPost rt S' σc σc' G d1 d2) (hlive : σc'.live = σc.live)
    (hno : ∀ a, G a → ¬σc'.own a) : RtNow sz rt S σ xs m0 σc' d2 := by
  have unm : ∀ a, (d1.dmem.get? a).isNone → σ.own a ∨ (m0.dmem.get? a).isNone := fun a h1 => hk.isNoneRt h1
  refine ⟨hpost.2.1, hpost.2.2.1, (h.2.2.1.trans hpost.2.2.2.1).mono fun a ha => ?_, fun a ho => ?_,
    hpost.got, hlive.trans h.2.2.2.2.2.1, fun a ha ho => ?_,
    hpost.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.trans h.2.2.2.2.2.2.2.2⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact ha
    · rcases h.2.2.2.1 a ha with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr h'))
    · exact .inr (.inl (scratch_sub hpre hrsp (by omega) ha))
    · exact .inr (.inr (.inl (hG a ha)))
    · rcases unm a ha with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr h'))
  · rcases hpost.2.2.2.2.1 a ho with h' | h' | h'
    · exact h.2.2.2.1 a h'
    · exact unm a h'
    · exact absurd ho (hno a h')
  · rcases hpost.2.2.2.2.1 a ho with h' | h' | h'
    · exact h.2.2.2.2.2.2.1 a ha h'
    · have := hk.getRt (sl_byte hpre ha).1 (sl_byte hpre ha).2.1
      revert h' this; cases d1.dmem.get? a <;> simp
    · exact hno a h' ho

/-- **A slice byte outside `G` is kept by a callee** whose `RtPost` writes `G`. -/
theorem RtNow.keep (hpre : Pre At sz Le rt S L σ xs m0) (h : RtNow sz rt S σ xs m0 σc d1)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 c) (hS : S' + c ≤ S)
    (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem)
    {G : BitVec 64 → Prop} (hpost : RtPost rt S' σc σc' G d1 d2) {a : BitVec 64} (ha : Sl sz xs m0 a) (hG : ¬G a) :
    d2.dmem.get? a = d1.dmem.get? a :=
  hpost.2.2.2.1 a fun h' => by
    obtain ⟨h1, h2, h3⟩ := sl_byte hpre ha
    rcases h' with h' | h' | h' | h'
    · exact h.2.2.2.2.2.2.1 a ha h'
    · exact h3 (scratch_scratchRet' (scratch_sub hpre hrsp hS h'))
    · exact hG h'
    · have := hk.getRt h1 h2
      revert h' this; cases d1.dmem.get? a <;> simp

/-- **At a tail call**: the runtime now is `RtPost` from the entry. -/
theorem RtNow.post (h : RtNow sz rt S σ xs m0 σc d) (hsv : SavedOff (fun p => σ.own p ∨ False) m0 d) :
    RtPost rt S σ σc (Sl sz xs m0) m0 d :=
  ⟨hsv, h.1, h.2.1, h.2.2.1, fun a ho => (h.2.2.2.1 a ho).elim .inl fun h => .inr (.inl h), h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end

end

end ProverAsm.Bus.X64.Sort.Qs
