module

public import ProverAsm.Bus.X64.Balance.Forms.Reg

/-!
# `prove_balance`'s forms: the state's facts along a step

`StateOk` holds across a leaf that writes `LimOk` ranges (`StateOk.leaf`), a call of the allocator that hands out
a block or fails (`StateOk.alloc`), and `memset` of a range within a block (`StateOk.memset`). Each keeps the bytes
of the blocks it does not write.
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts} {σ : RtState} {L : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64}

/-- A callee's scratch byte is `Below` the pushes and on the entry's stack. -/
theorem scratch_byte (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (hp : scratch d Sr p) :
    Below S m0 p ∧ scratchRet m0 S p := by
  obtain ⟨hs, hlt⟩ := scratch_below h hSr hd hp
  obtain ⟨hS0, -⟩ := stack_facts h
  refine ⟨?_, hs⟩
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  unfold scratchRet at hs
  unfold Below
  rw [inRange_iff (by rw [hlo]; have := (pre_rt h).1.2.1; omega), hlo] at hs ⊢
  omega

/-- An input byte: data memory at the entry, none of the runtime's then, off the entry's stack. -/
theorem input_byte (h : BalancePre rt S σ0 T pool wp cell sc a m0) {p : BitVec 64} (hp : a.inputs p) :
    (m0.dmem.get? p).isSome ∧ ¬σ0.own p ∧ ¬scratchRet m0 S p := by
  obtain ⟨-, hno, -, hsc, hmp⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp
  exact ⟨hmp, hno, hsc⟩

/-- **The state's facts across a leaf** that writes `LimOk` ranges; the blocks' bytes outside them kept. -/
theorem StateOk.leaf [Host] {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {E : List Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hA : At2 k m0 fsz (Out σ0 S m0) H A P g st)
    (hreg : RegOk σ0 S m0 A E g L) (hs : StateOk rt S σ0 m0 a X σ L g st.data)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk A E lim = true) {g' : Nat → BitVec 64}
    (hg : ∀ j, XGhost j → g' j = g j) : StateOk rt S σ0 m0 a X σ L g' st'.data := by
  obtain ⟨hrt, hk0, hsn, hB, hin⟩ := hs
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨leaf_rt h hS hA hreg hrt hB hm hw hl, hk0.trans hk,
    hsn.step hg (fun b hb => hb) hk (fun p hp => .inl hp) (fun p hp => ?_) (fun p hp => .inl hp),
    hB.step (fun b hb => hb) hk fun x hx i hi => ((hB.2 x hx).2.1.2.2 i hi).2,
    leaf_inputs h hS hA hreg hB hin hm hw hl⟩
  by_cases hp' : InLim (A.envAt k g st.data) lim p
  · rcases lim_byte h hS hreg hl hp' with ⟨hb, -⟩ | hb
    · exact .inr (.inr (.inl hb))
    · exact .inr (.inr (.inr hb))
  · exact absurd (hso p hp') hp

/-- **The state's facts across an allocation**, entered at the frame's base with `Sr` bytes of stack, that hands
out the block of `n` bytes at `p` or fails (`p = 0`); the old blocks' bytes kept. -/
theorem StateOk.alloc (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hs : StateOk rt S σ0 m0 a X σ L g d1) {σ1 : RtState}
    (hpost : RtPost rt Sr σ σ1 (fun _ ↦ False) d1 d2) {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hal : (p = 0 ∧ σ1.live = σ.live) ∨
      (p ≠ 0 ∧ Handed Sr σ σ1 (fun _ ↦ False) d1 d2 p n ∧ σ1.live = (p, n) :: σ.live))
    {g' : Nat → BitVec 64} (hg : ∀ j, XGhost j → g' j = g j) :
    StateOk rt S σ0 m0 a X σ1 (got p n ++ L) g' d2 ∧ ∀ q, InBlk L q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hsn, hB, hin⟩ := hs
  have hfr := hpost.2.2.2.1
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hkl : KeepsLive σ σ1 := fun b hb => by
    rcases hal with ⟨-, he⟩ | ⟨-, -, he⟩ <;> rw [he]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  have hown1 : ∀ q, σ1.own q → σ.own q ∨ d1.dmem.get? q = none := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact h.elim
  -- a byte the call may change: the runtime's, its scratch stack, or not data memory
  have hblk : ∀ q, InBlk L q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => hfr q fun hc => by
    obtain ⟨hsrc, hno, hmq⟩ := blk_byte hB hq
    rcases hc with hc | hc | hc | hc
    · exact hno hc
    · obtain ⟨-, hs⟩ := scratch_byte h hSr hd hc
      exact not_src (stack_entry h hs).1 (stack_entry h hs).2 hsrc
    · exact hc
    · rw [Option.isNone_iff_eq_none.mp hc] at hmq; cases hmq
  have hB1 : Blocks σ0 m0 σ1 d2 L := hB.step hkl hk fun x hx i hi ho => by
    have hq := inBlk_of hx (hB.2 x hx).2.1.2.1 hi
    obtain ⟨-, hno, hmq⟩ := blk_byte hB hq
    rcases hown1 _ ho with h | h
    · exact hno h
    · rw [h] at hmq; cases hmq
  refine ⟨⟨⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun q hq => ?_⟩, hk0.trans hk, ?_, ?_, ?_⟩, hblk⟩
  · rcases hown1 q hq with h | h
    · exact hrt.2.2 q h
    · exact .inr (unm_of_kept hk0 (by rw [h]; rfl))
  · refine hsn.step hg hkl hk hown1 (fun q hq => ?_) fun q hq => ?_
    · by_cases hc : σ.own q ∨ scratch d1 Sr q ∨ False ∨ (d1.dmem.get? q).isNone
      · rcases hc with hc | hc | hc | hc
        · exact .inl hc
        · exact .inr (.inr (.inl (scratch_byte h hSr hd hc).1))
        · exact hc.elim
        · exact .inr (.inl (Option.isNone_iff_eq_none.mp hc))
      · exact absurd (hfr q hc) hq
    · obtain ⟨x, hx, h1, h2⟩ := hq
      unfold got at hx
      split at hx
      · exact .inl ⟨x, hx, h1, h2⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hal with ⟨hp0, -⟩ | ⟨-, hH, -⟩
          · contradiction
          · obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
            rcases (hH.2.2 i hi).1 with h | h | h
            · exact .inr (.inl h)
            · exact .inr (.inr (Option.isNone_iff_eq_none.mp h))
            · exact h.elim
        · exact .inl ⟨x, hx, h1, h2⟩
  · unfold got
    split
    · exact hB1
    · rename_i hp0
      rcases hal with ⟨hp0', -⟩ | ⟨-, hH, hlv⟩
      · exact absurd hp0' hp0
      · refine hB.cons hn (fun i hi => ?_) ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
          (by rw [hlv]; exact List.mem_cons_self) hB1
        · rcases (hH.2.2 i hi).1 with h | h | h
          · exact .inl h
          · exact .inr h
          · exact h.elim
        · rcases (hH.2.2 i hi).1 with h | h | h
          · exact hrt.2.2 _ h
          · exact .inr (unm_of_kept hk0 h)
          · exact h.elim
  · intro q hq
    obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · exact hc
    · have := hk0 q hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this

/-- **The state's facts across `memset`** of `n` bytes at `p`, within the blocks, entered at the frame's base with
`Sr` bytes of stack: the range holds the value; the blocks' other bytes kept. -/
theorem StateOk.memset (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hs : StateOk rt S σ0 m0 a X σ L g d1)
    (hpost : UpToScratch Sr MemsetPost d1 d2) (hnw : NoWrap (reg d1 .rdi) (reg d1 .rdx).toNat) (hin : ∀ q, InRange (reg d1 .rdi) (reg d1 .rdx).toNat q → InBlk L q)
    {g' : Nat → BitVec 64} (hg : ∀ j, XGhost j → g' j = g j) :
    StateOk rt S σ0 m0 a X σ L g' d2 ∧
      BytesAt d2.dmem (reg d1 .rdi) (List.replicate (reg d1 .rdx).toNat (UInt8.ofNat (reg d1 .rsi).toNat)) ∧
      ∀ q, InBlk L q → ¬InRange (reg d1 .rdi) (reg d1 .rdx).toNat q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hsn, hB, hinp⟩ := hs
  obtain ⟨⟨dm, ⟨-, hby, hso, -⟩, hsc⟩, hk⟩ := hpost
  have hfr : SameOutside d1.dmem d2.dmem (fun q => InRange (reg d1 .rdi) (reg d1 .rdx).toNat q ∨ scratch d1 Sr q) :=
    fun q hq => (hsc q fun h => hq (.inr h)).trans (hso q fun h => hq (.inl h))
  have hnsc : ∀ q, InBlk L q → ¬scratch d1 Sr q := fun q hq hc => by
    obtain ⟨-, hs⟩ := scratch_byte h hSr hd hc
    exact not_src (stack_entry h hs).1 (stack_entry h hs).2 (blk_byte hB hq).1
  have hpre := pre_rt h
  refine ⟨⟨hrt.frame hfr hk (fun q hq => ?_) fun l hl i hi hq => ?_, hk0.trans hk,
    hsn.step hg (fun b hb => hb) hk (fun q hq => .inl hq) (fun q hq => ?_) (fun q hq => .inl hq),
    hB.step (fun b hb => hb) hk fun x hx i hi => ((hB.2 x hx).2.1.2.2 i hi).2, fun q hq => ?_⟩,
    fun i hi => ?_, fun q hq hr => hfr q fun hc => hc.elim hr (hnsc q hq)⟩
  · rcases hq with hq | hq
    · exact (blk_byte hB (hin q hq)).2.1
    · obtain ⟨-, hs⟩ := scratch_byte h hSr hd hq
      exact entry_not_own hrt (stack_entry h hs).1 (stack_entry h hs).2
  · obtain ⟨hw8, -, hno⟩ := hpre.2.2.2.2.1.1 l hl
    have hm8 : (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := by rw [WordAt.get? hw8 hi]; rfl
    rcases hq with hq | hq
    · exact not_src hm8 (hno i hi) (blk_byte hB (hin _ hq)).1
    · exact hpre.2.2.2.2.2 l hl i hi (scratch_byte h hSr hd hq).2
  · by_cases hc : InRange (reg d1 .rdi) (reg d1 .rdx).toNat q ∨ scratch d1 Sr q
    · rcases hc with hc | hc
      · exact .inr (.inr (.inr (hin q hc)))
      · exact .inr (.inr (.inl (scratch_byte h hSr hd hc).1))
    · exact absurd (hfr q hc) hq
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hinp q hq)
    rcases hc with hc | hc
    · exact not_src hmq hnq (blk_byte hB (hin q hc)).1
    · exact hsq (scratch_byte h hSr hd hc).2
  · have hi' : i < (reg d1 .rdx).toNat := by simpa using hi
    rw [hsc _ fun hc => ?_]
    · exact hby i hi
    · refine hnsc _ (hin _ ?_) hc
      unfold NoWrap at hnw
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega

end

end

end ProverAsm.Bus.X64.Balance.Forms
