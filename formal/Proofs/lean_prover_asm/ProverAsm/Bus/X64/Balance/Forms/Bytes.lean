module

public import ProverAsm.Bus.X64.Balance.Forms.Regions

/-!
# `prove_balance`'s forms: whose a byte is

A byte of a cut's region is the frame's, the entry's (`EntryByte`) or a block's of this part (`RegOk`). A block's
byte was the runtime's or not data memory at the entry and is not the runtime's now (`blk_byte`); a byte of the
entry's stack is data memory then and none of the runtime's (`stack_entry`), so it is no block's. The ranges a leaf
writes (`LimOk`: the frame below the pushes, or regions within blocks) are `Below` the pushes or a block's
(`lim_byte`): the runtime's state holds across the leaf (`leaf_rt`) and the inputs are kept (`leaf_inputs`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- **A cut's regions**: region 0 the frame; the regions `E` the entry's bytes; the others within blocks of `L`. -/
def RegOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (A : Cut2) (E : List Nat) (g : Nat → BitVec 64)
    (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ r b n, (A.regions g)[r]? = some (b, n) →
    (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 fsz ∧ n = fsz + 72) ∨
    (r ≠ 0 ∧ r ∈ E ∧ ∀ i < n, EntryByte σ0 S m0 (b + BitVec.ofNat 64 i)) ∨
    (r ≠ 0 ∧ r ∉ E ∧ ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2)

/-- The ranges a leaf of a walk from `A` writes: the frame below the pushes, or regions not `E`'s, each within its
region. -/
def LimOk (A : Cut2) (E : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => ((q.1 == 0 && decide (q.2.2 ≤ 2416)) || (q.1 != 0 && !E.contains q.1)) &&
    decide (q.2.2 ≤ sizeAt A.toCut q.1)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A byte of the entry's stack** is data memory then and none of the runtime's. -/
theorem stack_entry (h : BalancePre rt S σ0 T pool wp cell sc a m0) {p : BitVec 64} (hs : scratchRet m0 S p) :
    (m0.dmem.get? p).isSome ∧ ¬σ0.own p := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have hpre := pre_rt h
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, hpre.2.2.2.1 p hs⟩
  have hs' := hs
  unfold scratchRet at hs'
  rw [inRange_iff (by have := hpre.1.2.1; omega), hlo] at hs'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := p) (n := S + 8)
    (by rw [hlo]; omega) (by rw [hlo]; omega)
  exact hpre.1.2.2 i hi

omit [Kraken.Labels] in
/-- A byte of the entry's data memory, none of the runtime's then, is not where the blocks come from. -/
theorem not_src {p : BitVec 64} (hm : (m0.dmem.get? p).isSome) (hn : ¬σ0.own p) : ¬(σ0.own p ∨ Unm m0 p) :=
  fun h => h.elim hn fun hu => by unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm

end

section
variable {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}

/-- **A block's byte**: the runtime's or not data memory at the entry, none of the runtime's now, data memory. -/
theorem blk_byte (hB : Blocks σ0 m0 σ d L) {p : BitVec 64} (hp : InBlk L p) :
    (σ0.own p ∨ Unm m0 p) ∧ ¬σ.own p ∧ (d.dmem.get? p).isSome := by
  obtain ⟨x, hx, h1, h2⟩ := hp
  obtain ⟨-, hnb, -⟩ := hB.2 x hx
  obtain ⟨j, hj, rfl⟩ := addr_of_range h1 h2
  exact ⟨(hnb.2.2 j hj).1, (hnb.2.2 j hj).2, hnb.1 j hj⟩

/-- **A block of `L` is apart from bytes** that were data memory at the entry and none of the runtime's then. -/
theorem blk_apart (hB : Blocks σ0 m0 σ d L) {x : BitVec 64 × Nat}
    (hx : x ∈ L) {q : BitVec 64} {n : Nat} (hn : 0 < n)
    (hq : ∀ j < n, (m0.dmem.get? (q + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (q + BitVec.ofNat 64 j)) :
    Apart x.1 x.2 q n := by
  obtain ⟨hxn, ⟨-, -, hsx⟩, -⟩ := hB.2 x hx
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨p, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hxn hn hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have := (hsx i hi).1
  rw [hj'] at this
  exact not_src (hq j hj).1 (hq j hj).2 this

/-- A byte of a block's range, as `InBlk`. -/
theorem inBlk_of {x : BitVec 64 × Nat} (hx : x ∈ L) (hnw : NoWrap x.1 x.2) {i : Nat} (hi : i < x.2) :
    InBlk L (x.1 + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  exact ⟨x, hx, by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {σ : RtState} {d : MachineData}
  {L : List (BitVec 64 × Nat)} {A : Cut2} {E : List Nat} {g : Nat → BitVec 64}

/-- **A region's byte is none of the runtime's**, and off the entry's stack unless the frame's. -/
theorem RegOk.bytes (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hreg : RegOk σ0 S m0 A E g L)
    (hrt : RtAt rt σ0 m0 σ d) (hB : Blocks σ0 m0 σ d L) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (A.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
  rcases hreg r b n hr with ⟨rfl, rfl, rfl⟩ | ⟨-, -, he⟩ | ⟨-, -, x, hx, h1, h2⟩
  · obtain ⟨hm, hn, -⟩ := frame_entry h hS hi
    exact ⟨entry_not_own hrt hm hn, .inl rfl⟩
  · exact ⟨(he i hi).not_own hrt, .inr (he i hi).2.2⟩
  · have hnw := (hB.2 x hx).2.1.2.1
    unfold NoWrap at hnw
    have hp : InBlk L (b + BitVec.ofNat 64 i) :=
      ⟨x, hx, by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    obtain ⟨hsrc, hno, -⟩ := blk_byte hB hp
    exact ⟨hno, .inr fun hs => not_src (stack_entry h hs).1 (stack_entry h hs).2 hsrc⟩

/-- **A byte a leaf writes** is `Below` the pushes and on the entry's stack, or a block's. -/
theorem lim_byte [Host] (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hreg : RegOk σ0 S m0 A E g L)
    {lim : List (Nat × Nat × Nat)} (hl : LimOk A E lim = true) {k : Nat} {p : BitVec 64}
    (hp : InLim (A.envAt k g d) lim p) : (Below S m0 p ∧ scratchRet m0 S p) ∨ InBlk L p := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  have hql := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hql
  obtain ⟨hk, hsz⟩ := hql
  rw [sizeAt_of hb'] at hsz
  have hfz : fsz = 2464 := rfl
  rcases hreg q.1 b sz hb' with ⟨h0, rfl, rfl⟩ | ⟨h0, hE, -⟩ | ⟨-, -, x, hx, hx1, hx2⟩
  · have hq2 : q.2.2 ≤ 2416 := by
      rcases hk with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h0 h
    have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
    rw [toNat_sub_ofNat (by omega)] at h1 h2
    refine .inl ⟨?_, ?_⟩
    · unfold Below
      rw [inRange_iff (by rw [hlo]; omega), hlo]
      omega
    · unfold scratchRet
      rw [inRange_iff (by rw [hlo]; omega), hlo]
      omega
  · rcases hk with ⟨h0', -⟩ | ⟨-, hn⟩
    · exact absurd h0' h0
    · exact absurd hE hn
  · exact .inr ⟨x, hx, by omega, by omega⟩

/-- **The runtime's state across a leaf** that writes `LimOk` ranges. -/
theorem leaf_rt [Host] {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    (hreg : RegOk σ0 S m0 A E g L) (hrt : RtAt rt σ0 m0 σ st.data) (hB : Blocks σ0 m0 σ st.data L)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk A E lim = true) : RtAt rt σ0 m0 σ st'.data := by
  have hpre := pre_rt h
  refine hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun p hp => ?_) fun l hls i hi hp => ?_
  · rcases lim_byte h hS hreg hl hp with ⟨-, hs⟩ | hb
    · exact entry_not_own hrt (stack_entry h hs).1 (stack_entry h hs).2
    · exact (blk_byte hB hb).2.1
  · obtain ⟨hw8, -, hno⟩ := hpre.2.2.2.2.1.1 l hls
    rcases lim_byte h hS hreg hl hp with ⟨-, hs⟩ | hb
    · exact hpre.2.2.2.2.2 l hls i hi hs
    · have hm8 : (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := by
        rw [WordAt.get? hw8 hi]; rfl
      exact not_src hm8 (hno i hi) (blk_byte hB hb).1

/-- **The inputs across a leaf** that writes `LimOk` ranges. -/
theorem leaf_inputs [Host] {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    (hreg : RegOk σ0 S m0 A E g L) (hB : Blocks σ0 m0 σ st.data L)
    (hin : InputsKept a m0 st.data.dmem)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk A E lim = true) : InputsKept a m0 st'.data.dmem := by
  intro p hp
  obtain ⟨hno, hsc, hmp⟩ := input_facts h hp
  refine (hm.sameOutside_within hA.wf hw p fun hl' => ?_).trans (hin p hp)
  rcases lim_byte h hS hreg hl hl' with ⟨-, hs⟩ | hb
  · exact hsc hs
  · exact not_src hmp hno (blk_byte hB hb).1

end

end

end ProverAsm.Bus.X64.Balance.Forms
