module

public import ProverAsm.Bus.X64.Balance.Forms.Facts

/-!
# `prove_balance`'s forms: what the cuts' regions are

Each byte of a cut's region is the frame's (region 0), a byte of the entry's data memory that is none of the
runtime's and off the stack (`EntryByte`: the result, the GOT slots, the spans), or a byte of one of the blocks
this part allocated. `entry_res`, `entry_got`, `entry_spans` give the entry's bytes; `spans_inputs` that the spans'
96 bytes are inputs (`BalancePre` gives the spans' words only in bytes the inputs cover). An entry byte is no
block's (`entry_not_blk`) and none of the runtime's at any later state (`EntryByte.not_own`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Model.Bus.Balance (tableSpans)

@[expose] public section

/-- A byte of the entry's data memory, none of the runtime's, off the stack and its return address. -/
def EntryByte (σ0 : RtState) (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (m0.dmem.get? p).isSome ∧ ¬σ0.own p ∧ ¬scratchRet m0 S p

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- An entry byte is none of the runtime's at a later state. -/
theorem EntryByte.not_own {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {p : BitVec 64}
    (h : EntryByte σ0 S m0 p) : ¬σ.own p :=
  entry_not_own hrt h.1 h.2.1

omit [Kraken.Labels] in
/-- Bytes of a range apart from the stack and its return address are off it. -/
theorem not_scratchRet {b : BitVec 64} {n : Nat} (hS0 : S ≤ (rspOf m0).toNat)
    (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) (hnw : NoWrap b n)
    (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) {i : Nat} (hi : i < n) :
    ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := fun hs => by
  unfold scratchRet at hs
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by omega)] at hs
  rw [toNat_sub_ofNat hS0] at hap
  omega

/-- **The result's bytes** are the entry's. -/
theorem entry_res (h : BalancePre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < 120) :
    EntryByte σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, hrt, hmap, -, -, hreg⟩ := pre_frame h
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := res_facts hreg
  exact ⟨hmap i hi, hown i hi, not_scratchRet hrt.1.1 hrt.1.2.1 hnw hap hi⟩

/-- **A GOT slot's bytes** are the entry's. -/
theorem entry_got (h : BalancePre rt S σ0 T pool wp cell sc a m0) {l : Label} (hl : l ∈ gotSyms) {i : Nat}
    (hi : i < 8) : EntryByte σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hown⟩ := pre_got h
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
  exact ⟨hgot.mapped hl i hi, hown l hl i hi, not_scratchRet (pre_rt h).1.1 (pre_rt h).1.2.1 hnw hap hi⟩

/-- The spans' address, stack argument 7. -/
abbrev spansAt (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (stackArg m0 7)

/-- **The spans' bytes are inputs**: `BalancePre` gives their words in every memory that agrees on the inputs, so
a byte outside them could be dropped. -/
theorem spans_inputs (h : BalancePre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < 96) :
    a.inputs (spansAt m0 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcl, -⟩ := h
  refine Classical.byContradiction fun hn => ?_
  let q := spansAt m0 + BitVec.ofNat 64 i
  have hagree : ∀ p, a.inputs p → (m0.dmem.erase q).get? p = m0.dmem.get? p := fun p hp => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl
  have hpairs := (hcl _ hagree).2.2.2.2.2.2.2.2.2.2.2
  have ht : i / 16 < tableSpans.length := by
    have : tableSpans.length = 6 := by decide
    omega
  obtain ⟨h1, h2⟩ := hpairs.2 (i / 16) ht
  have key : ∀ {x : Nat}, UsizeAt (m0.dmem.erase q) (off (spansAt m0) (16 * (i / 16) + 8 * (i % 16 / 8))) x →
      False := fun {x} hx => by
    have hb := bytes_of_usizeAt hx (i % 8) (by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * (i / 16) + 8 * (i % 16 / 8) + i % 8 = i by omega, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at hb
    cases hb
  by_cases hh : i % 16 < 8
  · exact key (x := tableSpans[i / 16].1) (by rwa [show i % 16 / 8 = 0 by omega, Nat.mul_zero, Nat.add_zero])
  · exact key (x := tableSpans[i / 16].2) (by rwa [show i % 16 / 8 = 1 by omega, Nat.mul_one])

/-- **The spans' 96 bytes do not wrap.** -/
theorem spans_nowrap (h : BalancePre rt S σ0 T pool wp cell sc a m0) : NoWrap (spansAt m0) 96 :=
  h.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A stack argument's ghost** (`23 + k`, the start's) is the argument `k + 1`'s word. -/
theorem args_ofNat (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} (hg : ArgsG g m0) {k : Nat}
    (hk : k < 8) : g (23 + k) = BitVec.ofNat 64 (stackArg m0 (k + 1)) := by
  rw [hg k hk, ← arg_toNat (pre_frame h).2.2.2.2.1 hk]
  exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm

/-- **An input byte**: none of the runtime's, off the entry's stack, data memory at the entry. -/
theorem input_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬σ0.own p ∧ ¬scratchRet m0 S p ∧ (m0.dmem.get? p).isSome := by
  obtain ⟨-, hno, -, -, hsc, hmp⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp
  exact ⟨hno, hsc, hmp⟩

/-- **The spans' bytes** are the entry's. -/
theorem entry_spans (h : BalancePre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < 96) :
    EntryByte σ0 S m0 (spansAt m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hown, hsc, hmap⟩ := input_facts h (spans_inputs h hi)
  exact ⟨hmap, hown, hsc⟩

end

section
variable {σ0 : RtState} {S : Nat} {m0 : MachineData}

/-- **An entry byte is no block's**: a block's bytes were the runtime's or not data memory at the entry. -/
theorem entry_not_blk {σ : RtState} {d : MachineData} {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ d b n)
    {i : Nat} (hi : i < n) (h : EntryByte σ0 S m0 (b + BitVec.ofNat 64 i)) : False := by
  rcases (hb.2.2 i hi).1 with ho | hu
  · exact h.2.1 ho
  · have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

end

end

end ProverAsm.Bus.X64.Balance.Forms
