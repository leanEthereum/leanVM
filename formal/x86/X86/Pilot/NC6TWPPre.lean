module

public import X86.Pilot.NC6TWPView

/-!
# `New_call_6` under `write_pairs`' dispatch: the adapter's hypothesis and the task's precondition

`Adapt D X` is what `write_pairs`' abstract task semantics `X` must satisfy for `New_call_6`'s contract to give
`TWP.TaskSpec D X`: its stack is `New_call_6`'s, `eq` is among its inputs (not wrapping, at least the chunks' count
long), its inputs avoid the registry, and at every `pair_values` call the task can make for chunk `i` (`CallAt`: the
registers, `eq[i]` on the stack, the inputs' bytes as at `write_pairs`' entry, the call's frame mapped and apart from
the inputs and the chunk), `pair_values`' precondition holds and its result is `X.val m i` with rows `X.rows m i`.
`pre_of`: `New_call_6`'s precondition at every range's entry.
-/

namespace X86.Pilot.NC6TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.Cfg (lt64)
open X86.End (stackWin)
open X86.Pilot.TransposeProg (mapped_in)
open X86.Pilot.TWP (Ix fam DAt nC nT blk rowA rowN len outP B0 clW nums b0add)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **A `pair_values` call for chunk `i`**: RSP `r`, its frame `[r - 12224, r + 248)` (its stack, the return
address, `eq[i]`, the result) mapped, not wrapping, apart from the inputs and the chunk. -/
structure CallAt (X : Ix) (m : MachineData) (i : Nat) (c : MachineData) : Prop where
  sp : 12224 ≤ (rspOf c).toNat
  kMap : Mapped c.dmem (rspOf c - BitVec.ofNat 64 12224) 12472
  kNw : NoWrap (rspOf c - BitVec.ofNat 64 12224) 12472
  rdi : c.regs.get64 .rdi = rspOf c + BitVec.ofNat 64 184
  rsi : c.regs.get64 .rsi = reg m .rsi
  rdx : c.regs.get64 .rdx = reg m .rdx
  rcx : c.regs.get64 .rcx = BitVec.ofNat 64 i
  r8 : c.regs.get64 .r8 = rowA m i
  r9 : c.regs.get64 .r9 = BitVec.ofNat 64 (rL m i)
  e0 : word c.dmem (rspOf c + BitVec.ofNat 64 8) = word m.dmem (reg m .r9 + BitVec.ofNat 64 (16 * i))
  e1 : word c.dmem (rspOf c + BitVec.ofNat 64 16) = word m.dmem (reg m .r9 + BitVec.ofNat 64 (16 * i + 8))
  df : c.df = false
  rMap : Mapped c.dmem (rowA m i) (16 * rL m i)
  kRo : ∀ p, X.ro m p → ¬InRange (rspOf c - BitVec.ofNat 64 12224) 12472 p
  kOut : ∀ p, InRange (rowA m i) (16 * rL m i) p → ¬InRange (rspOf c - BitVec.ofNat 64 12224) 12472 p
  same : ∀ p, X.ro m p → c.dmem.get? p = m.dmem.get? p

/-- **What `X` must satisfy** for `New_call_6`'s contract to be `TWP.TaskSpec D X`. -/
structure Adapt (D : Nat) (X : Ix) : Prop where
  S : X.S = 12528
  eqNw : ∀ m, TWP.Pre D X m → NoWrap (reg m .r9) (16 * (TWP.eqN m).toNat)
  eqRo : ∀ m, TWP.Pre D X m → ∀ p, InRange (reg m .r9) (16 * (TWP.eqN m).toNat) p → X.ro m p
  reg : ∀ m, TWP.Pre D X m → ∀ p, X.ro m p → ¬InRange base size p
  eqLen : ∀ m, TWP.Pre D X m → nC m ≤ (TWP.eqN m).toNat
  pv : ∀ m, TWP.Pre D X m → ∀ i < nC m, ∀ c, CallAt X m i c → PairValuesModel.Pre c ∧
    ∀ r, PairValuesModel.Post c r →
      (∀ j < 8, word r.dmem (rspOf c + BitVec.ofNat 64 (184 + 8 * j)) = X.val m i j) ∧ X.rows m i r.dmem

/-- `New_call_6`'s pair semantics from `X`. -/
def pvOf (X : Ix) (m : MachineData) : NC6Model.PV := ⟨X.val m, X.rows m⟩

section
variable {D : Nat} {X : Ix} {m md m1 : MachineData} {q : BitVec 64} {s e : Nat}

omit [AllocModel] [XHostV] in
theorem rL_rowN (m : MachineData) (i : Nat) : rowN m i (i + 1) = 16 * rL m i := by
  unfold rowN rL
  omega

/-- Chunk `i` of a block of the range lies in the range's chunks. -/
theorem chunk_in (h : TWP.Pre D X m) {i : Nat} (h1 : blk m s ≤ i) (h2 : i < blk m e) {p : BitVec 64}
    (hp : InRange (rowA m i) (16 * rL m i) p) : InRange (rowA m (blk m s)) (rowN m (blk m s) (blk m e)) p := by
  have ho := (nums h).oN
  rw [← rL_rowN, TWP.rows_iff ho] at hp
  rw [TWP.rows_iff ho]
  have : 3200 * (i + 1) ≤ 3200 * blk m e := Nat.mul_le_mul_left _ h2
  omega

/-- An input's byte at the range's entry, as at `write_pairs`' entry. -/
theorem ro_agree (hA : Adapt D X) (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1)
    {p : BitVec 64} (hp : X.ro m p) : m1.dmem.get? p = m.dmem.get? p := by
  refine (hi.shared p (.inl (.inr hp))).trans (hD.same p fun hf => ?_)
  obtain ⟨h1, h2, -⟩ := h.ro p hp
  rcases hf with hf | hf | hf
  · apply h2
    have hw := h.wNw
    rw [inRange_iff hw]
    rw [inRange_iff (by unfold NoWrap at hw; omega)] at hf
    omega
  · exact hA.reg m h p hp hf
  · rw [hf] at h1
    exact absurd h1 (by decide)

/-- A byte of the range's chunks at the range's entry, as at `write_pairs`' entry. -/
theorem out_agree (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1) {p : BitVec 64}
    (hp : InRange (rowA m (blk m s)) (rowN m (blk m s) (blk m e)) p) : m1.dmem.get? p = m.dmem.get? p := by
  have ho := TWP.rows_out (nums h).oN hp
  refine (hi.shared p (.inr (.inr hp))).trans (hD.same p fun hf => ?_)
  rcases hf with hf | hf | hf
  · exact NC6Model.out_of_apart h.oK h.oNw h.wNw ho (by
      have hw := h.wNw
      rw [inRange_iff hw]
      rw [inRange_iff (by unfold NoWrap at hw; omega)] at hf
      omega)
  · exact NC6Model.out_of_apart h.oG h.oNw base_nw ho hf
  · have := mapped_in h.oMap ho
    rw [hf] at this
    exact absurd this (by decide)

/-- The task's stack is the family's window. -/
theorem win (hA : Adapt D X) {p : BitVec 64} (hk : InRange (NC6Model.K m1) 12536 p) :
    InRange (stackWin (fam X m q).S m1) ((fam X m q).S + 8) p := by
  show InRange (stackWin X.S m1) (X.S + 8) p
  rw [hA.S]
  exact hk

end

end

end X86.Pilot.NC6TWP
