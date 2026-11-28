/-
  Rv64mc.Proof.Layout.PlacementNextB

  `GenericShunt::next` over `build_layout`'s placements never aborts where the vector `offsets` has more than four
  elements and more than the enumeration's count, unless the slice is exhausted (`RoomB`): both bounds checks
  (`offsets[QKECCAK]`, `QKECCAK = 4`, and `offsets[column]`) then pass. It allocates nothing. Beside `PlacementNextT`'s
  post it gives the count's increment on every read (`PostB`), which a caller's loop needs to keep `RoomB`. The proof
  is `PlacementNextT.total`'s.

  ## Main definitions

  * `RoomB`, `PreB`, `PostB`, `SpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.PlacementNextT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Layout.PlacementNextB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Keccak.TryFromFnT (SliceT elem_ok)
open Rv64mc.Proof.Layout.PlacementNextT (PreT PostT OutT IterT StackObj elem4_ok cur_ok)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next (Link tmpl)

/-- The length of `offsets`, the vector whose header the closure's environment at the shunt `it` points to. -/
def offsetsLen (m : MachineState) (it : Word) : Nat :=
  (m.getMem (m.getMem (m.getMem (it + 24#64)) + 16#64)).toNat

/-- **Room for the next placement**: the slice exhausted, or `offsets` longer than four and than the count; the
    slice (when not exhausted) allocated before the entry or on the stack. -/
def RoomB (env : Env) (m : MachineState) (it : Word) : Prop :=
  m.getMem it = m.getMem (it + 8#64) ∨
    (4 < offsetsLen m it ∧ (m.getMem (it + 16#64)).toNat < offsetsLen m it ∧
      Placed env m (m.getMem it) ((m.getMem (it + 8#64)).toNat - (m.getMem it).toNat))

/-- The precondition with no abort: `PreT`, `RoomB`, and the result's slot and the residual apart from the count. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ RoomB env m (regs .x11) ∧ (regs .x11).toNat + 24 ≤ (regs .x10).toNat ∧
    ((m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x11).toNat + 16 ∨
      (regs .x11).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat)

/-- `PostT`, and on a read the count one higher. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    (m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) →
      m'.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) + 1#64)

/-- **`GenericShunt::next` over `build_layout`'s placements with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) OutT

-- The new goals (the count, the bounds checks refuted) exceed the default heartbeats.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **`GenericShunt::next` over `build_layout`'s placements with no abort**, with 48 bytes of stack beyond its
    callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ needO needP : Nat} (hnQ : 48 + needQ ≤ need) (hnO : 48 + needO ≤ need) (hnP : 48 + needP ≤ need)
    (hqs : QkeccakSlotT.specT env p L.qkeccakSlot.idx needQ)
    (hio : IsOutputLaneT.specT env p L.isOutputLane.idx needO)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : SpecB env p i need := by
  rv_autoT hp with [hL] using [hqs, hio, hpb]
  all_goals try (
    show False
    rcases hpre_31 with h0 | ⟨h4, hlt, -⟩
    · exact hc_1 h0
    · unfold offsetsLen at h4 hlt
      have hle := BitVec.le_def.1 hc
      try simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hle
      omega)
  all_goals
    have hsl : SliceT env (m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 8#64))
        (m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64)).toNat := by
      have hb := hpre_24
      have hl := hpre_26
      simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at hb
      rw [Runtime.ReserveT.vecLen_eq, Runtime.ReserveT.vecCap_eq] at hl
      exact SliceT.of_buf hb hpre_5 hl
  all_goals try first
    | exact Or.inl rfl
    | exact Or.inr ⟨Nat.lt_of_le_of_ne hpre_13 fun h =>
        ‹¬ m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64)› (BitVec.eq_of_toNat_eq h), rfl⟩
    | exact fun h => absurd ‹m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64)› h
  · exact (cur_ok hpre_35 hpre_13 hpre_14 hpre_15 hc).1
  · exact (cur_ok hpre_35 hpre_13 hpre_14 hpre_15 hc).2
  all_goals try
    have hj : m.getMem (regs .x11 + 16#64) <
        m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64) := ‹_›
  · exact (elem_ok hpre_35 hsl (BitVec.lt_def.1 hj)).1.1
  · exact (elem_ok hpre_35 hsl (BitVec.lt_def.1 hj)).1.2
  · exact (elem_ok hpre_35 hsl (BitVec.lt_def.1 hj)).2.1
  · exact (elem_ok hpre_35 hsl (BitVec.lt_def.1 hj)).2.2
  all_goals
    have h4 : 4 < (m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64)).toNat := by
      simpa using BitVec.lt_def.1 ‹(4#64 : Word) < m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64)›
  · exact (elem4_ok hpre_35 hsl h4).1.1
  · exact (elem4_ok hpre_35 hsl h4).1.2
  · exact (elem4_ok hpre_35 hsl h4).2.1
  · exact (elem4_ok hpre_35 hsl h4).2.2

/-- `PreB` at the heap end `hE = NEXT`: the slice `Placed` by `RoomB` unless empty, `offsets`' header on the stack. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + 0 = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨h1, h2, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15⟩, hr, hx⟩,
    -⟩, -⟩ := h
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have i6' : m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) ∨
      (InWin (env.lowerHeap hE) (m.getMem (regs .x11))
          ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) ∧
        (m.getMem (regs .x11)).toNat % 8 = 0) := by
    rcases hr with h0 | ⟨-, -, hp⟩
    · exact .inl h0
    · rcases i6 with h0 | ⟨hw, hal⟩
      · exact .inl h0
      · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hge, hal⟩
  have hv : env.stackLimit.toNat ≤ (m.getMem (m.getMem (regs .x11 + 24#64))).toNat := by rw [ht] at i10; omega
  exact ⟨⟨h1, h2, i1, i2, i3, i4, i5, i6', i7, i8, i9, i10, i11, Runtime.WinB.VecT.lower i12 (.inr hv) hn hge, i13, i14,
    i15⟩, hr, hx⟩

/-- **`next` keeps `NEXT`** (`HoldsT.within`, budget `0`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) OutT :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => 0) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.PlacementNextB

/-- info: 'Rv64mc.Proof.Layout.PlacementNextB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.PlacementNextB.total
