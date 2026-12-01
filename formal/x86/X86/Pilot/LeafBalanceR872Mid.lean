module

public import X86.Pilot.LeafBalanceR872Call

/-!
# `prove_balance`: `SplitEq::new`'s two calls, the points between

`M891` (back from `eq_table(&point[j + 1..][..lo])`, `lo = min(rest, 10)`) and `M898` (back from the second,
`eq_table(&point[j + 1 + lo..])`): `RC`, the registers the next walk reads, `j` and `chi`'s pointer at 16 and 56, the
spare buffers, `SplitEq`'s halves so far and their blocks owned. `esAt_drop`, `esAt_take`: a slice of a vector's
values.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt eAt vecE)

@[expose] public section

/-- Values from element `a` on. -/
theorem esAt_drop (d : DataMem) (p : BitVec 64) (a n : Nat) :
    esAt d (p + BitVec.ofNat 64 (16 * a)) n = (esAt d p (a + n)).drop a := by
  unfold esAt
  rw [LeafBalanceEqTab.drop_map_range (by omega), Nat.add_sub_cancel_left]
  refine List.map_congr_left fun i _ => ?_
  have e1 : p + BitVec.ofNat 64 (16 * a) + BitVec.ofNat 64 (16 * i + 8) = p + BitVec.ofNat 64 (16 * (i + a) + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have e2 : p + BitVec.ofNat 64 (16 * a) + BitVec.ofNat 64 (16 * i) = p + BitVec.ofNat 64 (16 * (i + a)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  simp only [eAt, e1, e2]

theorem esAt_take (d : DataMem) (p : BitVec 64) {n k : Nat} (h : k ≤ n) : esAt d p k = (esAt d p n).take k := by
  unfold esAt
  rw [LeafBalanceEqTab.take_map_range h]

/-- `SplitEq`'s low half's coordinates: from `point[j + 1]`, `lo` of them. -/
theorem lo_args (d : DataMem) (p : BitVec 64) {point : List V} (hp : esAt d p point.length = point) {j : Nat}
    (hj : j < point.length) :
    esAt d (p + BitVec.ofNat 64 (16 * (j + 1))) (min (point.length - (j + 1)) 10) =
      (point.drop (j + 1)).take (min (point.drop (j + 1)).length 10) := by
  rw [esAt_drop, esAt_take d p (n := point.length) (by omega), hp, List.length_drop, List.drop_take]
  congr 1
  omega

/-- `SplitEq`'s high half's coordinates: the rest. -/
theorem hi_args (d : DataMem) (p : BitVec 64) {point : List V} (hp : esAt d p point.length = point) {j : Nat}
    (hj : j < point.length) :
    esAt d (p + BitVec.ofNat 64 (16 * (j + 1 + min (point.length - (j + 1)) 10)))
        (point.length - (j + 1) - min (point.length - (j + 1)) 10) =
      (point.drop (j + 1)).drop (min (point.drop (j + 1)).length 10) := by
  rw [esAt_drop, show j + 1 + min (point.length - (j + 1)) 10 + (point.length - (j + 1) -
    min (point.length - (j + 1)) 10) = point.length by omega, hp, List.length_drop, List.drop_drop]

section
variable [XHostV] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **Back from `eq_table` of `SplitEq`'s low half** (891): RBX the coordinates left, R12 the low half's, R15 their
pointer, R13 frame 1816. -/
structure M891 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 891)
  rc : RC C I K m al be point ls lam j r L chi st
  lt : j < point.length
  rbx : reg st.data .rbx = BitVec.ofNat 64 (point.length - (j + 1))
  r12 : reg st.data .r12 = BitVec.ofNat 64 (min (point.length - (j + 1)) 10)
  r13 : reg st.data .r13 = fa m 1816
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  r15 : reg st.data .r15 = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1))
  ws : WordsAt st.data.dmem (B m) [(16, BitVec.ofNat 64 j), (56, ptrAt st.data.dmem (fa m 376))]
  sp : ∀ t < 3, VecAt st.data.dmem (fa m (544 + 24 * t)) 16
  lo : VecAt st.data.dmem (fa m 1816) 16 ∧ vecE st.data.dmem (fa m 1816) = (splitEq (point.drop (j + 1))).lo
  own : Own K m st.data.dmem (blkR st.data.dmem (fa m 1816) 16 :: (rcBlks st.data.dmem m ++ spBlks st.data.dmem m))

end

end

end X86.Pilot.LeafBalanceRound
