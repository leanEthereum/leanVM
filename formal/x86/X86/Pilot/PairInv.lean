module

public import X86.Pilot.PairModel

/-!
# `keccak_gkr::table::Summand::pair`: the invariants past the `k` loop's head

`PairModel` states the lane, turn and `k` heads (`OH`, `MH`, `KH`). Here: the points after each call of a `k` turn
(171 after the first product, 174 after its reduction, 191 after the second product), after the final `memcpy`
(238), at the sums' head (242) and at the exit (302); and the bounds the turn's traps need (`along`'s range).
-/

namespace X86.Pilot.PairInv

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks X86.Pilot.PairModel
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.Along (along)

@[expose] public section

/-- `along` of a lane's start stays within the first 1536 values. -/
theorem along_le {l : Nat} (hl : l < 25) (k : Nat) : along (64 * l) k ≤ 1536 := by
  unfold along
  omega

/-- A turn's positions plus an element index stay below `BITS = 1600`. -/
theorem posA_lt {t : Nat} (ht : t < 200) {e : Nat} (he : e < 8) : posA t + e < 1600 := by
  unfold posA
  omega

theorem posB_lt {t : Nat} (ht : t < 200) {e : Nat} (he : e < 8) : posB t + e < 1600 := by
  have := along_le (l := t / 8) (by omega) 1
  unfold posB
  omega

theorem posC_lt {t : Nat} (ht : t < 200) {e : Nat} (he : e < 8) : posC t + e < 1600 := by
  have := along_le (l := t / 8) (by omega) 2
  unfold posC
  omega

/-- An accumulator word's offset stays within its 256 bytes. -/
theorem accOff_lt {e c q : Nat} (he : e < 8) (hc : c < 2) (hq : q < 2) : accOff e c q + 8 ≤ 256 := by
  unfold accOff
  omega

/-- The weights' element `e` of turn `t`, word `h`. -/
def wW (m : MachineData) (t e h : Nat) : BitVec 64 := elW m.dmem (wP m) (posA t + e) h

/-- The first product's word `(e, c, q)`: `w` by `x[k]`, unreduced. -/
def prod1 (m : MachineData) (k t e c q : Nat) : BitVec 64 :=
  (kar c (wW m t e 0) (wW m t e 1) (xW m k t e 0) (xW m k t e 1)).extractLsb' (64 * q) 64

theorem bW_eq (m : MachineData) (k t e cc : Nat) :
    bW m k t e cc = mulE (wW m t e 0) (wW m t e 1) (xW m k t e 0) (xW m k t e 1) cc ^^^
      (if k = 0 then elW m.dmem (cP m) (posA t + e) cc else 0) := rfl

section
variable [XHostV]

/-- The `k` loop's flag byte at frame 79: odd at the first accumulator. -/
def flagB (m : MachineData) (d : DataMem) : Nat := ((d.get? (G m + BitVec.ofNat 64 79)).getD 0).toNat

/-- What the points of a `k` turn between its calls keep: the heads' facts but the registers the calls clobber. -/
structure KMid (m : MachineData) (t k : Nat) (st : MachineState) : Prop where
  lt : t < 200
  k2 : k < 2
  fix : Fix m st
  rsp : rspOf st.data = G m + BitVec.ofNat 64 64
  flag : flagB m st.data.dmem % 2 = (if k = 0 then 1 else 0)
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 (608 + 128 * k)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 (992 + 256 * k)
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1760
  blocks : Blocks m t st.data.dmem
  lane : word st.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 (t / 8 + 1)
  wA : word st.data.dmem (G m + BitVec.ofNat 64 160) = BitVec.ofNat 64 (64 * (t / 8))
  wB : word st.data.dmem (G m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (along (64 * (t / 8)) 1)
  wC : word st.data.dmem (G m + BitVec.ofNat 64 144) = BitVec.ofNat 64 (along (64 * (t / 8)) 2)
  acc : ∀ k' < 2, ∀ e < 8, ∀ c < 2, ∀ q < 2,
    word st.data.dmem (G m + BitVec.ofNat 64 (992 + 256 * k' + accOff e c q)) =
      accAt m (if k' < k then t + 1 else t) k' e c q

/-- After the first product (directive 171): `w x[k]` unreduced at 1760, the weights' copy at 224. -/
structure AR (kk : Nat) (m : MachineData) (t k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 171)
  mid : KMid m t k st
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 (1504 + 128 * k)
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 224
  prod : ∀ e < 8, ∀ c < 2, ∀ q < 2,
    word st.data.dmem (G m + BitVec.ofNat 64 (1760 + accOff e c q)) = prod1 m k t e c q

/-- After its reduction (directive 174): `w x[k]` reduced at 224. -/
structure AN (kk : Nat) (m : MachineData) (t k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 174)
  mid : KMid m t k st
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 (1504 + 128 * k)
  red : ∀ e < 8, ∀ c < 2,
    word st.data.dmem (G m + BitVec.ofNat 64 (224 + 16 * e + 8 * c)) =
      mulE (wW m t e 0) (wW m t e 1) (xW m k t e 0) (xW m k t e 1) c

/-- After the second product (directive 191): turn `t`'s contribution to accumulator `k` at 1760. -/
structure AT (kk : Nat) (m : MachineData) (t k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 191)
  mid : KMid m t k st
  r8 : st.data.regs.get64 .r8 = G m + BitVec.ofNat 64 1632
  term : ∀ e < 8, ∀ c < 2, ∀ q < 2,
    word st.data.dmem (G m + BitVec.ofNat 64 (1760 + accOff e c q)) = term m k t e c q

/-- The final accumulators, after all 200 turns. -/
def AccF (m : MachineData) (d : DataMem) (base : Nat) : Prop :=
  ∀ k < 2, ∀ e < 8, ∀ c < 2, ∀ q < 2,
    word d (G m + BitVec.ofNat 64 (base + 256 * k + accOff e c q)) = accAt m 200 k e c q

/-- After the final `memcpy` (directive 238): both accumulators copied to 1760. -/
structure AM (kk : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 238)
  fix : Fix m st
  rsp : rspOf st.data = G m + BitVec.ofNat 64 64
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1760
  acc : AccF m st.data.dmem 1760

/-- The sums' head (directive 242): value `k` next, the earlier ones stored at 192. -/
structure AS (kk : Nat) (m : MachineData) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 242)
  k2 : k < 2
  fix : Fix m st
  rsp : rspOf st.data = G m + BitVec.ofNat 64 64
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 (1760 + 256 * k)
  rcx : st.data.regs.get64 .rcx = G m + BitVec.ofNat 64 (192 + 16 * k)
  rax : st.data.regs.get64 .rax = G m + BitVec.ofNat 64 208
  flag : (st.data.regs.get64 .rsi).toNat % 2 = (if k = 0 then 1 else 0)
  acc : AccF m st.data.dmem 1760
  done : ∀ k' < k, ∀ c < 2, word st.data.dmem (G m + BitVec.ofNat 64 (192 + 16 * k' + 8 * c)) = outV m k' c

/-- The exit (directive 302): the output written, the pushes' frame intact. -/
structure EX (kk : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 302)
  fix : Fix m st
  out : ∀ k < 2, ∀ c < 2, word st.data.dmem (outP m + BitVec.ofNat 64 (16 * k + 8 * c)) = outV m k c
  oframe : SameOutside m.dmem st.data.dmem (fun p => InRange (outP m) 32 p ∨ InRange (G m) 2400 p)

end

/-- The sums' lane `w` of coefficient `c` over accumulator `k`'s four registers is the XOR over elements of the
words: register `r` holds elements `2r` and `2r + 1` at lanes `(e % 2) * 2 + q`. -/
theorem accOff_reg (e c q : Nat) : accOff e c q = 64 * (e / 2) + 32 * c + 8 * (2 * (e % 2) + q) := by
  unfold accOff
  omega

end

end X86.Pilot.PairInv
