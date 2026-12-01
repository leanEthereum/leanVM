module

public import X86.Pilot.GFrSetup3
public import X86.Pilot.GFrSearch
public import X86.Code.F.Stable_parallel_fold_reduce_e8bfc546
public import X86.Code.F.Keccak256_keccak_f_eceb2b89
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the search's states and the branch on `bits`

The captures, the lane and the branch on ten bits (`w42`, `setup4`): the batch loop's head (`LHead`, below ten bits)
or the first window's `fold_reduce` (`HF0`). The absorb of the nonce found (`T76`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

/-- The callees' labels. -/
def frL : Label := X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.sym
def fnL : Label := "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes11first_nonce"
def kfL : Label := X86.Code.F.Keccak256_keccak_f_eceb2b89.sym

/-- `from` as a number. -/
def frmOf (m : MachineData) : Nat := (reg m .rdx).toNat

section
variable [AllocModel] [XHostV]

/-- **The batch loop's head** (60), batch `b`, `from / 64 ≤ b ≤ n0 / 64`. -/
structure LHead (K k : Nat) (m : MachineData) (n0 b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  ge : frmOf m / 64 ≤ b
  le : b ≤ n0 / 64
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = BitVec.ofNat 64 (64 * b)
  rbx : reg st.data .rbx = reg m .rdx
  r14 : reg st.data .r14 = BitVec.ofNat 64 (laneN (tIn m))
  r13 : reg st.data .r13 = (1 : BitVec 64) <<< bitsOf m - 1
  r12 : reg st.data .r12 = BitVec.allOnes 64
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 376
  s24 : word st.data.dmem (G m + BitVec.ofNat 64 24) = selfOf m
  fx : Fix K m st.data

/-- **The nonce found** (76): `n0` in RBP, `self` in R15. -/
structure T76 (K k : Nat) (m : MachineData) (n0 : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 76)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = BitVec.ofNat 64 n0
  r15 : reg st.data .r15 = selfOf m
  fx : Fix K m st.data

/-- **The first window's `fold_reduce`** (from ten bits), window `Wn bits` from `from / 64`. -/
structure HF0 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label frL
  ret : retOf st.data = Host.addrOf (k + 133)
  b10 : 10 ≤ bitsOf m
  rsp : rspOf st.data = G m
  rdi : reg st.data .rdi = BitVec.ofNat 64 (Wn (bitsOf m))
  rsi : reg st.data .rsi = G m + BitVec.ofNat 64 120
  rbx : reg st.data .rbx = BitVec.ofNat 64 (frmOf m / 64)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (Wn (bitsOf m))
  r13 : reg st.data .r13 = 0
  r14 : reg st.data .r14 = BitVec.ofNat 64 (Wn (bitsOf m))
  r15 : reg st.data .r15 = selfOf m
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 376
  s16 : word st.data.dmem (G m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (frmOf m / 64)
  s120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = G m + BitVec.ofNat 64 40
  s128 : word st.data.dmem (G m + BitVec.ofNat 64 128) = G m + BitVec.ofNat 64 16
  fx : Fix K m st.data

omit [AllocModel] [XHostV] in
theorem lane_tab : ∀ n : Fin 5, 1 ≤ n.val →
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n.val) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709551612) = BitVec.ofNat 64 (4 * n.val - 4) := by
  decide +kernel

omit [AllocModel] [XHostV] in
theorem tA_n {t : T} (hn : t.n ≤ 4) : 1 ≤ (tA t).n ∧ (tA t).n ≤ 4 := by
  unfold tA absorb
  dsimp only
  split <;> omega

omit [AllocModel] [XHostV] in
theorem and64 (x : BitVec 64) : x &&& BitVec.ofNat 64 18446744073709551552 = BitVec.ofNat 64 (64 * (x.toNat / 64)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  have hM : ∀ i, (18446744073709551552 : Nat).testBit i = (decide (6 ≤ i) && decide (i < 64)) := by
    intro i
    by_cases h : i < 64
    · have tab : ∀ j : Fin 64,
          (18446744073709551552 : Nat).testBit j.val = (decide (6 ≤ j.val) && decide (j.val < 64)) := by
        decide +kernel
      exact tab ⟨i, h⟩
    · have hp : (18446744073709551552 : Nat) < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ i))
      rw [Nat.testBit_lt_two_pow hp]
      simp [h]
  have : x.toNat &&& 18446744073709551552 = 64 * (x.toNat / 64) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, hM, show 64 * (x.toNat / 64) = (x.toNat >>> 6) <<< 6 by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h6 : 6 ≤ i
    · by_cases h64 : i < 64
      · simp [h6, h64, Nat.add_sub_cancel' h6]
      · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h6, h64, this]
    · simp [h6]
  rw [this]
  omega

end

end

end X86.Pilot.GFr
