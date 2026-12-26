module

public import ProverX64V3Clmul.Mle.EqTabSer.Exec
public import ProverX64V3Clmul.Mle.FillDbl.Proof
public import ProverX64V3Clmul.Field.Powers.Facts
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# Addresses and values of `eq_table_serial`'s run

What `eq_table_serial`'s proof and the other multilinear proofs share: ranges and addresses by
`toNat`, mapped bytes, and the value of `n & 63` (`nS_eval`). It does not import the contract, so
that its users do not see the prover's end statement, which the contract's `SpecOrAlloc` brings.
-/

namespace ProverX64V3Clmul.Mle.EqTabSer

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Field.Powers (apart_of_ne)

public section

/-! ## Addresses -/

/-- The address `i` bytes above `a`, in a range that does not wrap. -/
theorem toNat_add {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i :=
  toNat_add_ofNat a i h

/-- Byte `i` of the `n` bytes from `a` is in them. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hnw : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add (by omega)]
  omega

/-- **Ranges apart byte by byte**: the `n'` bytes from `b`, none in the `n` bytes from `a`. -/
theorem apart_of_out {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : NoWrap a n)
    (h : ∀ j < n', ¬ InRange a n (b + BitVec.ofNat 64 j)) : Apart a n b n' :=
  apart_of_ne hn hn' ha fun _ hi j hj he ↦ h j hj (he ▸ inRange_add ha hi)

/-! ## Addresses by `toNat` -/

theorem toNat_sub_of {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

/-- Two addresses with the same `toNat`. -/
theorem addr_eq {a b : BitVec 64} {i j : Nat} (h : a.toNat + i = b.toNat + j)
    (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64) :
    a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add ha, toNat_add hb, h]

/-- Bytes inside mapped bytes are mapped. -/
theorem Mapped.sub {d : DataMem} {a b : BitVec 64} {n m : Nat} (h : Mapped d a n)
    (hab : a.toNat ≤ b.toNat) (hbn : b.toNat + m ≤ a.toNat + n) (hnw : a.toNat + n ≤ 2 ^ 64) :
    Mapped d b m := fun i hi ↦ by
  rw [addr_eq (a := b) (b := a) (i := i) (j := b.toNat - a.toNat + i) (by omega) (by omega)
    (by omega)]
  exact h _ (by omega)

theorem Mapped.of_kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hk : Kept d d') : Mapped d' a n := fun i hi ↦ hk _ (h i hi)

/-- An address in a range is one of its bytes. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j :=
  ⟨(p - a).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! ## Values -/

theorem nS_eval [Kraken.Labels] {env : Env} {n : Nat} (h : env.regs .rdx = BitVec.ofNat 64 n)
    (hn : n < 64) : nS.eval env = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [nS, Sym.eval, BinOp.apply, UnOp.apply, ext, low, h, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end ProverX64V3Clmul.Mle.EqTabSer
