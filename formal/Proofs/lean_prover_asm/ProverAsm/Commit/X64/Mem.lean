module

public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Mem
public import Elf.X64.Got
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# Ranges of memory, and a callee's stack below a frame

The facts about byte ranges the Merkle builder's machine proofs share: apart ranges (`Apart.symm`,
`Apart.sub`, `not_inRange_of_apart'`; one byte of a range, elf's `Apart.not_inRange`), a byte at an offset
(`inRange_add`, `inRange_off`, `InRange.exists`), a range inside a wider one (`inRange_sub`). A function
with a frame of `fsz` bytes below its entry RSP and `S ≥ fsz + n` bytes of stack calls a callee with `n`
bytes of stack: the callee's stack is the caller's, below the frame (`callee_stackOk`, `callee_apart`,
`callee_in`).
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

/-! ## Ranges -/

/-- `x - n`, not wrapping. -/
theorem toNat_sub_ofNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have : n < 2 ^ 64 := by have := x.isLt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

/-- Apart is symmetric. -/
theorem Apart.symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

/-- Bytes inside a range apart from `b` are apart from it. -/
theorem Apart.sub {a a' b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (hin : a.toNat ≤ a'.toNat)
    (hin' : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' b m := by
  unfold Apart at *
  omega

/-- A byte of a range is one of its offsets. -/
theorem InRange.exists {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]⟩

/-- The byte at offset `j < n` of `n` bytes is one of them. -/
theorem inRange_add (b : BitVec 64) {j n : Nat} (h : j < n) : InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- The byte `i` of a field at offset `k`, inside `n` bytes. -/
theorem inRange_off (b : BitVec 64) {k i n : Nat} (h : k + i < n) :
    InRange b n (b + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  rw [addr_add]
  exact inRange_add b h

/-- Bytes inside a wider range. -/
theorem inRange_sub {a b p : BitVec 64} {n m : Nat} (h : InRange a n p) (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ b.toNat + m) : InRange b m p := by
  unfold InRange at *
  rw [BitVec.toNat_sub] at *
  have := a.isLt
  have := b.isLt
  have := p.isLt
  omega

/-- A byte of a range apart from another is not in it. -/
theorem not_inRange_of_apart' {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (h : InRange a n p) : ¬InRange b m p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists h
  exact Apart.not_inRange hap ha hb hi

/-! ## A callee's stack -/

section
variable {m0 d : MachineData} {S fsz n : Nat} (hs : StackOk m0 S) (hn : fsz + n ≤ S)
  (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz)
include hs hn hrsp

/-- **The callee's stack**, below the frame: data memory, as the caller's. -/
theorem callee_stackOk (hk : Kept m0.dmem d.dmem) : StackOk d n := by
  obtain ⟨hs1, hs2, hs3⟩ := hs
  have hd : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  refine ⟨by omega, by omega, fun i hi => hk _ ?_⟩
  have e : rspOf d - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - n + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
      toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hs1]; omega), toNat_sub_ofNat hs1]
    omega
  rw [e]
  exact hs3 _ (by omega)

/-- A range apart from the caller's stack is apart from the callee's. -/
theorem callee_apart {x : BitVec 64} {len : Nat} (hap : Apart x len (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart x len (stackOf d n) (n + 8) := by
  obtain ⟨hs1, hs2, -⟩ := hs
  have hd : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold Apart stackOf at *
  rw [toNat_sub_ofNat (by omega), hd]
  rw [toNat_sub_ofNat hs1] at hap
  omega

/-- The callee's stack is the caller's, below the frame. -/
theorem callee_in {a : BitVec 64} (ha : InRange (stackOf d n) n a) :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a := by
  obtain ⟨hs1, hs2, -⟩ := hs
  have hd : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold stackOf at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega), hd]; omega), toNat_sub_ofNat (by omega), hd] at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat hs1]; omega), toNat_sub_ofNat hs1]
  omega

end

end

end ProverAsm.Commit.X64
