module

public import NativeRustcX64.WotsLeaf.Blk
public import NativeRustcX64.Hasher.Bytes

/-!
# Registers and words after a block (x86-64)

A register a block sets to the frame's byte `o` (`regIs_ptr`), to a literal (`regIs_lit`), to a
raw call target (`regIs_label`), keeps (`regIs_reg`), or a callee keeps (`RegIs.of_saved`); the
frame's byte offsets as pointers (`off_add_ofInt`, `eval_ptr0`); a frame word loaded (`load_word`).
The environment's region 0 is the frame.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

/-- A word's bytes loaded: the word. -/
theorem ofInt_ofBytes_wordBytes (v : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes v)) = v.toBitVec := by
  have hw := Hasher.wordBytes_ofBitVec v.toBitVec
  have hb := Sym.ofBytes_byteOf v.toBitVec 0 8
  simp only [Nat.zero_add] at hb
  rw [show UInt64.ofBitVec v.toBitVec = v from rfl] at hw
  rw [hw, hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have := v.toBitVec.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-- `n` bytes from byte `k` of bytes in memory. -/
theorem bytesAt_slice {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (k n : Nat) (hk : k + n ≤ bs.length) :
    BytesAt d (a + BitVec.ofNat 64 k) ((bs.drop k).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [Sym.addr_add, h (k + i) (by omega)]
  simp [List.getElem_take, List.getElem_drop]

theorem off_add_ofInt {r : Run} (a : Nat) {c : Int} {b : Nat} (h : (a : Int) + c = b) :
    r.off a + BitVec.ofInt 64 c = r.off b := by
  unfold Run.off
  have ha : BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) := by simp
  have hb : BitVec.ofNat 64 b = BitVec.ofInt 64 (b : Int) := by simp
  rw [BitVec.add_assoc, ha, hb, ← BitVec.ofInt_add, h]

theorem off_zero' (r : Run) : r.off 0 = r.base := by simp [Run.off]

variable [Kraken.Labels] {r : Run}

/-- A frame pointer's value, in an environment whose region 0 is the frame. -/
theorem eval_ptr0 (m : MachineData) (rest : List (BitVec 64 × Nat)) (n : Nat)
    (vars : Nat → BitVec 64) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (Env.ofMachine m ((r.base, n) :: rest) vars ret) = r.off o := by
  show r.base + BitVec.ofInt 64 (o : Int) = r.base + BitVec.ofNat 64 o
  rw [BitVec.ofInt_natCast]

/-- **A register a block sets to the frame's byte `o`.** -/
theorem regIs_ptr {m m' : MachineData} {rest : List (BitVec 64 × Nat)} {n : Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m ((r.base, n) :: rest) vars ret) S m') {y : Reg64} {o : Nat}
    (h : S.reg y = some (.ptr 0 o)) : Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h, eval_ptr0]

/-- **A register a block sets to a literal.** -/
theorem regIs_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : Reg64}
    {c : Nat} (h : S.reg y = some (.lit c)) : Run.RegIs m' y (BitVec.ofNat 64 c) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h]
  rfl

/-- A register holding a raw indirect-call target. -/
theorem regIs_label {env : Env} {m : MachineData} {S : SState} (hm : Match env S m)
    {y : Reg64} {l : Label} (h : S.reg y = some (.label l)) :
    Run.RegIs m y (Kraken.Labels.label! l).toBitVec :=
  hm.regs y _ h

/-- **A register a block keeps.** -/
theorem regIs_reg {m m' : MachineData} {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64}
    (h : S.reg y = some (.reg y)) {v : BitVec 64} (hv : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hm.regs y _ h]
  exact hv

omit [Kraken.Labels] in
/-- **A callee-saved register after a call.** -/
theorem RegIs.of_saved {m m' : MachineData} (hS : Saved m m') {y : Reg64}
    (hy : calleeSaved y = true) {v : BitVec 64} (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hS.1 y hy]
  exact h

/-- **A frame word loaded.** -/
theorem load_word {env : Env} {o : Nat} {w : UInt64} {n : Nat}
    (hr : env.regions[0]? = some (r.base, n))
    (h : BytesAt env.mem0 (r.base + BitVec.ofNat 64 o) (wordBytes w)) :
    (Sym.load 0 o 8).eval env = w.toBitVec := by
  show Env.load _ 0 o 8 = _
  have hb : env.base 0 = r.base := by simp [Env.base, hr]
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) (by rw [hb]; exact h),
    ofInt_ofBytes_wordBytes]

end

end NativeRustcX64.WotsLeafProof
