module

public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Bus.X64.Coarsen.Facts

/-!
# The fills' block closures: the row's `Op`

`opTag`: an `Op`'s variant byte, `OpAt.tag` it in memory; `OpAt.set_word` the limbs of a `SET`'s immediate, word by
word. `eq8_toNat`: a byte compared equal to a literal (`cmpb`) is it.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (Op)
open LeanVM.Parameters (K E)

@[expose] public section

/-- `isa::Op`'s variant byte (`OpAt`'s byte `0`). -/
def opTag : Op → Nat
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- The word of a range's first byte. -/
theorem wordOf_one {d : DataMem} {a : BitVec 64} {b : UInt8} {bs : List UInt8} (h : BytesAt d a (b :: bs)) :
    wordOf d a 1 = b.toNat := by
  have h0 : d.get? a = some b := by
    have := h 0 (by simp)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  simp only [wordOf, List.range_one, List.map_singleton, List.sum_singleton, BitVec.add_zero, h0,
    Option.getD_some, Nat.pow_zero, Nat.mul_one]

/-- **An `Op`'s byte `0` is its variant's.** -/
theorem OpAt.tag {d : DataMem} {a : BitVec 64} {op : Op} (h : OpAt d a op) : wordOf d a 1 = opTag op := by
  obtain ⟨-, -, h⟩ := h
  cases op with
  | xor => exact wordOf_one h.1
  | mul => exact wordOf_one h.1
  | set => exact wordOf_one h.1
  | deref => exact wordOf_one h.1
  | jump => exact wordOf_one h.1
  | keccak => exact wordOf_one h.1

/-- **A byte compared equal to a literal** (`cmpb $n`) is it. -/
theorem eq8_toNat {x : BitVec 64} {n : Nat} (hx : x.toNat < 256) (hn : n < 256)
    (h : CmpOp.apply .eq .W8 x (BitVec.ofNat 64 n) = true) : x.toNat = n := by
  simp only [CmpOp.apply, low, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  change x.toNat % 2 ^ 8 = n % 2 ^ 64 % 2 ^ 8 at this
  omega

/-- An `E`'s bytes are its limbs'. -/
theorem e_toBytes (x : E) : x.toBytes = [x.limb 0, x.limb 1, x.limb 2].flatMap K.toBytes := by
  simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.E.limb, K.toBytes]

/-- **A `SET`'s immediate, limb by limb**: limb `i`'s byte `u` at `8 + 8 i + u`. -/
theorem OpAt.set_byte {d : DataMem} {a : BitVec 64} {o : Nat} {k : E} (h : OpAt d a (.set o k)) (i : Fin 3)
    {u : Nat} (hu : u < 8) :
    d.get? (a + BitVec.ofNat 64 (8 + (8 * i.val + u))) = some (Sym.byteOf (kWord (k.limb i)) u) := by
  obtain ⟨-, -, -, -, h⟩ := h
  have hi := i.isLt
  have hl : 8 * i.val + u < ([k.limb 0, k.limb 1, k.limb 2].flatMap K.toBytes).length := by
    rw [length_flatMap_toBytes]; simp; omega
  have := h (8 * i.val + u) (by rw [e_toBytes]; exact hl)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [this]
  congr 1
  simp only [e_toBytes]
  rw [flatMap_toBytes_getElem _ (by simp only [List.length_cons, List.length_nil]; omega) hu hl]
  match i with
  | 0 | 1 | 2 => rfl


section
variable [Kraken.Labels] {env : Env} {r : Nat}

/-- **The `Op` whose tag byte is `2`** (`cmpb $2`) is a `SET`. -/
theorem OpAt.set_of_tag {op : Op} (h : OpAt env.mem0 (env.base r) op)
    (ht : CmpOp.apply .eq .W8 (env.load r 0 1) (BitVec.ofNat 64 2) = true) : ∃ o k, op = .set o k := by
  have hw := ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf env r 0 (n := 1) (by decide)
  rw [show env.base r + BitVec.ofNat 64 0 = env.base r from BitVec.add_zero _, OpAt.tag h] at hw
  have h2 := eq8_toNat (by rw [hw]; cases op <;> simp [opTag]) (by decide) ht
  rw [hw] at h2
  cases op <;> simp [opTag] at h2
  exact ⟨_, _, rfl⟩

/-- **A `SET`'s offset**, loaded. -/
theorem OpAt.load_set_o {o : Nat} {k : E} (h : OpAt env.mem0 (env.base r) (.set o k)) :
    env.load r 4 4 = BitVec.ofNat 64 o :=
  ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) h.2.2.2.1

/-- **A `SET`'s immediate's limb `i`**, loaded. -/
theorem OpAt.load_set_limb {o : Nat} {k : E} (h : OpAt env.mem0 (env.base r) (.set o k)) (i : Fin 3) :
    env.load r (8 + 8 * i.val) 8 = kWord (k.limb i) :=
  load8_of_bytes fun u hu => by
    rw [show 8 + 8 * i.val + u = 8 + (8 * i.val + u) by omega]
    exact OpAt.set_byte h i hu

/-- **The `Op` whose tag byte, loaded, is below `2`** (`cmpb $2`, `jae`) is an `XOR` or a `MUL`. -/
theorem arith_of_tag {op : Op} (h : ProverAsm.Runtime.WordAt env.mem0 (env.base r + BitVec.ofNat 64 0) 1 (opTag op))
    (ht : CmpOp.apply .ult .W8 (env.load r 0 1) (BitVec.ofNat 64 2) = true) :
    ∃ a b c, op = .xor a b c ∨ op = .mul a b c := by
  rw [ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) h] at ht
  have hlt : opTag op % 2 ^ 64 % 2 ^ 8 < 2 := by
    simp only [CmpOp.apply, low, Width.bits] at ht
    have := BitVec.ult_iff_lt.mp ht
    rw [BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    exact this
  cases op <;> simp [opTag] at hlt
  · exact ⟨_, _, _, .inl rfl⟩
  · exact ⟨_, _, _, .inr rfl⟩

/-- **The `Op` whose tag byte, loaded, is `3`** (`cmpb $3`, `jne`) is a `DEREF`. -/
theorem deref_of_tag {op : Op} (h : ProverAsm.Runtime.WordAt env.mem0 (env.base r + BitVec.ofNat 64 0) 1 (opTag op))
    (ht : CmpOp.apply .eq .W8 (env.load r 0 1) (BitVec.ofNat 64 3) = true) :
    ∃ o1 o2 o3 mode, op = .deref o1 o2 o3 mode := by
  rw [ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) h] at ht
  have h3 := eq8_toNat (by cases op <;> simp [opTag]) (by decide) ht
  cases op <;> simp [opTag] at h3
  exact ⟨_, _, _, _, rfl⟩

/-- **An unsigned `≤` test on 64 bits** (`cmp`, `jbe`), of two values below `2^64`. -/
theorem leCond_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = decide (x ≤ y) := by
  simp only [SBool.eval, ProverAsm.Bus.X64.Coarsen.ult64, ProverAsm.Bus.X64.Coarsen.eq64, ha, hb,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : x = y
  · subst h
    simp
  · have hne : (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr ⟨fun h' => by omega, fun h' => by omega⟩

/-- **An unsigned `>` test on 64 bits** (`cmp`, `ja`), of two values below `2^64`. -/
theorem gtCond_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = decide (y < x) := by
  have h := leCond_eval ha hb hx hy
  simp only [SBool.eval] at h ⊢
  rw [← Bool.not_or, h]
  by_cases hxy : x ≤ y
  · simp only [hxy, decide_true, Bool.not_true, false_eq_decide_iff, Nat.not_lt]
  · simp only [hxy, decide_false, Bool.not_false, true_eq_decide_iff]
    omega

end

/-- **An `Op`'s tag byte** as a word. -/
theorem OpAt.tagWord {d : DataMem} {a : BitVec 64} {op : Op} (h : OpAt d a op) :
    ProverAsm.Runtime.WordAt d a 1 (opTag op) :=
  ⟨fun i hi => h.1 i (by omega), OpAt.tag h⟩

/-- **A ternary `Op`'s offsets** (`XOR`, `MUL`) at `4`, `8`, `12`. -/
theorem OpAt.tern {d : DataMem} {a : BitVec 64} {x y z : Nat} {op : Op} (h : OpAt d a op)
    (hop : op = .xor x y z ∨ op = .mul x y z) :
    U32At d (off a 4) x ∧ U32At d (off a 8) y ∧ U32At d (off a 12) z := by
  obtain ⟨-, -, h⟩ := h
  rcases hop with rfl | rfl <;> exact h.2

/-- **A word of 4 bytes** is below `2^32`. -/
theorem wordAt4_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 2 ^ 32 := by
  rw [← h.2]
  exact ProverAsm.Commit.X64.LeafHash.sum_bytes_lt _ 4

end

end ProverAsm.Layout.FillJob.Block
