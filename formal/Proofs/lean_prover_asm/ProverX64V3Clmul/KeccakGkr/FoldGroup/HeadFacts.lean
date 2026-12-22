module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ByteNorm
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# Facts the heads of `fold_group` share

- `apart_of_bytes`: two runs of bytes that share no byte are apart.
- `stack_mapped`: the bytes of the stack `StackOk` maps.
- `ks_get`: the bytes of `committed`'s words (`KsAt`).
- `load_byteN`: a byte of an 8-byte load is the byte of memory.
- `col_byte`: a column's byte, `bnorm`'s `ld` reference to a word of `committed`, as `colsOf` has it.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit (KsAt)

public section

/-- Two runs of bytes, neither wrapping around, that share no byte are apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold Apart
  have := a.isLt
  have := b.isLt
  refine Classical.byContradiction fun hc ↦ ?_
  let i := if a.toNat ≤ b.toNat then 0 else a.toNat - b.toNat
  have hi : i < n' := by simp only [i]; split <;> omega
  refine h i hi ?_
  simp only [InRange]
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by simp only [i]; split <;> omega)]
  simp only [i]
  split <;> omega

/-- A byte of a run, by its offset. -/
theorem inRange_off {a : BitVec 64} {n i : Nat} (hn : n ≤ 2 ^ 64) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **The stack's bytes**: `n` bytes from `a` below RSP, inside the `S` bytes and the return
address. -/
theorem stack_mapped {m : MachineData} {S a n : Nat} (hst : StackOk m S) (ha : a ≤ S)
    (hn : n ≤ a + 8) : Mapped m.dmem (rspOf m - BitVec.ofNat 64 a) n := fun i hi ↦ by
  have hS := hst.1
  have := hst.2.2 (S - a + i) (by omega)
  have e : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - a + i) =
      rspOf m - BitVec.ofNat 64 a + BitVec.ofNat 64 i := by
    have := (rspOf m).isLt
    have := hst.2.1
    have h1 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S :=
      KeccakGkr.toNat_sub_of_le (by omega)
    have h2 : (rspOf m - BitVec.ofNat 64 a).toNat = (rspOf m).toNat - a :=
      KeccakGkr.toNat_sub_of_le (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), toNat_add_ofNat _ _ (by rw [h2]; omega), h1, h2]
    omega
  rwa [e] at this

/-- Element `i` of a list of 8-byte runs, byte `c`. -/
theorem getElem_flatMap8 : ∀ (xs : List K) (i c : Nat) (_hi : i < xs.length) (_hc : c < 8),
    (xs.flatMap K.toBytes)[8 * i + c]? = some ((xs[i].lane >>> (8 * c).toUInt64).toUInt8)
  | x :: xs, 0, c, _, hc => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
    simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, hc]
  | x :: xs, i + 1, c, hi, hc => by
    rw [List.flatMap_cons, List.getElem?_append_right (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
    have hl : (K.toBytes x).length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    rw [hl, show 8 * (i + 1) + c - 8 = 8 * i + c by omega,
      getElem_flatMap8 xs i c (by simp at hi; omega) hc]
    simp

/-- **A byte of `committed`**: byte `c` of word `i`. -/
theorem ks_get {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {i c : Nat}
    (hi : i < xs.length) (hc : c < 8) :
    d.get? (a + BitVec.ofNat 64 (8 * i + c)) = some ((xs[i].lane >>> (8 * c).toUInt64).toUInt8) := by
  have hlen : ∀ ys : List K, (ys.flatMap K.toBytes).length = 8 * ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
      omega
  have hlen := hlen xs
  have hlt : 8 * i + c < (xs.flatMap K.toBytes).length := by omega
  rw [h.2 _ hlt]
  have := getElem_flatMap8 xs i c hi hc
  rw [List.getElem?_eq_getElem hlt] at this
  exact congrArg some (Option.some.inj this)

/-- **A byte of a load**: byte `c` of the 8-byte load at `o` in region `r`, as a number. -/
theorem load_byteN [Kraken.Labels] (env : Env) (r o : Nat) {c : Nat} (hc : c < 8) :
    byteN (env.load r o 8).toNat c =
      ((env.mem0.get? (env.base r + BitVec.ofNat 64 (o + c))).getD 0).toNat := by
  rw [← byteOf_load hc (le_refl 8), byteOf]
  simp [byteN, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
