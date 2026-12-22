module

public import NativeRustcArm.SphincsVerify.Step
public import NativeRustcArm.SphincsVerify.Epilogue

/-!
# Loads and writes of the frame's bytes in the executor's states

A load of known bytes (`bytes_load`, `load_byte`, `load_word`), a write's bytes (`write_bytes`,
`write_load`), adjacent byte ranges (`bytesAt_cat`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

namespace Run

variable (r : Run) [Kraken.Labels]

omit [Kraken.Labels] in
/-- The bytes of a load of known bytes. -/
theorem bytes_load {m : MachineData} {vars : Nat → BitVec 64} {o n : Nat} {bs : List UInt8}
    (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((r.env m vars).load 0 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t h2]
  rfl

omit [Kraken.Labels] in
/-- A load of one byte. -/
theorem load_byte {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {b : UInt8}
    (h : BytesAt m.dmem (r.off o) [b]) : (r.env m vars).load 0 o 1 = BitVec.ofNat 64 b.toNat := by
  rw [Env.load_of_bytesAt (n := 1) (bs := [b]) rfl
    (by show BytesAt m.dmem (r.base + BitVec.ofNat 64 o) _; exact h)]
  simp [Int.ofBytes]

omit [Kraken.Labels] in
/-- A load of a word's bytes is the word. -/
theorem load_word {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {v : UInt64}
    (h : r.WordAt m o v) : (r.env m vars).load 0 o 8 = v.toBitVec := by
  rw [Env.load_of_bytesAt (bs := wordBytes v) (length_wordBytes v)
    (by show BytesAt m.dmem (r.base + BitVec.ofNat 64 o) _; exact h)]
  exact ofInt_ofBytes_wordBytes v

/-- **A write's bytes** in the frame. -/
theorem write_bytes {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {o n : Nat} {v : Sym} (hle : o + n ≤ 16960)
    (hw : ∀ i < n, findWrite 0 (o + i) S.mem = some (v, i)) {bs : List UInt8}
    (hbs : (List.range n).map (byteOf (v.eval (r.env m vars))) = bs) :
    BytesAt m'.dmem (r.off o) bs :=
  hbs ▸ hm.bytesAt_write rfl hle hw

/-- **A write of a load**: the bytes a block copies from `a` to `o`. -/
theorem write_load {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {o a n : Nat} (hn : n ≤ 8) (hle : o + n ≤ 16960)
    (hw : ∀ i < n, findWrite 0 (o + i) S.mem = some (.load 0 a n, i)) {bs : List UInt8}
    (hs : BytesAt m.dmem (r.off a) bs) (hl : bs.length = n) : BytesAt m'.dmem (r.off o) bs :=
  r.write_bytes hm hle hw (r.bytes_load hs hl hn)

end Run

/-- Two adjacent byte ranges of the frame. -/
theorem bytesAt_cat {r : Run} {d : DataMem} {o n : Nat} {p q : List UInt8} (hn : p.length = n)
    (hp : BytesAt d (r.off o) p) (hq : BytesAt d (r.off (o + n)) q) :
    BytesAt d (r.off o) (p ++ q) := by
  intro i hi
  by_cases h : i < p.length
  · rw [List.getElem_append_left h]
    exact hp i h
  · rw [List.getElem_append_right (by omega)]
    have := hq (i - p.length) (by simp at hi; omega)
    rwa [Run.off_add, show o + n + (i - p.length) = o + i by omega, ← Run.off_add] at this

/-- A prefix of bytes in memory. -/
theorem bytesAt_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (n : Nat) :
    BytesAt d a (bs.take n) := fun i hi ↦ by
  rw [List.getElem_take]
  exact h i (by simp at hi; omega)

/-- A byte of bytes in the frame. -/
theorem bytesAt_index {r : Run} {d : DataMem} {o : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off o) bs) {i : Nat} (hi : i < bs.length) : BytesAt d (r.off (o + i)) [bs[i]] := by
  have := bytesAt_slice h i 1 (by omega)
  rw [Run.off_add] at this
  rwa [show (bs.drop i).take 1 = [bs[i]] by
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]] at this

end

end NativeRustcArm.SphincsVerifyProof
