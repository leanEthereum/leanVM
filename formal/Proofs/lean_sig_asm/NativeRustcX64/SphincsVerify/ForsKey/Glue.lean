module

public import NativeRustcX64.SphincsVerify.ForsKey.State
public import NativeRustcX64.SphincsVerify.Calls
public import NativeRustcX64.LayerRead.Glue
public import NativeRustcX64.SphincsVerify.Bswap
public import NativeRustcX64.SphincsVerify.ForsLoop.Model

/-!
# What the FORS key's proof shares (x86-64)

Registers a block sets (`regIs_ptr`, `regIs_lit`, `regIs_keep`, `rdx_lit`), kept through a call
(`regIs_of_saved`); the bytes a block stored from a literal, a register or its low four bytes
(`bytesAt_lit8`, `bytesAt_lit4`, `bytesAt_reg8`, `bytesAt_trunc4`); a hasher in the frame
(`HasherAt`); the frame's bytes a block or a call did not change (`Kept`).
-/

namespace NativeRustcX64.SphincsVerifyProof.ForsKey

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A callee-saved register stays through a call. -/
theorem regIs_of_saved {m m' : MachineData} (hS : Saved m m') {y : Reg64} {v : BitVec 64}
    (hy : calleeSaved y = true) (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [show reg m' y = reg m y from hS.1 y hy]
  exact h

section
variable {r : Run} [Kraken.Labels]

theorem eval_ptr0 (m : MachineData) (vars : Nat → BitVec 64) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (r.env m vars ret) = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast]
  rfl

/-- **A register the block sets to the frame's byte `o`.** -/
theorem regIs_ptr {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m vars ret) S m') {y : Reg64} {o : Nat} (h : S.reg y = some (.ptr 0 o)) :
    Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs
  rw [show reg m' y = _ from hm.regs y _ h, eval_ptr0]

/-- **A register the block sets to a literal.** -/
theorem regIs_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : Reg64}
    {c : Nat} (h : S.reg y = some (.lit c)) : Run.RegIs m' y (BitVec.ofNat 64 c) := by
  unfold Run.RegIs
  rw [show reg m' y = _ from hm.regs y _ h]
  rfl

/-- **A register the block keeps.** -/
theorem regIs_keep {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64} {v : BitVec 64}
    (h : S.reg y = some (.reg y)) (hv : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [show reg m' y = _ from hm.regs y _ h]
  exact hv

/-- RDX a literal `c < 2 ^ 64`: its value. -/
theorem rdx_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {c : Nat}
    (h : S.reg .rdx = some (.lit c)) (hc : c < 2 ^ 64) : (reg m' .rdx).toNat = c := by
  have := regIs_lit hm h
  unfold Run.RegIs at this
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-! ## Stored bytes -/

/-- The byte of a literal store. -/
theorem bytesAt_lit1 {m m₁ : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m (fun _ ↦ 0) ret) S m₁) {o v : Nat} (ho : o + 1 ≤ 16944)
    (hw : ∀ i < 1, findWrite 0 (o + i) S.mem = some (.lit v, i)) {bs : List UInt8}
    (hb : (List.range 1).map (byteOf (BitVec.ofNat 64 v)) = bs) : BytesAt m₁.dmem (r.off o) bs := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 1) (b := r.base) (sz := 16944) rfl ho hw
  rwa [show Sym.eval (r.env m (fun _ ↦ 0) ret) (.lit v) = BitVec.ofNat 64 v from rfl, hb] at this

/-- The 8 bytes of a literal store. -/
theorem bytesAt_lit8 {m m₁ : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m (fun _ ↦ 0) ret) S m₁) {o v : Nat} (ho : o + 8 ≤ 16944)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.lit v, i)) {bs : List UInt8}
    (hb : (List.range 8).map (byteOf (BitVec.ofNat 64 v)) = bs) : BytesAt m₁.dmem (r.off o) bs := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := r.base) (sz := 16944) rfl ho hw
  rwa [show Sym.eval (r.env m (fun _ ↦ 0) ret) (.lit v) = BitVec.ofNat 64 v from rfl, hb] at this

/-- The 4 bytes of a literal store. -/
theorem bytesAt_lit4 {m m₁ : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m (fun _ ↦ 0) ret) S m₁) {o v : Nat} (ho : o + 4 ≤ 16944)
    (hw : ∀ i < 4, findWrite 0 (o + i) S.mem = some (.lit v, i)) {bs : List UInt8}
    (hb : (List.range 4).map (byteOf (BitVec.ofNat 64 v)) = bs) : BytesAt m₁.dmem (r.off o) bs := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 4) (b := r.base) (sz := 16944) rfl ho hw
  rwa [show Sym.eval (r.env m (fun _ ↦ 0) ret) (.lit v) = BitVec.ofNat 64 v from rfl, hb] at this

/-- A register's 8 bytes stored. -/
theorem bytesAt_reg8 {m m₁ : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m (fun _ ↦ 0) ret) S m₁) {o : Nat} {y : Reg64} (ho : o + 8 ≤ 16944)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg y, i)) :
    BytesAt m₁.dmem (r.off o) (wordBytes (UInt64.ofBitVec (reg m y))) := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := r.base) (sz := 16944) rfl ho hw
  rwa [bytes_word] at this

end

/-- The low 4 bytes of a 32-bit truncation are the value's. -/
theorem bytes_trunc32 (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 x)) =
      (wordBytes (UInt64.ofBitVec x)).take 4 := by
  rw [← bytes_word, ← List.map_take, List.take_range, show min 4 8 = 4 from rfl]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  rw [byteOf_mod, byteOf_mod]
  congr 1
  simp only [UnOp.apply, toNat_ext, toNat_low]
  exact div_mod_256_of_mod (by simp [Width.bits]; omega)

section
variable {r : Run} [Kraken.Labels]

/-- A register's low 4 bytes stored (`movl`). -/
theorem bytesAt_trunc4 {m m₁ : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m (fun _ ↦ 0) ret) S m₁) {o : Nat} {y : Reg64} (ho : o + 4 ≤ 16944)
    (hw : ∀ i < 4, findWrite 0 (o + i) S.mem = some (.un .trunc .W32 (.reg y), i)) :
    BytesAt m₁.dmem (r.off o) ((wordBytes (UInt64.ofBitVec (reg m y))).take 4) := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 4) (b := r.base) (sz := 16944) rfl ho hw
  rwa [show Sym.eval (r.env m (fun _ ↦ 0) ret) (.un .trunc .W32 (.reg y)) =
    UnOp.apply .trunc .W32 (reg m y) from rfl, bytes_trunc32] at this

end

/-! ## Bytes of bytes -/

/-- `n` bytes from byte `k` of bytes in memory. -/
theorem bytesAt_drop_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (k n : Nat) (hk : k + n ≤ bs.length) :
    BytesAt d (a + BitVec.ofNat 64 k) ((bs.drop k).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [Sym.addr_add, h (k + i) (by omega)]
  simp [List.getElem_take, List.getElem_drop]

/-- The first `n` bytes of bytes in memory. -/
theorem bytesAt_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (n : Nat) (hn : n ≤ bs.length) : BytesAt d a (bs.take n) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [h i (by omega)]
  simp [List.getElem_take]

/-- Bytes in memory, two pieces. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by simp at hi; omega)
    rwa [Sym.addr_add, Nat.add_sub_cancel' (by omega)] at this

/-- The frame's bytes `xs` at `o`, `ys` right after. -/
theorem bytesAt_cat {r : Run} {d : DataMem} {o k o' : Nat} {xs ys : List UInt8}
    (hx : BytesAt d (r.off o) xs) (hl : xs.length = k) (ho : o + k = o')
    (hy : BytesAt d (r.off o') ys) : BytesAt d (r.off o) (xs ++ ys) :=
  bytesAt_append hx (by rw [Run.off_add, hl, ho]; exact hy)

/-! ## A hasher in the frame -/

/-- A hasher that has absorbed `x` at the frame's byte `a`. -/
abbrev HasherAt (r : Run) (m : MachineData) (a : Nat) (x : List UInt8) : Prop :=
  ∃ h, BytesAt m.dmem (r.off a) h ∧ Keccak.HasherHolds h x

theorem HasherAt.holds {r : Run} {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact hh

theorem HasherAt.holds_some {r : Run} {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : ∃ y, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) y :=
  ⟨x, h.holds⟩

end

end NativeRustcX64.SphincsVerifyProof.ForsKey
