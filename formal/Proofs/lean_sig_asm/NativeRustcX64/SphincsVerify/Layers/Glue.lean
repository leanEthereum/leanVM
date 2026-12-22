module

public import NativeRustcX64.SphincsVerify.Layers.State
public import NativeRustcX64.SphincsVerify.Calls
public import NativeRustcX64.SphincsVerify.Bswap
public import NativeRustcX64.LayerRead.Glue

/-!
# What the layers' proofs share (x86-64)

Bytes a block stored, read back in the frame: copied from loads (`copies`, `copy`), a literal or a
value stored whole (`holdsLit`, `bytesAt_lit`, `holdsVal`, `bytesAt_val`), the low four bytes of a
value (`holdsLow`, `Low4`, `bytesAt_low`). The registers a block keeps (`keepsRegs`), a pointer
into the frame (`eval_base`, `regIs_ptr0`), and a callee-saved register after a call (`regIs_saved`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The first byte loaded of a load that was written: byte `i` of region `r` holds the byte at
`o' + i` of region `r'` that a load read. -/
def copies (ws : List Write) (r o r' o' n : Nat) : Bool :=
  (List.range n).all fun i =>
    match findWrite r (o + i) ws with
    | some (.load r'' off k, u) => r'' == r' && off + u == o' + i && decide (u < k) && decide (k ≤ 8)
    | some (.un .trunc .W16 (.un (.zext .W16) .W32 (.load r'' off 2)), u) =>
      r'' == r' && off + u == o' + i && decide (u < 2)
    | _ => false

/-- The 8 bytes at `o` of region `r` are the literal `c`, stored whole. -/
def holdsLit (ws : List Write) (r o c : Nat) : Bool :=
  (List.range 8).all fun i ↦ findWrite r (o + i) ws == some (.lit c, i)

/-- The 8 bytes at `o` of region `r` are the value `v`, stored whole. -/
def holdsVal (ws : List Write) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i ↦ findWrite r (o + i) ws == some (v, i)

/-- The 4 bytes at `o` of region `r` are the low bytes of `v`. -/
def holdsLow (ws : List Write) (r o : Nat) (v : Sym) : Bool :=
  (List.range 4).all fun i => findWrite r (o + i) ws == some (v, i)

/-- The low 4 bytes of `v` are `bs`. -/
def Low4 (v : BitVec 64) (bs : List UInt8) : Prop := bs.length = 4 ∧ ∀ t < 4, byteOf v t = bs.getD t 0

/-- `S` keeps `S₀`'s registers `rs`, which `S₀` knows. -/
def keepsRegs (rs : List Reg64) (S₀ S : SState) : Bool :=
  rs.all fun x => (S₀.reg x).isSome && S.reg x == S₀.reg x

theorem byteOf_trunc16_zext (v : BitVec 64) {u : Nat} (hu : u < 2) :
    byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 v)) u = byteOf v u := by
  apply byteOf_eq_of_getLsbD
  intro j hj
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.getLsbD_setWidth]
  simp only [show 8 * u + j < 16 by omega, show 8 * u + j < 32 by omega,
    show 8 * u + j < 64 by omega, decide_true, Bool.true_and]

theorem getElem_wordBytes' (v : BitVec 64) {i : Nat} (hi : i < (wordBytes (UInt64.ofBitVec v)).length) :
    (wordBytes (UInt64.ofBitVec v))[i] = byteOf v i := by
  have h := regBytes_eq_wordBytes v
  have hl : i < (regBytes v).length := by rw [h]; exact hi
  simp only [← h, regBytes, List.getElem_map, List.getElem_range]

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- **Bytes stored from loads**. -/
theorem copy (hm : Match env S m) {r o r' o' n : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + n ≤ sz) (hc : copies S.mem r o r' o' n = true)
    {bs : List UInt8} (hl : bs.length = n)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr (hl ▸ hi))
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  split at hc
  · rename_i r'' off k u hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, hoff⟩, hu⟩, hk⟩ := hc
    rw [hf]
    simp only [Sym.eval, Option.some.injEq]
    rw [byteOf_load hu hk, hoff, ← addr_add, h i hi]
    rfl
  · rename_i r'' off u hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, hoff⟩, hu⟩ := hc
    rw [hf]
    simp only [Sym.eval, Option.some.injEq]
    rw [byteOf_trunc16_zext _ hu, byteOf_load hu (by decide), hoff, ← addr_add, h i hi]
    rfl
  · cases hc

/-- **A literal stored whole**: its bytes. -/
theorem bytesAt_lit (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + 8 ≤ sz) {c : Nat}
    (hc : holdsLit S.mem r o c = true) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) (wordBytes (UInt64.ofNat c)) := by
  intro i hi
  have hi8 : i < 8 := by rwa [length_wordBytes] at hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi8)
  rw [beq_iff_eq] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc]
  simp only [Option.some.injEq, Sym.eval]
  exact (getElem_wordBytes' (BitVec.ofNat 64 c) hi).symm

/-- **A value stored whole**: its bytes. -/
theorem bytesAt_val (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hc : holdsVal S.mem r o v = true) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) (wordBytes (UInt64.ofBitVec (v.eval env))) := by
  intro i hi
  have hi8 : i < 8 := by rwa [length_wordBytes] at hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi8)
  rw [beq_iff_eq] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc]
  simp only [Option.some.injEq]
  exact (getElem_wordBytes' (v.eval env) hi).symm

/-- **The low 4 bytes of a value stored**. -/
theorem bytesAt_low (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + 4 ≤ sz) {v : Sym}
    (hc : holdsLow S.mem r o v = true) {bs : List UInt8} (hv : Low4 (v.eval env) bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hi4 : i < 4 := by rw [hv.1] at hi; exact hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi4)
  rw [beq_iff_eq] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc]
  simp only [Option.some.injEq]
  rw [hv.2 i hi4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem keepsRegs_regs {rs : List Reg64} {S₀ S' : SState} {m m' : MachineData}
    (hm : Match env S₀ m) (hm' : Match env S' m') (h : keepsRegs rs S₀ S' = true) :
    ∀ x ∈ rs, m'.regs.get64 x = m.regs.get64 x := by
  simp only [keepsRegs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro x hx
  obtain ⟨hs, he⟩ := h x hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Match.reg_eq hm hm' hv (he.trans hv)

end

/-- A region pointer's value. -/
theorem eval_ptr [Kraken.Labels] {env : Env} {i : Nat} {b : BitVec 64} {n : Nat}
    (h : env.regions[i]? = some (b, n)) (o : Int) :
    Sym.eval env (.ptr i o) = b + BitVec.ofInt 64 o := by
  show Env.base env i + _ = _
  rw [Env.base_eq h]

/-- A pointer into the frame. -/
theorem eval_base [Kraken.Labels] (r : Run) {env : Env} {i n : Nat} (h : env.regions[i]? = some (r.base, n))
    (o : Nat) : Sym.eval env (.ptr i (o : Int)) = r.off o := by
  rw [eval_ptr h, BitVec.ofInt_natCast]
  rfl

/-- A register holding a pointer into the frame after a block. -/
theorem regIs_ptr0 [Kraken.Labels] (r : Run) {env : Env} {m' : MachineData} {S : SState} {n : Nat}
    (hb : env.regions[0]? = some (r.base, n)) (hm : Match env S m') {y : Reg64} {o : Nat}
    (h : S.reg y = some (.ptr 0 o)) : Run.RegIs m' y (r.off o) :=
  (hm.regs y _ h).trans (eval_base r hb o)

/-- A callee-saved register after a call. -/
theorem regIs_saved [Kraken.Labels] {m₁ m₂ : MachineData} (hS : Saved m₁ m₂) {x : Reg64}
    (hx : calleeSaved x = true) {v : BitVec 64} (h : Run.RegIs m₁ x v) : Run.RegIs m₂ x v :=
  (hS.1 x hx).trans h

end

end NativeRustcX64.SphincsVerifyProof.Layers
