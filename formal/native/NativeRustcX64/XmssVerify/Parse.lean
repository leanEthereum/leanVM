module

public import NativeRustcX64.XmssVerify.Head
public import NativeRustcX64.XmssVerify.Model

/-!
# `xmss_verify`: the prologue and parsing the signature (x86-64)

Block 0 from the entry: the callee-saved registers pushed, the frame allocated, the key's 32 bytes
copied from RDI to the frame at `40`, the leaf index loaded from the signature's first four bytes
into R13, a slice descriptor `(signature + 4, 2400)` stored at `136`, then `LayerSignature::read`
called for the bottom layer, reading the caller's signature bytes. Block 1 reads the top layer
from the updated slice. The message pointer stays in RBX, the public parameter's in RBP.
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym LeanVM.Protocol.KeccakHash NativeRustc.Xmss

set_option Elab.async false

@[expose] public section

/-- At block 2: the key, the leaf index and the layers in the frame; the message still the
caller's, at RBX. -/
structure Parsed (w : Inputs) (m₀ m : MachineData) : Prop where
  common : Common m₀ m
  rsp : rspOf m = ad m₀ (fr + 24)
  rbp : reg m .rbp = ad m₀ (fr + 56)
  r12 : reg m .r12 = ad m₀ (fr + 908)
  r13 : reg m .r13 = (w8 w).toBitVec
  rbx : reg m .rbx = reg m₀ .rsi
  pk : BytesAt m.dmem (ad m₀ (fr + 40)) (pkB w)
  bottom : BytesAt m.dmem (ad m₀ (fr + 908)) (bottomL w).memBytes
  top : BytesAt m.dmem (ad m₀ (fr + 2108)) (topL w).memBytes

end

public section

theorem st0_facts : (after b0 st0).reg .rdi = some (.ptr 0 908) ∧
    (after b0 st0).reg .rsi = some (.ptr 0 136) ∧
    (after b0 st0).reg .rsp = some (.ptr 0 16) ∧ (after b0 st0).reg .r15 = some (.ptr 0 136) ∧
    (after b0 st0).reg .rbp = some (.ptr 0 56) ∧
    (after b0 st0).reg .r12 = some (.ptr 0 908) ∧ (after b0 st0).reg .r13 = some (.load 2 0 4) ∧
    (after b0 st0).reg .rbx = some (.reg .rsi) ∧
    writesBelow (after b0 st0) [(0, 3360)] = true := by decide +kernel

theorem st0_save : ∀ j < 6, ∀ t < 8,
    findWrite 0 (3312 + 8 * j + t) (after b0 st0).mem = some (.reg (saveRegs.getD j .rax), t) := by
  decide +kernel

theorem st0_pk : ∀ t < 32,
    findWrite 0 (40 + t) (after b0 st0).mem = some (.load 1 (8 * (t / 8)) 8, t % 8) := by
  decide +kernel

theorem st0_cursor : ∀ u < 8,
    findWrite 0 (136 + u) (after b0 st0).mem = some (.ptr 2 4, u) := by decide +kernel
theorem st0_length : ∀ u < 8,
    findWrite 0 (144 + u) (after b0 st0).mem = some (.lit 2400, u) := by decide +kernel

theorem st1_facts : (after b1 st1).reg .rdi = some (.ptr 0 2108) ∧
    (after b1 st1).reg .rsi = some (.ptr 0 136) ∧
    (after b1 st1).reg .rsp = some (.ptr 0 16) ∧
    (∀ r ∈ [Reg64.rbp, .r12, .r13, .rbx], (after b1 st1).reg r = some (.reg r)) ∧
    writesBelow (after b1 st1) [(0, 24)] = true := by decide +kernel

/-! ## Bytes -/

theorem length_slice {bs : List UInt8} {o : Nat} (h : o + 16 ≤ bs.length) :
    (NativeRustc.slice bs o 16).length = 16 := by
  simp [NativeRustc.slice]; omega

theorem length_memBytes {bs : List UInt8} {c : Nat} (h : c + 1200 ≤ bs.length) :
    (takeLayer bs c).1.memBytes.length = 1200 := by
  simp only [LayerSignature.memBytes, takeLayer, List.length_append, List.length_flatten,
    List.map_map]
  have hs : ∀ n o, n * 16 + o ≤ 1200 → ((List.range n).map
      (List.length ∘ fun i => NativeRustc.slice bs (c + o + 16 * i) 16)).sum = 16 * n := by
    intro n o hno
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp [length_slice (show c + o + 16 * n + 16 ≤ bs.length by omega)]
      omega
  have h1 := hs 16 944 (by omega)
  have h2 := hs 58 16 (by omega)
  simp only [Function.comp_def] at h1 h2 ⊢
  rw [h1, h2, length_slice (by omega)]

theorem leNat_wordBytes (x : UInt64) : NativeRustc.leNat (wordBytes x) = x.toNat := by
  have h := regBytes_eq_wordBytes x.toBitVec
  rw [show UInt64.ofBitVec x.toBitVec = x from rfl] at h
  rw [← h, leNat_eq_ofBytes]
  have := Sym.ofBytes_byteOf x.toBitVec 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [Sym.ofBytes_natCast] at this
  unfold regBytes
  rw [Int.ofNat.inj this, Nat.mod_eq_of_lt x.toBitVec.isLt]
  rfl

/-- Reading a layer from a bounded view gives the layer at the corresponding original offset. -/
theorem takeLayer_slice (bs : List UInt8) (c : Nat) :
    (takeLayer (NativeRustc.slice bs c 1200) 0).1 = (takeLayer bs c).1 := by
  have hs (o : Nat) (ho : o + 16 ≤ 1200) :
      NativeRustc.slice (NativeRustc.slice bs c 1200) o 16 =
        NativeRustc.slice bs (c + o) 16 := by
    simp only [NativeRustc.slice, List.drop_take, List.drop_drop, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  simp only [takeLayer, Nat.zero_add]
  congr 1
  · simpa using hs 0 (by omega)
  · apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    simpa [Nat.add_assoc] using hs (16 + 16 * j) (by omega)
  · apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    simpa [Nat.add_assoc] using hs (944 + 16 * j) (by omega)

/-- A byte view of a mapped signature slice. -/
theorem bytesOf_slice {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) {c n : Nat} (hc : c + n ≤ bs.length) :
    bytesOf d (a + BitVec.ofNat 64 c) n = NativeRustc.slice bs c n := by
  have hb : BytesAt d (a + BitVec.ofNat 64 c) (NativeRustc.slice bs c n) := by
    intro i hi
    simp only [NativeRustc.slice, List.length_take, List.length_drop] at hi
    rw [addr_add_addr, h (c + i) (by omega)]
    simp [NativeRustc.slice]
  have hl : (NativeRustc.slice bs c n).length = n := by
    simp [NativeRustc.slice]
    omega
  simpa [hl] using hb.bytesOf

section
variable [Labels] {w : Inputs} {m₀ m : MachineData}

/-- A byte of the frame region from RSP on is outside a callee's stack. -/
theorem not_stack (P : Pre w m₀) {q n x : Nat} (h : rspOf m = ad m₀ (fr + q))
    (hn : n ≤ fr + q) (hq : q ≤ x) (hx : x < 3368) :
    ¬InRange (stackBelow m n) n (ad m₀ (fr + x)) := by
  rw [stackBelow_at h hn]
  exact P.not_inRange_ad (by fro) (by fro) (by omega)

end

end

end NativeRustcX64.Xmss.XmssVerify
