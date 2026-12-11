module

public import NativeRustcX64.SphincsVerify.Digest.Keep
public import NativeRustcX64.SphincsVerify.Bswap

/-!
# Bytes a block copies (x86-64)

Where the newest write of each byte of `o .. o + n` in region `r` is a load of the bytes
`o' .. o' + n` of region `r'` (`copies`), they hold what those held (`copy`). A load may be a
two-byte move through a 16-bit register (`loadOf`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustcX64.Sym

@[expose] public section

/-- A written value that is a load: its region, offset and size (a two-byte one maybe moved
through a 16-bit register). -/
def loadOf : Sym → Option (Nat × Nat × Nat)
  | .load r off k => some (r, off, k)
  | .un .trunc .W16 (.un (.zext .W16) .W32 (.load r off 2)) => some (r, off, 2)
  | _ => none

/-- Byte `i` of region `r` is byte `u` of a load of `k` bytes at `off` of region `r'` that is byte
`o' + i` of it. -/
def copies (ws : List Write) (r o r' o' n : Nat) : Bool :=
  (List.range n).all fun i =>
    match findWrite r (o + i) ws with
    | some (v, u) =>
      match loadOf v with
      | some (r'', off, k) => r'' == r' && off + u == o' + i && decide (u < k) && decide (k ≤ 8)
      | none => false
    | none => false

end

public section

/-- A byte of a value moved through a 16-bit register. -/
theorem byteOf_trunc16 (x : BitVec 64) {u : Nat} (hu : u < 2) :
    byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)) u = byteOf x u := by
  have h : (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)).toNat = x.toNat % 2 ^ 16 := by
    simp [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    have := Nat.mod_lt x.toNat (show 65536 > 0 by decide)
    omega
  rw [byteOf_mod, byteOf_mod, h]
  congr 1
  exact div_mod_256_of_mod (N := 16) (by omega)

variable [Labels]

/-- The byte a copying write gives. -/
theorem byteOf_loadOf (env : Env) {v : Sym} {r off k u : Nat} (h : loadOf v = some (r, off, k))
    (hu : u < k) (hk : k ≤ 8) :
    byteOf (v.eval env) u = (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + u))).getD 0 := by
  unfold loadOf at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact byteOf_load hu hk
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Sym.eval]
    rw [byteOf_trunc16 _ hu, byteOf_load hu (by omega)]
  · cases h

/-- **Bytes stored from loads**: where the newest write of each byte of `o .. o + n` in region
`r` is a load of the bytes `o' .. o' + n` of region `r'` (`copies`), they hold what those held. -/
theorem copy {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o r' o' n : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + n ≤ sz) (hc : copies S.mem r o r' o' n = true)
    {bs : List UInt8} (hl : bs.length = n)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr (hl ▸ hi))
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  split at hc
  · rename_i v u hf
    split at hc
    · rename_i r'' off k hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hoff⟩, hu⟩, hk⟩ := hc
      rw [hf]
      simp only [Option.some.injEq]
      rw [byteOf_loadOf env hv hu hk, hoff, ← addr_add, h i hi]
      rfl
    · cases hc
  · cases hc

end

end NativeRustcX64.SphincsVerifyProof.Digest
