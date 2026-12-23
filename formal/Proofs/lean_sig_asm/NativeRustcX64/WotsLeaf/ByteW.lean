module

public import NativeRustcX64.InlineTh.ByteNF
public import NativeRustcX64.WotsLeaf.Load

/-!
# The bytes of the executor's assembled words (x86-64)

`wsym f v t` reads byte `t` of the symbolic value `v` as a byte of the environment's memory, a
region and an offset: a load's byte, a byte of a two-byte zero-extended load, a byte of
`bytes s n`, a byte of the executor's assembly of bytes (a byte plus the rest shifted left by 8).
It is sound (`byteOf_eval_of_wsym`): the byte of `v`'s value is the memory's byte there
(`InlineTh.memAt`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.InlineTh

@[expose] public section

/-- **Byte `t` of `v`** as a byte of memory, where `v`'s form gives it (at most `f` nested
operations). -/
def wsym : Nat → Sym → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | f + 1, v, t =>
    match v with
    | .load r off n => if t < n ∧ n ≤ 8 then some (r, off + t) else none
    | .un .trunc .W16 (.un (.zext .W16) .W32 (.load r off 2)) =>
      if t < 2 then some (r, off + t) else none
    | .bin .add .W64 a (.bin .shl .W64 b (.lit 8)) =>
      if isByte a then
        if t = 0 then wsym f a 0 else if t < 8 then wsym f b (t - 1) else none
      else none
    | .un (.bytes s n) _ a => if t < n ∧ s + t < 8 then wsym f a (s + t) else none
    | _ => none

/-- **`wsym` is sound**: byte `t` of `v`'s value is the memory's byte it names. -/
theorem byteOf_eval_of_wsym [Labels] {env : Env} :
    ∀ (f : Nat) (v : Sym) (t r o : Nat), wsym f v t = some (r, o) →
      byteOf (v.eval env) t = memAt env r o
  | 0, _, _, _, _, h => by simp [wsym] at h
  | f + 1, v, t, r, o, h => by
    match v, h with
    | .load r' off n, hv =>
      simp only [wsym] at hv
      split at hv
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        show byteOf (env.load r' off n) t = _
        rw [byteOf_load hc.1 hc.2]
        rfl
      · cases hv
    | .un .trunc .W16 (.un (.zext .W16) .W32 (.load r' off 2)), hv =>
      simp only [wsym] at hv
      split at hv
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        show byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 (env.load r' off 2))) t = _
        rw [bytes_tz .W16 (by native_decide) _ (by simpa [Width.bytes] using hc), byteOf_load hc (by native_decide)]
        rfl
      · cases hv
    | .bin .add .W64 a (.bin .shl .W64 b (.lit 8)), hv =>
      simp only [wsym] at hv
      split at hv
      · rename_i hab
        show byteOf (BinOp.apply .add .W64 (a.eval env)
          (BinOp.apply .shl .W64 (b.eval env) (BitVec.ofNat 64 8))) t = _
        simp only [BinOp.apply, low_W64, ext_W64, shiftCount_8]
        split at hv
        · subst t
          rw [byteOf_add_shift _ _ (lt256_of_isByte hab) (by omega), Hasher.ite_pos' rfl]
          exact byteOf_eval_of_wsym f a 0 r o hv
        · split at hv
          · rename_i h0 ht
            rw [byteOf_add_shift _ _ (lt256_of_isByte hab) ht, Hasher.ite_neg' h0]
            exact byteOf_eval_of_wsym f b (t - 1) r o hv
          · cases hv
      · cases hv
    | .un (.bytes s n) w a, hv =>
      simp only [wsym] at hv
      split at hv
      · rename_i hc
        show byteOf (UnOp.apply (.bytes s n) w (a.eval env)) t = _
        simp only [UnOp.apply]
        rw [byteOf_bytesOf _ hc.1 hc.2]
        exact byteOf_eval_of_wsym f a (s + t) r o hv
      · cases hv

end

end NativeRustcX64.WotsLeafProof
