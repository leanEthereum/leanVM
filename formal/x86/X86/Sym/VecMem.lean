module

public import Kraken.Mem
public import X86.Sym.Basic
import all Kraken.Mem

/-!
# Vector registers and accesses as 64-bit lanes

Kraken reads and writes a vector of 16 or 32 bytes as one `Mem.loadInt` or `Mem.storeInt`; the symbolic executor
does it as two or four of 8 bytes (`SState.vload`, `SState.vstore`). `loadInt_add` and `storeInt_add` split an access
in two. `get512_set512_self` and `get512_set512_ne`: a write to a vector register.
-/

namespace X86.Sym

public section

open Std

/-! ## Memory accesses in two parts -/

theorem loadBytes_add {w : Nat} (m : Mem w) (a : BitVec w) (n k : Nat) :
    Mem.loadBytes m a (n + k) = (do
      let l1 ← Mem.loadBytes m a n
      let l2 ← Mem.loadBytes m (a + BitVec.ofNat w n) k
      pure (l1 ++ l2)) := by
  unfold Mem.loadBytes
  rw [List.range_add, List.map_append, List.mapM_append, List.map_map]
  have : ((fun i => m.get? (a + BitVec.ofNat w i)) ∘ (n + ·)) =
      fun i => m.get? (a + BitVec.ofNat w n + BitVec.ofNat w i) := by
    funext i
    simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]
  rw [this]

theorem length_of_mapM_id {α : Type} : ∀ {xs : List (Option α)} {r : List α}, xs.mapM id = some r →
    r.length = xs.length
  | [], r, h => by simp at h; subst h; rfl
  | x :: xs, r, h => by
    simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [length_of_mapM_id hys]

/-- **A load of `n + k` bytes** is the load of the first `n` and the load of the `k` after them, the second worth
`256 ^ n` times its value. -/
theorem loadInt_add {w : Nat} (m : Mem w) (a : BitVec w) (n k : Nat) {x y : Int}
    (hx : Mem.loadInt m a n = some x) (hy : Mem.loadInt m (a + BitVec.ofNat w n) k = some y) :
    Mem.loadInt m a (n + k) = some (x + 256 ^ n * y) := by
  unfold Mem.loadInt at hx hy ⊢
  obtain ⟨l1, h1, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨l2, h2, rfl⟩ := Option.map_eq_some_iff.mp hy
  have hlen : l1.length = n := by simpa using length_of_mapM_id h1
  rw [loadBytes_add, h1, h2]
  simp [Int.ofBytes_append, hlen]

theorem toBytes_add (n k : Nat) (v : Int) :
    Int.toBytes (n + k) v = Int.toBytes n v ++ Int.toBytes k (v / 256 ^ n) := by
  induction n generalizing v with
  | zero => simp [Int.toBytes]
  | succ n ih =>
    rw [Nat.add_right_comm]
    show Int.toBytes (n + k + 1) v = _
    simp only [Int.toBytes, ih, List.cons_append]
    congr 2
    rw [Int.ediv_ediv, Int.pow_succ, Int.mul_comm]
    simp

/-- **A store of `n + k` bytes** is the store of the first `n` bytes of the value and then of the `k` after them. -/
theorem storeInt_add {w : Nat} (m : Mem w) (a : BitVec w) (n k : Nat) (v : Int) (h : n + k ≤ 2 ^ w) :
    Mem.storeInt m a (n + k) v =
      Mem.storeInt (Mem.storeInt m a n v) (a + BitVec.ofNat w n) k (v / 256 ^ n) := by
  unfold Mem.storeInt Mem.storeBytes
  rw [toBytes_add, List.At_append _ _ _ (by simp [Int.toBytes_length]; omega), Int.toBytes_length]
  apply ExtHashMap.ext_getElem?
  intro p
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union, Option.or_assoc]

/-! ## Vector registers -/

theorem get512_set512_self (s : RegZmms) (r : RegMm) (v : BitVec 512) : (s.set512 r v).get512 r = v := by
  cases r <;> rfl

theorem get512_set512_ne (s : RegZmms) {r r' : RegMm} (v : BitVec 512) (h : r ≠ r') :
    (s.set512 r v).get512 r' = s.get512 r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

end

end X86.Sym
