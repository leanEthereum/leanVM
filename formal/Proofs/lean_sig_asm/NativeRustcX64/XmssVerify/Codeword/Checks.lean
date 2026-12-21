module

public import NativeRustcX64.XmssVerify.Codeword.Digits

/-!
# The digit sum, `b8`

`b8` loads the 80 digits the loop stored at `2736` one byte at a time (`movzbl`, `zbS`), adds
them in a tree of 64-bit sums into R14, keeps many of the loaded bytes as words in the frame's
slots below `1104`, stores the sum as a word at `640`, and compares it with `160`. The tree's
shape is the compiler's: `sumLeaves` reads its leaves, and a tree whose leaves are the 80 bytes
in any order, over bytes that load as the list `L`, is the number `L`'s sum
(`eval_sumTree`). That the sum is not `160` is the branch's condition (`eval_sumCond`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustcX64.Sym

@[expose] public section

/-- The leaves of a sum of zero-extended bytes (`zbS`): the frame's offsets, in the tree's order. -/
def sumLeaves : Sym → Option (List Nat)
  | .un (.zext .W8) .W32 (.load 0 k 1) => some [k]
  | .bin .add .W64 a b =>
    match sumLeaves a, sumLeaves b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | _ => none

end

public section

/-- **A loaded byte, zero-extended** (`movzbl`): its number. -/
theorem zbS_eval [Kraken.Labels] (env : Env) (k : Nat) {b : UInt8}
    (hb : env.load 0 k 1 = BitVec.ofNat 64 b.toNat) :
    (zbS k).eval env = BitVec.ofNat 64 b.toNat := by
  have := b.toNat_lt
  simp only [zbS, Sym.eval, UnOp.apply, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_ext, BitVec.toNat_setWidth, toNat_low, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **A sum of loaded bytes**: the 64-bit sum of the tree's leaves, each the number `f k`. -/
theorem eval_sumLeaves [Kraken.Labels] (env : Env) (f : Nat → Nat) :
    ∀ (t : Sym) (ks : List Nat), sumLeaves t = some ks →
      (∀ k ∈ ks, (zbS k).eval env = BitVec.ofNat 64 (f k)) →
      t.eval env = BitVec.ofNat 64 (ks.map f).sum
  | .un (.zext .W8) .W32 (.load 0 k 1), ks, h, hf => by
    simp only [sumLeaves, Option.some.injEq] at h
    subst h
    exact hf k (by simp)
  | .bin .add .W64 a b, ks, h, hf => by
    simp only [sumLeaves] at h
    split at h
    · rename_i x y hx hy
      cases h
      have ha := eval_sumLeaves env f a x hx fun k hk ↦ hf k (by simp [hk])
      have hb := eval_sumLeaves env f b y hy fun k hk ↦ hf k (by simp [hk])
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb, List.map_append,
        List.sum_append, BitVec.ofNat_add]
    · cases h
  | .lit _, _, h, _ => by simp [sumLeaves] at h
  | .reg _, _, h, _ => by simp [sumLeaves] at h
  | .var _, _, h, _ => by simp [sumLeaves] at h
  | .ptr _ _, _, h, _ => by simp [sumLeaves] at h
  | .label _, _, h, _ => by simp [sumLeaves] at h
  | .gotSlot _, _, h, _ => by simp [sumLeaves] at h
  | .load _ _ _, _, h, _ => by simp [sumLeaves] at h
  | .loadx _ _ _ _, _, h, _ => by simp [sumLeaves] at h
  | .retAddr, _, h, _ => by simp [sumLeaves] at h
  | .tern _ _ _ _ _, _, h, _ => by simp [sumLeaves] at h
  | .ite _ _ _, _, h, _ => by simp [sumLeaves] at h

/-- **A digit stored by `b9`**: the byte loaded from `k`, truncated to a byte. -/
theorem byteOf_trunc [Kraken.Labels] (env : Env) (k : Nat) {b : UInt8}
    (hb : env.load 0 k 1 = BitVec.ofNat 64 b.toNat) :
    byteOf ((Sym.un .trunc .W8 (zbS k)).eval env) 0 = b := by
  have := b.toNat_lt
  apply UInt8.toNat_inj.mp
  simp only [Sym.eval, UnOp.apply, zbS_eval env k hb, byteOf, Nat.pow_zero, Nat.mul_zero,
    Nat.div_one, UInt8.toNat_ofNat', toNat_ext, toNat_low,
    BitVec.toNat_ofNat, Width.bits]
  omega

/-- The numbers of a list of 80 bytes, summed over the offsets `s .. s + 80` they are at. -/
theorem sum_range'_getD (L : List UInt8) (hL : L.length = 80) (s : Nat) :
    ((List.range' s 80).map fun k ↦ (L.getD (k - s) 0).toNat).sum = (L.map UInt8.toNat).sum := by
  congr 1
  apply List.ext_getElem
  · simp [hL]
  · intro i h1 h2
    simp only [List.length_map, List.length_range'] at h1
    simp [List.getElem_range', List.getD_eq_getElem?_getD, hL, h1]

/-- **The sum over the digit bytes**: a tree whose leaves are the 80 bytes at `2736 ..` in some
order (`isPerm`), over bytes that load as `L`, is the 64-bit number `L`'s sum. -/
theorem eval_sumTree [Kraken.Labels] (env : Env) {t : Sym} {ks : List Nat} (L : List UInt8)
    (hL : L.length = 80) (ht : sumLeaves t = some ks)
    (hp : ks.isPerm (List.range' 2736 80) = true)
    (hb : ∀ i < 80, env.load 0 (2736 + i) 1 = BitVec.ofNat 64 (L.getD i 0).toNat) :
    t.eval env = BitVec.ofNat 64 (L.map UInt8.toNat).sum := by
  have hperm := List.isPerm_iff.mp hp
  have hf : ∀ k ∈ ks, (zbS k).eval env = BitVec.ofNat 64 ((fun k ↦ (L.getD (k - 2736) 0).toNat) k) := by
    intro k hk
    have hk' := hperm.subset hk
    simp only [List.mem_range'_1] at hk'
    have := hb (k - 2736) (by omega)
    rw [show 2736 + (k - 2736) = k by omega] at this
    exact zbS_eval env k this
  rw [eval_sumLeaves env _ t ks ht hf, (hperm.map _).sum_nat, sum_range'_getD L hL]

/-- A byte list's sum is at most `255` a byte. -/
theorem sum_le (L : List UInt8) : (L.map UInt8.toNat).sum ≤ 255 * L.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have := b.toNat_lt
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The sum of 80 bytes' numbers is below `2 ^ 64`. -/
theorem sum_lt (L : List UInt8) (hL : L.length = 80) : (L.map UInt8.toNat).sum < 2 ^ 64 := by
  have := sum_le L
  rw [hL] at this
  omega

/-- **`b8`'s branch**: the sum of the digit bytes `L` is not `160`. -/
theorem eval_sumCond [Kraken.Labels] (env : Env) {t : Sym} (L : List UInt8) (hL : L.length = 80)
    (h : t.eval env = BitVec.ofNat 64 (L.map UInt8.toNat).sum) :
    (SBool.not (.cmp .eq .W64 t (.lit 160))).eval env = !((L.map UInt8.toNat).sum == 160) := by
  have hlt := sum_lt L hL
  simp only [SBool.eval, CmpOp.apply, Sym.eval, h, low_W64]
  refine congrArg Bool.not ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro he
    rw [he]

end

end NativeRustcX64.XmssVerifyProof.Codeword
