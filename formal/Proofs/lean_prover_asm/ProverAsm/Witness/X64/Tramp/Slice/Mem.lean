module

public import ProverAsm.Witness.X64.Tramp.Slice.GatherLoop
public import ProverAsm.Runtime.Bytes

/-!
# Words of memory for the slice

`word` (`Elf.X64.Sym.Cfg.Frame`, the executor's) and `wordOf` (the runtime statement's) agree on
mapped bytes (`word_eq_wordOf`, `wordAt_of_word`); a word is kept where its bytes are
(`word_same`); two ranges whose bytes do not meet are apart (`apart_of_bytes`); and the gather's rows
are the model's input lanes (`rowW_eq`).
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Witness (inputLane)

public section

theorem natOfBytes_append (l : List UInt8) (x : UInt8) :
    Nat.ofBytes (l ++ [x]) = Nat.ofBytes l + x.toNat * 256 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofBytes]
  | cons b l ih =>
    simp only [Nat.ofBytes, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, List.length_cons, Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega

theorem natOfBytes_map_range (g : Nat → UInt8) (n : Nat) :
    Nat.ofBytes ((List.range n).map g) = ((List.range n).map fun i ↦ (g i).toNat * 256 ^ i).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      natOfBytes_append, ih, List.sum_append, List.length_map, List.length_range]
    simp

/-- **`word` is `wordOf`** on mapped bytes. -/
theorem word_eq_wordOf {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (wordOf d a 8) := by
  rw [word, loadInt_of_get? d a 8 (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) (fun i hi ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi); rw [hb]; rfl), Option.getD_some,
    ofBytes_natCast, natOfBytes_map_range, BitVec.ofInt_natCast, wordOf]

theorem wordOf_lt8 (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  unfold wordOf
  have : ∀ n, ((List.range n).map fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum
      < 256 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.pow_succ]
      have h1 : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
        Nat.mul_le_mul_right _ (by have := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0); omega)
      generalize 256 ^ n = X at *
      omega
  exact this 8

/-- **A word as `WordAt`.** -/
theorem wordAt_of_word {d : DataMem} {a v : BitVec 64} (h : Mapped d a 8) (hw : word d a = v) :
    WordAt d a 8 v.toNat := by
  refine ⟨h, ?_⟩
  rw [← hw, word_eq_wordOf h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt8 _ _)]

/-- **A word is kept** where its 8 bytes are. -/
theorem word_same {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R) {a : BitVec 64}
    (h : ∀ i < 8, ¬ R (a + BitVec.ofNat 64 i)) : word d' a = word d a :=
  word_congr fun i hi ↦ hs _ (h i hi)

theorem inRange_of_toNat {a p : BitVec 64} {n : Nat} (h1 : a.toNat ≤ p.toNat)
    (h2 : p.toNat < a.toNat + n) : InRange a n p := by
  simp only [InRange, BitVec.toNat_sub]
  have := p.isLt
  rw [show 2 ^ 64 - a.toNat + p.toNat = (p.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Ranges whose bytes do not meet are apart**, neither empty. -/
theorem apart_of_bytes {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) : Apart b n' a n := by
  simp only [Apart]
  refine Classical.byContradiction fun hc ↦ ?_
  rcases Nat.lt_or_ge b.toNat a.toNat with hlt | hge
  · refine h (a.toNat - b.toNat) (by omega) (inRange_of_toNat ?_ ?_) <;>
      rw [toNat_add_ofNat' (by omega)] <;> omega
  · refine h 0 (by omega) (inRange_of_toNat ?_ ?_) <;>
      rw [toNat_add_ofNat' (by omega)] <;> omega

/-- **An instance's lane in the model**: lane `l` of instance `k` of the inputs read at `inp`. -/
theorem inputLane_decode (inp : BitVec 64) (nr : Nat) (d : DataMem) (k : Nat) {l : Nat} (hl : l < 25) :
    inputLane (decodeInputs inp nr d) k l =
      if k < nr then UInt64.ofNat (wordOf d (inp + BitVec.ofNat 64 (8 * (25 * k + l))) 8) else 0 := by
  unfold inputLane decodeInputs
  split
  · rename_i hk
    simp [hk, LeanVM.Semantics.Keccak.lane, Array.getD, hl]
  · rename_i hk
    simp [hk]

/-- **The gather's rows are the model's lanes**: row `c` from instance `64 w` at lane `l`. -/
theorem rowW_eq {d : DataMem} {inp : BitVec 64} {nr : Nat} (hm : Mapped d inp (200 * nr))
    {w l c : Nat} (hl : l < 25) :
    rowW d inp nr (64 * w) (8 * l) c = (inputLane (decodeInputs inp nr d) (64 * w + c) l).toBitVec := by
  rw [rowW, inputLane_decode inp nr d _ hl]
  split
  · rename_i hk
    rw [show 200 * (64 * w + c) + 8 * l = 8 * (25 * (64 * w + c) + l) by omega,
      word_eq_wordOf (fun i hi ↦ by
        rw [add_ofNat_add]; exact hm _ (by omega))]
    rfl
  · rfl

end

end ProverAsm.Witness.X64.Tramp.Slice
