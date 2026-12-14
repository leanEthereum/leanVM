module

public import Statement.LeanSphincs
public import LeanSphincs.Scheme.Shake
import all Batteries.Data.List.Basic

/-!
# The statement's hashes are the proof's

Keccak-256 and SHAKE256 over a permutation `π`, as the statement computes them
(`LeanVM.Protocol.KeccakHash.keccak256With`, `HashSig.OverPermutation.shake256`), are the sponges of
`LeanSphincs/Scheme/` over the same `π`, in any monad (`keccak_eq`, `shake_eq`); and the statement's
`Sphincs.chunks` is Batteries' `List.toChunks` at a positive size (`chunks_eq_toChunks`).
-/

@[expose] public section

namespace Sphincs.Hashes

open LeanVM.Semantics (KeccakState)

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-! ## Keccak-256 -/

theorem absorbBlockWith_eq (state : KeccakState) (block : List UInt8) :
    LeanVM.Protocol.KeccakHash.absorbBlockWith π state block =
      leanSphincs.Keccak.absorbBlockWith π state block := rfl

theorem absorbWith_eq : ∀ (blocks : Nat) (state : KeccakState) (data : List UInt8),
    LeanVM.Protocol.KeccakHash.absorbWith π blocks state data =
      leanSphincs.Keccak.absorbWith π leanSphincs.Keccak.padFirst blocks state data
  | 0, _, _ => rfl
  | blocks + 1, state, data => by
    simp only [LeanVM.Protocol.KeccakHash.absorbWith, leanSphincs.Keccak.absorbWith,
      absorbBlockWith_eq]
    exact bind_congr fun state' ↦ absorbWith_eq blocks state' _

/-- **Keccak-256's bytes** over `π` are the proof's. -/
theorem keccak_eq (data : List UInt8) :
    keccak π data =
      leanSphincs.Keccak.digestBytes <$> leanSphincs.Keccak.keccak256With π data := by
  simp only [keccak, LeanVM.Protocol.KeccakHash.keccak256With, leanSphincs.Keccak.keccak256With,
    absorbWith_eq]
  rfl

/-! ## SHAKE256 -/

theorem shakeAbsorbWith_eq : ∀ (blocks : Nat) (state : KeccakState) (data : List UInt8),
    HashSig.OverPermutation.shakeAbsorbWith π blocks state data =
      leanSphincs.Keccak.absorbWith π leanSphincs.Keccak.shakePadFirst blocks state data
  | 0, _, _ => rfl
  | blocks + 1, state, data => by
    simp only [HashSig.OverPermutation.shakeAbsorbWith, leanSphincs.Keccak.absorbWith,
      absorbBlockWith_eq]
    exact bind_congr fun state' ↦ shakeAbsorbWith_eq blocks state' _

/-- `a` lists of `b` entries each, flattened, as one list of `a b` entries. -/
private theorem flatMap_range_map {α : Type} (b : Nat) (hb : 0 < b) (g : Nat → Nat → α) :
    ∀ a : Nat, (List.range a).flatMap (fun i ↦ (List.range b).map (g i)) =
      (List.range (a * b)).map fun j ↦ g (j / b) (j % b)
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_map b hb g a, Nat.succ_mul,
      List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun k hk ↦ ?_
    have hk : k < b := List.mem_range.mp hk
    simp only [Function.comp_apply]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hk, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- A state's rate, as the statement reads it, is the proof's. -/
theorem rateBytes_eq (state : KeccakState) :
    HashSig.OverPermutation.rateBytes state = (leanSphincs.Keccak.rateBytes state).toList := by
  have h := flatMap_range_map 8 (by decide)
    (fun i k ↦ (LeanVM.Semantics.Keccak.lane state i >>> (8 * k).toUInt64).toUInt8) 17
  simp only [HashSig.OverPermutation.rateBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [h, leanSphincs.Keccak.rateBytes, Vector.toList_ofFn]
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
    fun j h1 h2 ↦ ?_
  have hk : j % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, leanSphincs.Keccak.wordBytes,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some]
  rfl

theorem squeezeWith_eq : ∀ (more : Nat) (state : KeccakState),
    HashSig.OverPermutation.squeezeWith π more state =
      (fun blocks ↦ blocks.flatMap Vector.toList) <$> leanSphincs.Keccak.squeezeWith π more state
  | 0, state => by
    simp [HashSig.OverPermutation.squeezeWith, leanSphincs.Keccak.squeezeWith, rateBytes_eq]
  | more + 1, state => by
    simp only [HashSig.OverPermutation.squeezeWith, leanSphincs.Keccak.squeezeWith,
      squeezeWith_eq more, map_bind, bind_map_left, map_pure, List.flatMap_cons, rateBytes_eq]

/-- The first `length` bytes of a list, zeros past its end. -/
private theorem toList_ofFn_getD (l : List UInt8) (length : Nat) :
    (Vector.ofFn fun j : Fin length ↦ l.getD j.val 0).toList =
      l.take length ++ List.replicate (length - l.length) 0 := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 ↦ ?_
  have hj : j < length := by simpa using h1
  simp only [Vector.toList_ofFn, List.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases hl : j < l.length
  · rw [List.getElem_append_left (by simp; omega)]
    simp [hl]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [List.getElem?_eq_none (by omega : l.length ≤ j)]

/-- A list after a block of `136` bytes, read to `length > 136` bytes with zeros past its end. -/
private theorem take_pad_append (a r : List UInt8) (length : Nat) (ha : a.length = 136)
    (hlength : 136 < length) :
    (a ++ r).take length ++ List.replicate (length - (a ++ r).length) 0 =
      a ++ (r.take (length - 136) ++ List.replicate (length - 136 - r.length) 0) := by
  rw [List.take_append, List.take_of_length_le (by omega), ha, List.length_append, ha,
    List.append_assoc, show length - (136 + r.length) = length - 136 - r.length by omega]

/-- Reading the first `length` bytes of the squeezed blocks, the zeros past their end never read:
the blocks hold `136 (more + 1)` bytes. -/
private theorem squeeze_take : ∀ (more : Nat) (state : KeccakState) (length : Nat),
    length ≤ 136 * (more + 1) →
      (fun l ↦ l.take length ++ List.replicate (length - l.length) 0) <$>
          HashSig.OverPermutation.squeezeWith π more state =
        (fun l ↦ l.take length) <$> HashSig.OverPermutation.squeezeWith π more state
  | 0, state, length, h => by
    have hl : (HashSig.OverPermutation.rateBytes state).length = 136 := by
      rw [rateBytes_eq, Vector.length_toList]
    simp only [HashSig.OverPermutation.squeezeWith, map_pure, hl]
    rw [show length - 136 = 0 by omega, List.replicate_zero, List.append_nil]
  | more + 1, state, length, h => by
    have hl : (HashSig.OverPermutation.rateBytes state).length = 136 := by
      rw [rateBytes_eq, Vector.length_toList]
    simp only [HashSig.OverPermutation.squeezeWith, map_bind, map_pure]
    refine bind_congr fun next ↦ ?_
    by_cases hlen : length ≤ 136
    · refine bind_congr fun rest ↦ congrArg pure ?_
      rw [List.take_append_of_le_length (by omega), List.length_append, hl,
        show length - (136 + rest.length) = 0 by omega, List.replicate_zero, List.append_nil]
    · have ih := squeeze_take more next (length - 136) (by omega)
      calc (HashSig.OverPermutation.squeezeWith π more next >>= fun rest ↦
            pure ((HashSig.OverPermutation.rateBytes state ++ rest).take length ++
              List.replicate (length - (HashSig.OverPermutation.rateBytes state ++ rest).length) 0))
          = (HashSig.OverPermutation.rateBytes state ++ ·) <$>
              ((fun l ↦ l.take (length - 136) ++ List.replicate (length - 136 - l.length) 0) <$>
                HashSig.OverPermutation.squeezeWith π more next) := by
            rw [Functor.map_map, map_eq_bind_pure_comp]
            exact bind_congr fun rest ↦ by
              rw [take_pad_append _ _ _ hl (by omega)]
              rfl
        _ = (HashSig.OverPermutation.rateBytes state ++ ·) <$>
              ((fun l ↦ l.take (length - 136)) <$>
                HashSig.OverPermutation.squeezeWith π more next) := by rw [ih]
        _ = (HashSig.OverPermutation.squeezeWith π more next >>= fun rest ↦
              pure ((HashSig.OverPermutation.rateBytes state ++ rest).take length)) := by
            rw [Functor.map_map, map_eq_bind_pure_comp]
            exact bind_congr fun rest ↦ by
              rw [List.take_append, List.take_of_length_le (by omega), hl]
              rfl

/-- **SHAKE256** over `π`, read to `length` bytes, is the proof's. -/
theorem shake_eq (data : List UInt8) (length : Nat) :
    HashSig.OverPermutation.shake256 π data length =
      Vector.toList <$> leanSphincs.Keccak.shake256With π data length := by
  simp only [HashSig.OverPermutation.shake256, leanSphincs.Keccak.shake256With,
    shakeAbsorbWith_eq, map_bind, map_pure]
  refine bind_congr fun state ↦ ?_
  have h := squeeze_take π ((length - 1) / 136) state length (by omega)
  rw [squeezeWith_eq] at h
  simp only [Functor.map_map] at h
  rw [squeezeWith_eq, bind_map_left]
  simp only [toList_ofFn_getD]
  rw [← bind_pure_comp, ← bind_pure_comp] at h
  exact h.symm

/-! ## Chunks -/

/-- The loop of `toChunks` collects its finished chunks after those it started with. -/
private theorem toChunks_go_acc {α : Type} (n : Nat) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)),
    List.toChunks.go n xs acc₁ acc₂ = acc₂.toList ++ List.toChunks.go n xs acc₁ #[]
  | [], acc₁, acc₂ => by simp [List.toChunks.go]
  | x :: xs, acc₁, acc₂ => by
    simp only [List.toChunks.go]
    split
    · rw [toChunks_go_acc n xs _ (acc₂.push acc₁.toList),
        toChunks_go_acc n xs _ (#[].push acc₁.toList)]
      simp
    · exact toChunks_go_acc n xs _ acc₂

/-- The loop of `toChunks` fills its current chunk up to `n` entries before it starts the next. -/
private theorem toChunks_go_fill {α : Type} (n : Nat) : ∀ (a : List α) (acc₁ : Array α),
    acc₁.size + a.length ≤ n → ∀ rest : List α,
      List.toChunks.go n (a ++ rest) acc₁ #[] = List.toChunks.go n rest (acc₁ ++ a.toArray) #[]
  | [], acc₁, _, rest => by simp
  | x :: a, acc₁, h, rest => by
    have hne : (acc₁.size == n) = false := by simp at h ⊢; omega
    rw [List.cons_append, List.toChunks.go, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [toChunks_go_fill n a (acc₁.push x) (by simp at h ⊢; omega) rest]
    simp

/-- `toChunks` at a positive size: the first chunk, then the rest's. -/
private theorem toChunks_cons {α : Type} (n : Nat) (hn : 0 < n) (x : List α) (hx : x ≠ []) :
    x.toChunks n = x.take n :: (x.drop n).toChunks n := by
  obtain ⟨y, ys, rfl⟩ : ∃ y ys, x = y :: ys := List.exists_cons_of_ne_nil hx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.toChunks]
  · by_cases hlen : ys.length ≤ k
    · have hfill := toChunks_go_fill (k + 1) ys #[y] (by simp; omega) []
      rw [List.append_nil] at hfill
      rw [hfill, List.take_of_length_le (by simp; omega),
        List.drop_eq_nil_of_le (by simp; omega)]
      simp [List.toChunks.go, List.toChunks]
    · have hsplit : ys = ys.take k ++ ys.drop k := (List.take_append_drop k ys).symm
      obtain ⟨z, zs, hz⟩ : ∃ z zs, ys.drop k = z :: zs :=
        List.exists_cons_of_ne_nil (by simp; omega)
      have hfill := toChunks_go_fill (k + 1) (ys.take k) #[y] (by simp; omega) (z :: zs)
      rw [← hz, ← hsplit] at hfill
      rw [hfill]
      have hfull : ((#[y] ++ (ys.take k).toArray).size == k + 1) = true := by simp; omega
      rw [hz, List.toChunks.go, hfull]
      simp only [↓reduceIte]
      rw [toChunks_go_acc, List.take_succ_cons, List.drop_succ_cons, hz]
      simp [List.toChunks]
  · simp

/-- **The statement's chunks are `List.toChunks`** at a positive size. -/
theorem chunks_eq_toChunks (size : Nat) (hsize : 0 < size) :
    ∀ x : List UInt8, chunks x size = x.toChunks size := by
  intro x
  induction h : (x.length + size - 1) / size generalizing x with
  | zero =>
    have hx : x = [] := by
      by_contra hne
      have := List.length_pos_of_ne_nil hne
      have : 1 ≤ (x.length + size - 1) / size := (Nat.le_div_iff_mul_le hsize).mpr (by omega)
      omega
    subst hx
    simp [chunks, List.toChunks, Nat.div_eq_of_lt (show size - 1 < size by omega)]
  | succ k ih =>
    have hx : x ≠ [] := by
      rintro rfl
      simp [Nat.div_eq_of_lt (show size - 1 < size by omega)] at h
    have hL := List.length_pos_of_ne_nil hx
    have hdrop : ((x.drop size).length + size - 1) / size = k := by
      rw [List.length_drop]
      by_cases hle : size ≤ x.length
      · have e : x.length + size - 1 = (x.length - size + size - 1) + size := by omega
        rw [e, Nat.add_div_right _ hsize] at h
        omega
      · have e1 : (x.length + size - 1) / size = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [show x.length - size = 0 by omega, Nat.zero_add,
          Nat.div_eq_of_lt (show size - 1 < size by omega)]
        omega
    rw [toChunks_cons size hsize x hx, ← ih (x.drop size) hdrop]
    simp only [chunks]
    rw [h, hdrop, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
      List.drop_zero]
    refine congrArg _ (List.map_congr_left fun i _ ↦ ?_)
    simp only [Function.comp_apply, List.drop_drop]
    congr 2
    rw [Nat.mul_succ]
    omega

end Sphincs.Hashes

end
