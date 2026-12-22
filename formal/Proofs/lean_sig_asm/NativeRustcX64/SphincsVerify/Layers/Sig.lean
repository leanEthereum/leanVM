module

public import NativeRustcX64.SphincsVerify.Layers.Bytes
public import NativeRustc.HashBytes

/-!
# The parsed signature as the model's, and the lengths of the model's values

`ctrOf`, `chainsOf`: layer `l`'s counter and chain values. From the parsed signature in memory
(`sigImage`, at `1568`): layer `l`'s chain values at `5928 + 804 l` (`chain_digests`), its counter
at `6728 + 804 l` (`ctr_bytes`), its path at `1568 + 100 l` (`path_digests`). Every digest is 20
bytes: `th` (`length_th`), the FORS key (`length_forsPk`), a folded path (`length_treeFold`); a
one-time leaf's codeword has 40 digits (`length_wotsLeaf`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustc.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Layer `l`'s counter. -/
def ctrOf (r : Run) (l : Nat) : UInt32 := (r.sig.layers.getD l ⟨0, []⟩).counter

/-- Layer `l`'s chain values. -/
def chainsOf (r : Run) (l : Nat) : List (List UInt8) := (r.sig.layers.getD l ⟨0, []⟩).wots

end

public section

/-! ## From memory -/

section
variable (r : Run) {d : DataMem} (hsig : BytesAt d (r.off 1568) (sigImage r.sig))
include hsig

/-- **Layer `l`'s chain values** in memory are the model's. -/
theorem chain_digests {l : Nat} (hl : l < 3) :
    digestsOfMem d (r.off (5928 + 804 * l)) 40 = chainsOf r l := by
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  interval_cases l
  · have := hsp.ch0
    rw [Run.off_add] at this
    rw [digestsOfMem_eq (S := r.sigB) (b := 3764) (n := 40) (by have := r.hsig; omega) this]
    rfl
  · have := hsp.ch1
    rw [Run.off_add] at this
    rw [digestsOfMem_eq (S := r.sigB) (b := 4668) (n := 40) (by have := r.hsig; omega) this]
    rfl
  · have := hsp.ch2
    rw [Run.off_add] at this
    rw [digestsOfMem_eq (S := r.sigB) (b := 5572) (n := 40) (by have := r.hsig; omega) this]
    rfl

/-- **Layer `l`'s counter** in memory is the model's, little-endian. -/
theorem ctr_bytes {l : Nat} (hl : l < 3) : BytesAt d (r.off (6728 + 804 * l)) (le32 (ctrOf r l)) := by
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  have h4 : ∀ k, k + 4 ≤ 6772 → (slice r.sigB k 4).length = 4 := fun k hk ↦
    length_slice (by rw [r.hsig]; exact hk)
  interval_cases l
  · have := hsp.ct0
    rw [Run.off_add] at this
    rw [show le32 (ctrOf r 0) = (slice r.sigB 3760 4).reverse from le32_be32Of _ (h4 _ (by native_decide))]
    exact this
  · have := hsp.ct1
    rw [Run.off_add] at this
    rw [show le32 (ctrOf r 1) = (slice r.sigB 4664 4).reverse from le32_be32Of _ (h4 _ (by native_decide))]
    exact this
  · have := hsp.ct2
    rw [Run.off_add] at this
    rw [show le32 (ctrOf r 2) = (slice r.sigB 5568 4).reverse from le32_be32Of _ (h4 _ (by native_decide))]
    exact this

/-- **Layer `l`'s path** in memory is the model's. -/
theorem path_digests {l : Nat} (hl : l < 3) :
    digestsOfMem d (r.off (1568 + 100 * l)) (layerHeights.getD l 0) = r.sig.path l := by
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  interval_cases l
  · have := hsp.p0
    rw [Run.off_add] at this
    exact (digestsOfMem_eq (S := r.sigB) (b := 4564) (n := 5) (by have := r.hsig; omega) this).trans rfl
  · have := hsp.p1
    rw [Run.off_add] at this
    exact (digestsOfMem_eq (S := r.sigB) (b := 5468) (n := 5) (by have := r.hsig; omega) this).trans rfl
  · have := hsp.p2
    rw [Run.off_add] at this
    exact (digestsOfMem_eq (S := r.sigB) (b := 6372) (n := 20) (by have := r.hsig; omega) this).trans rfl

end

/-! ## Lengths -/

theorem length_th (seed adrs m : List UInt8) : (th seed adrs m).length = 20 := by
  simp [th, length_hashBytes]

theorem length_forsPk (r : Run) : r.forsPk.length = 20 := by
  unfold Run.forsPk forsRecover forsKey
  exact length_th _ _ _

theorem length_foldl {f : List UInt8 → Nat → List UInt8} (hf : ∀ c z, (f c z).length = 20) :
    ∀ (xs : List Nat) (c : List UInt8), c.length = 20 → (xs.foldl f c).length = 20
  | [], _, h => h
  | x :: xs, c, _ => length_foldl hf xs (f c x) (hf c x)

theorem length_treeFold (seed : List UInt8) (key : OtsKey) (leaf : List UInt8)
    (path : List (List UInt8)) (hl : leaf.length = 20) : (treeFold seed key leaf path).length = 20 := by
  unfold treeFold pathFold
  exact length_foldl (fun c z ↦ length_th _ _ _) _ _ hl

theorem length_wotsLeaf {seed : List UInt8} {key : OtsKey} {msg : List UInt8} {c : UInt32}
    {sig : List (List UInt8)} {x leaf : List UInt8}
    (h : wotsLeaf seed key msg c sig = some (x, leaf)) : x.length = 40 ∧ leaf.length = 20 := by
  unfold wotsLeaf at h
  cases hE : encode seed key msg c with
  | none => simp [hE] at h
  | some x0 =>
    simp only [hE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, length_th _ _ _⟩
    unfold encode codeword at hE
    split at hE
    · simp only [Option.some.injEq] at hE
      subst hE
      simp [digits]
    · cases hE

end

end NativeRustcX64.SphincsVerifyProof.Layers
