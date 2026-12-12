module

public import NativeRustcArm.SphincsVerify.KeyMem

/-!
# What a layer's calls read, from the frame's inputs

From `Run.Inputs` in a state: the seed (`seed_eq`), layer `l`'s chain values (`chains_eq`) and
counter (`counter_eq`), the path nodes (`digests_paths`), and the model's one-step unfoldings of
`resultFrom` (`resultFrom_none`, `resultFrom_some`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

namespace Run

variable (r : Run)

/-- **`PK.seed`** read from the key in the frame. -/
theorem seed_eq {m : MachineData} (h : r.Inputs m) : bytesOf m.dmem (r.off 248) 18 = r.seed := by
  have h1 := bytesAt_take h.1 18
  have hl : (r.pkBytes.take 18).length = 18 := by simp [r.hpk]
  rw [bytesOf_eq h1 hl]
  rfl

/-- Layer `l`'s signature in the frame. -/
theorem Inputs.layer {m : MachineData} (h : r.Inputs m) {l : Nat} (hl : l < 3) :
    BytesAt m.dmem (r.off (3960 + 652 * l)) (r.layerBytes l) := by
  obtain ⟨_, _, _, h0, h1, h2, _⟩ := h
  interval_cases l
  · exact h0
  · exact h1
  · exact h2

/-- **Layer `l`'s chain values** read from the frame. -/
theorem chains_eq {m : MachineData} (h : r.Inputs m) {l : Nat} (hl : l < 3) :
    digestsOfMem m.dmem (r.off (3960 + 652 * l)) 36 = (r.layerSig l).wots := by
  have := bytesAt_append_left (Inputs.layer r h hl)
  exact digestsOfMem_of_bytesAt (r.length_wots_mem hl) (r.length_wots hl) this

/-- **Layer `l`'s counter** read from the frame. -/
theorem counter_eq {m : MachineData} (h : r.Inputs m) {l : Nat} (hl : l < 3) {vars : Nat → BitVec 64} :
    UInt32.ofNat ((r.env m vars).load 0 (3960 + 652 * l + 648) 4).toNat = (r.layerSig l).counter := by
  have h1 := bytesAt_append_right (Inputs.layer r h hl)
  rw [show (r.layerSig l).wots.flatten.length = 648 by
    rw [length_flatten_uniform' _ (r.length_wots_mem hl), r.length_wots hl], Run.off_add] at h1
  exact r.counter_load h1

/-- **The path nodes `s .. s + n`** read from the frame. -/
theorem digests_paths {m : MachineData} (h : r.Inputs m) {s n : Nat} (hsn : s + n ≤ 28) :
    digestsOfMem m.dmem (r.off (3456 + 18 * s)) n = (r.sig.paths.drop s).take n := by
  have hP := h.2.2.1
  have hlen := r.length_paths
  apply List.ext_getElem (by simp [digestsOfMem]; omega)
  intro i h1 h2
  have hi : i < n := by simpa [digestsOfMem] using h1
  simp only [digestsOfMem, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  have hc := drop_take_flatten' r.sig.paths r.paths_mem (i := s + i) (k := 0) (m := 18)
    (by omega) (by omega)
  have hs := bytesAt_slice hP (18 * (s + i)) 18 (by
    unfold pathsMem; rw [length_flatten_uniform' _ r.paths_mem, hlen]; omega)
  unfold pathsMem at hs
  rw [Nat.add_zero] at hc
  rw [hc, List.drop_zero, List.take_of_length_le (by rw [r.paths_mem _ (List.getElem_mem _)])] at hs
  have := bytesOf_eq hs (by rw [r.paths_mem _ (List.getElem_mem _)])
  rw [Run.off_add] at this
  rw [show r.off (3456 + 18 * s) + BitVec.ofNat 64 (18 * i) = r.off (3456 + 18 * (s + i)) by
    rw [Run.off_add]; congr 1; omega]
  exact this

theorem range'_cons {l : Nat} (hl : l < 3) :
    List.range' l (3 - l) = l :: List.range' (l + 1) (3 - (l + 1)) := by
  rw [show 3 - l = (3 - (l + 1)) + 1 by omega]
  rfl

/-- A layer without a codeword: verification is `false`. -/
theorem resultFrom_none {l : Nat} {s : List UInt8} (hl : l < 3)
    (h : wotsLeaf r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots = none) :
    r.resultFrom l s = false := by
  have h' : wotsLeaf r.seed (OtsKey.ofIndex l r.idx) s (r.sig.layers.getD l ⟨0, []⟩).counter
      (r.sig.layers.getD l ⟨0, []⟩).wots = none := h
  unfold resultFrom
  rw [range'_cons hl]
  simp only [layersFrom, h', Option.bind_none]

/-- A layer with a codeword: verification goes on from the next layer, its message the layer's
root. -/
theorem resultFrom_some {l : Nat} {s x leaf : List UInt8} (hl : l < 3)
    (h : wotsLeaf r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots = some (x, leaf)) :
    r.resultFrom l s = r.resultFrom (l + 1) (treeFold r.seed (r.key l) leaf (r.sig.path l)) := by
  have h' : wotsLeaf r.seed (OtsKey.ofIndex l r.idx) s (r.sig.layers.getD l ⟨0, []⟩).counter
      (r.sig.layers.getD l ⟨0, []⟩).wots = some (x, leaf) := h
  unfold resultFrom
  rw [range'_cons hl]
  simp only [layersFrom, h', Option.bind_some]
  rfl

/-- After the last layer: the comparison with `PK.root`. -/
theorem resultFrom_three (s : List UInt8) : r.resultFrom 3 s = (s == r.pk.root) := rfl

theorem length_hashBytes_32 (input : List UInt8) :
    (NativeRustc.Keccak.hashBytes input).length = 32 := by
  rw [NativeRustc.Keccak.hashBytes, show LeanVM.Protocol.KeccakHash.digestBytes
      (LeanVM.Protocol.KeccakHash.keccak256 input) = Native.Keccak.wordsBytes
      (LeanVM.Protocol.KeccakHash.keccak256 input).toList from rfl,
    Native.Keccak.Proof.length_wordsBytes]
  simp

/-- The one-time leaf's digits and leaf have the lengths of the output buffer. -/
theorem wotsLeaf_lengths {seed key msg c sg x leaf}
    (h : wotsLeaf seed key msg c sg = some (x, leaf)) : x.length = 36 ∧ leaf.length = 18 := by
  unfold wotsLeaf at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨y, hy, hxy⟩ := h
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  refine ⟨?_, ?_⟩
  · unfold encode codeword at hy
    split at hy
    · simp only [Option.some.injEq] at hy
      rw [← hy]
      simp [digits]
    · cases hy
  · simp [wotsLeafHash, th, length_hashBytes_32]

theorem th_length_18 (seed adrs m : List UInt8) : (th seed adrs m).length = 18 := by
  simp [th, length_hashBytes_32]

theorem foldl_th_length {α : Type} (f : List UInt8 → α → List UInt8)
    (hf : ∀ c a, (f c a).length = 18) :
    ∀ (L : List α) (c : List UInt8), c.length = 18 → (L.foldl f c).length = 18
  | [], _, h => h
  | a :: L, c, _ => foldl_th_length f hf L (f c a) (hf c a)

/-- **A fold's root** has the digest's length. -/
theorem treeFold_length (seed : List UInt8) (key : OtsKey) (leaf : List UInt8) (path : List (List UInt8))
    (h : leaf.length = 18) : (treeFold seed key leaf path).length = 18 := by
  unfold treeFold NativeRustc.Keccak.pathFold
  exact foldl_th_length _ (fun c z ↦ by simp [node, th_length_18]) _ _ h

/-- **The FORS key** has the digest's length. -/
theorem forsPk_length : r.forsPk.length = 18 := by
  unfold forsPk forsRecover forsKey
  exact th_length_18 _ _ _

end Run

end

end NativeRustcArm.SphincsVerifyProof
