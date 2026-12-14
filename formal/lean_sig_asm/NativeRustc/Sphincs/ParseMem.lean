module

public import NativeRustc.Sphincs.SigMem
public import NativeRustc.Sphincs.ParseBytes

/-!
# The parsed signature from the raw signature's slices

`sigMem` of the signature parsed from raw signature bytes `sb` (`sigMem_eq_bytes`), in the pieces
a parse assembles it from: the FORS openings (`obytesB sb c`: the path, then the secret), the
paths (`pbytesB sb`), the layers (`lbytesB sb l`: the chain values, then the counter
little-endian) and the randomizer, each a slice of `sb`.
-/

@[expose] public section

namespace NativeRustc.Sphincs.ParseMem

open LeanVM.Protocol.KeccakHash Native.Keccak

/-- FORS opening `c` in rustc's layout from raw signature bytes `sb`. -/
def obytesB (sb : List UInt8) (c : Nat) : List UInt8 :=
  slice sb (40 + 220 * c) 200 ++ slice sb (20 + 220 * c) 20

/-- The three layers' paths from raw signature bytes `sb`. -/
def pbytesB (sb : List UInt8) : List UInt8 :=
  slice sb 4564 100 ++ (slice sb 5468 100 ++ slice sb 6372 400)

/-- Layer `l` in rustc's layout from raw signature bytes `sb`: chain values then counter little-endian. -/
def lbytesB (sb : List UInt8) (l : Nat) : List UInt8 :=
  slice sb (sigLayerOff l + 4) 800 ++ (slice sb (sigLayerOff l) 4).reverse

theorem length_obytesB {sb : List UInt8} (hsb : sb.length = 6772) {c : Nat} (hc : c < 17) :
    (obytesB sb c).length = 220 := by
  rw [obytesB, List.length_append, length_slice (by omega), length_slice (by omega)]

theorem length_openingsB {sb : List UInt8} (hsb : sb.length = 6772) : ∀ {c : Nat}, c ≤ 17 →
    ((List.range c).map (obytesB sb)).flatten.length = 220 * c
  | 0, _ => rfl
  | c + 1, h => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      length_openingsB hsb (by omega)]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      length_obytesB hsb (show c < 17 by omega)]
    omega

theorem length_pbytesB {sb : List UInt8} (hsb : sb.length = 6772) : (pbytesB sb).length = 600 := by
  simp only [pbytesB, List.length_append, length_slice (show 4564 + 100 ≤ sb.length by omega),
    length_slice (show 5468 + 100 ≤ sb.length by omega),
    length_slice (show 6372 + 400 ≤ sb.length by omega)]

/-- **The parsed signature in rustc's layout**, from raw 6772 signature bytes. -/
theorem sigMem_eq_bytes {sb : List UInt8} (hsb : sb.length = 6772) :
    sigMem (sigOfBytes sb) = ((List.range 17).map (obytesB sb)).flatten ++ (pbytesB sb ++
      (lbytesB sb 0 ++ (lbytesB sb 1 ++ (lbytesB sb 2 ++ slice sb 0 20)))) := by
  have hf : ((sigOfBytes sb).fors.map openingMem).flatten = ((List.range 17).map (obytesB sb)).flatten := by
    rw [SigMemBytes.sig_fors, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun c _ ↦ ?_)
    simp only [Function.comp, openingMem, obytesB]
    rw [flatten_slices]
  have hp : (sigOfBytes sb).paths.flatten = pbytesB sb := by
    simp only [SigMemBytes.sig_paths, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.flatten_append, pbytesB]
    rw [flatten_slices, flatten_slices, flatten_slices]
    rfl
  have hl : ∀ l, l < 3 → layerMem ⟨be32Of (slice sb (sigLayerOff l) 4),
      (List.range 40).map fun i ↦ slice sb (sigLayerOff l + 4 + 20 * i) 20⟩ =
      lbytesB sb l := fun l hl ↦ by
    have hle : sigLayerOff l + 4 ≤ sb.length := by rw [hsb]; interval_cases l <;> decide
    rw [layerMem, lbytesB, le32, be32_be32Of (slice sb (sigLayerOff l) 4) (length_slice hle)]
    simp only
    rw [flatten_slices]
  have hL : ((sigOfBytes sb).layers.map layerMem).flatten =
      lbytesB sb 0 ++ (lbytesB sb 1 ++ lbytesB sb 2) := by
    simp only [SigMemBytes.sig_layers, show List.range 3 = [0, 1, 2] from rfl, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide)]
  rw [sigMem, hf, hp, SigMemBytes.sig_randomizer, hL]
  simp only [List.append_assoc]

end NativeRustc.Sphincs.ParseMem
