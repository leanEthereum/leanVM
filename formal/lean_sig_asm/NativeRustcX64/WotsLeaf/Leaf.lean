module

public import NativeRustcX64.WotsLeaf.Leaf7

/-!
# `wots_leaf`'s leaf region (x86-64)

From `b42` with the 72 chain ends at `2344` (`Run.AtEnds`), the machine returns to the caller with
the output holding `1`, the 72 digits and the leaf `Run.leafOf` (`Sphincs.wotsLeafHash` of the
ends), the shared epilogue included: **`LeafSpec`**.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

namespace Run

variable (r : Run)

/-- The leaf: `Sphincs.wotsLeafHash` of the chain ends. -/
@[expose] def leafOf (x : List UInt8) : List UInt8 :=
  wotsLeafHash r.seed r.key ((List.range 72).map (r.chainEnd x))

theorem length_sig_getD {i : Nat} (hi : i < 72) : (r.sig.getD i []).length = 18 := by
  simp only [Run.sig, digestsOfMem, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Hasher.length_bytesOf]

end Run

theorem length_hashBytes' (input : HashSig.HashInput) : (hashBytes input).length = 32 := by
  rw [hashBytes, show digestBytes (keccak256 input) = Native.Keccak.wordsBytes (keccak256 input).toList
    from rfl, Native.Keccak.Proof.length_wordsBytes]
  simp

theorem length_th (seed adrs m : List UInt8) : (th seed adrs m).length = 18 := by
  simp [th, length_hashBytes']

theorem length_chain (seed : List UInt8) (key : OtsKey) (i start steps : Nat)
    {v : List UInt8} (hv : v.length = 18) : (chain seed key i start steps v).length = 18 := by
  unfold chain
  generalize List.range' start steps = l
  induction l generalizing v with
  | nil => exact hv
  | cons a l ih => exact ih (length_th _ _ _)

namespace Run

variable (r : Run)

theorem length_chainEnd (x : List UInt8) {i : Nat} (hi : i < 72) : (r.chainEnd x i).length = 18 :=
  length_chain _ _ _ _ _ (r.length_sig_getD hi)

theorem length_chainEnds (x : List UInt8) : (r.chainEnds x).length = 1296 := by
  have : ((List.range 72).map (r.chainEnd x)).map List.length = (List.range 72).map fun _ ↦ 18 := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi ↦ r.length_chainEnd x (List.mem_range.mp hi)
  simp [Run.chainEnds, List.length_flatten, this]

end Run

section
variable [Host]

/-- **The leaf region**: from `b42` with the chain ends, to the return with the output holding
`1`, the digits and the leaf. -/
@[expose] def LeafSpec : Prop :=
  ∀ (x : List UInt8) (r : Run), Placed Sphincs.WotsLeaf.code r.k → Callees → r.Pre →
    x.length = 72 → ∀ m, r.AtEnds x m →
      Eventually (step1 Host.exe) (r.Done (1 :: (x ++ r.leafOf x)))
        ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b42Offset)⟩

/-- **The leaf region is proved.** -/
theorem leaf_spec : LeafSpec := by
  intro x r hp hc hpre hx m ⟨hF, ⟨hdig, w640, w216, w224, l7, l192, b176, b212, b184, b256⟩, hEnds, hr12⟩
  have hEl := r.length_chainEnds x
  have K0 : r.LeafK x m := ⟨hx, hdig, w216, w224, l7, b256, b212, hr12⟩
  refine Eventually.bind (stage1 hp hc hpre hEl hF K0 hEnds) fun st1 ⟨pc1, F1, K1, rbx1, E1⟩ ↦ ?_
  refine goto' pc1 ?_
  refine Eventually.bind (stage2 hp hc hpre hEl F1 K1 rbx1 E1)
    fun st2 ⟨pc2, F2, K2, rbx2, r15, E2, A2, Z2⟩ ↦ ?_
  refine goto' pc2 ?_
  have hHn : Keccak.HasherHolds (bytesOf st2.data.dmem (r.off 2344) 344) [] := by
    rw [bytesOf_eq Z2 (by simp only [Keccak.new, List.length_replicate])]
    exact Keccak.holds_new
  have R2 : r.LeafR x (r.chainEnds x) st2.data := ⟨K2, rbx2, r15, hEl, E2, A2⟩
  refine Eventually.bind (stage3 hp hc hpre F2 R2 hHn) fun st3 ⟨pc3, F3, R3, H3⟩ ↦ ?_
  refine goto' pc3 ?_
  refine Eventually.bind (stage4 hp hc hpre F3 R3 H3) fun st4 ⟨pc4, F4, R4, H4⟩ ↦ ?_
  refine goto' pc4 ?_
  refine Eventually.bind (stage5 hp hc hpre F4 R4 H4) fun st5 ⟨pc5, F5, R5, H5⟩ ↦ ?_
  refine goto' pc5 ?_
  refine Eventually.bind (stage6 hp hc hpre F5 R5 H5) fun st6 ⟨pc6, F6, K6, D6⟩ ↦ ?_
  refine goto' pc6 ?_
  have hDl : (hashBytes (r.seed ++ r.key.adrs 1 0 0 ++ r.chainEnds x)).length = 32 :=
    length_hashBytes' _
  refine Eventually.bind (stage7 hp hc hpre F6 K6 D6 hDl)
    fun st7 ⟨pc7, F7, K7, rbx7, X7, D7⟩ ↦ ?_
  refine goto' pc7 ?_
  refine Eventually.bind (stage8 hp hc hpre F7 K7 rbx7 X7 D7 hDl)
    fun st8 ⟨pc8, F8, r14, B8⟩ ↦ ?_
  refine goto' pc8 ?_
  have hleaf : r.leafOf x =
      (hashBytes (r.seed ++ r.key.adrs 1 0 0 ++ r.chainEnds x)).take 18 := rfl
  rw [hleaf]
  have hBl : (x ++ (hashBytes (r.seed ++ r.key.adrs 1 0 0 ++ r.chainEnds x)).take 18).length = 90 := by
    rw [List.length_append, List.length_take, hDl, hx]
    rfl
  exact stage9 hp hpre F8 r14 hBl B8

end

end

end NativeRustcX64.WotsLeafProof
