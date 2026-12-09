module

public import NativeRustcArm.XmssVerify.Chains.Outer

/-!
# Region 4: the 72 chains

`b10` reads chain `i`'s digit and value, the chain's `3 - d` steps follow, `b9` stores its end and
goes on with chain `i + 1` (`chains_loop`, by induction on the chains left). From `AtChains x` at
`b10`, the machine reaches `b41` with the 72 ends `chainEnds` at `3328`: **`chains_spec`**.
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open Chains

public section

namespace Chains

/-- The ends of the chains before `i`: 18 bytes each. -/
theorem length_ends (r : Run) (x : List UInt8) {i : Nat} (hi : i ≤ 72) :
    ((List.range i).map (chainEnd r x)).flatten.length = 18 * i := by
  rw [length_flatten_uniform _ (fun e he ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact length_chainEnd r x (by simp at hj; omega))]
  simp

theorem ends_succ (r : Run) (x : List UInt8) (i : Nat) :
    ((List.range (i + 1)).map (chainEnd r x)).flatten =
      ((List.range i).map (chainEnd r x)).flatten ++ chainEnd r x i := by
  rw [List.range_succ, List.map_append, List.flatten_append]
  simp

variable [NativeRustcArm.Host] {r : Run}

/-- **The chains from chain `i`**: the ends of chains `i .. 71` after those before; then `b41`. -/
theorem chains_loop (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 72) :
    ∀ (n i : Nat) {m : MachineData}, i + n = 72 → 0 < n →
      Keep r x ((List.range i).map (chainEnd r x)).flatten m →
      Run.RegIs m .X27 (BitVec.ofNat 64 i) → Run.RegIs m .X10 (r.off 3256) →
      Run.RegIs m .X12 (BitVec.ofNat 64 18) → Run.RegIs m .X28 (r.off 3256) →
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun st ↦ st.pc = r.pc b41Offset ∧
          r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data) ⟨m, r.pc b10Offset⟩
  | 0, _, _, _, hn, _, _, _, _, _ => absurd hn (by decide)
  | n + 1, i, m, hin, _, hK, h27, h10, h12, h28 => by
    have hi : i < 72 := by omega
    have hEl := length_ends r x (i := i) (by omega)
    refine seg_b10 hp hc hpre hx hi hEl hK h27 h10 h12 h28 fun m1 k1 g27 g28 gcell ↦ ?_
    refine seg_b9 hp hpre hx hi hEl (length_chainEnd r x hi) k1 g27 g28 gcell
      fun m2 k2 f27 f10 f12 f28 ↦ ?_
    rw [← ends_succ] at k2
    by_cases h : i + 1 = 72
    · simp only [h, ↓reduceIte]
      rw [h] at k2
      refine .done _ ⟨rfl, k2.frame, k2.inputs, ?_, ?_, k2.x23, f28, k2.w0, k2.be⟩
      · rw [chainEnds_eq]
        exact k2.ends
      · rw [chainEnds_eq]
        exact length_ends r x (le_refl _)
    · simp only [h, ↓reduceIte]
      exact chains_loop hp hc hpre hx n (i + 1) (by omega) (by omega) k2 f27 f10 f12 f28

end Chains

variable [NativeRustcArm.Host] in
/-- **Region 4, the chains**: from `AtChains x` at `b10` to `AtLeaf` of the chain ends at `b41`. -/
theorem chains_spec : ChainsSpec := by
  intro x r hp hc hpre m ⟨hx, hF, hI, hX, h27, h10, h12, h26, h19, h24, h23, h28, w0, w8, h20⟩
  exact chains_loop hp hc hpre hx 72 0 rfl (by decide)
    ⟨hF, hI, w0, w8, h20, hX, fun _ h ↦ absurd h (by simp), h19, h23, h24, h26⟩ h27 h10 h12 h28

end

end NativeRustcArm.XmssVerifyProof
