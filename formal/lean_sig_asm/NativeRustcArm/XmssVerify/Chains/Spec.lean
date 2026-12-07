module

public import NativeRustcArm.XmssVerify.Chains.Outer

/-!
# Region 4: the 64 chains

`b16` reads chain `i`'s digit and value, the chain's `3 - d` steps follow, `b15` stores its end
and goes on with chain `i + 1` (`chains_loop`, by induction on the chains left). From
`AtChains x` at `b16`, the machine reaches `b48` with the 64 ends `chainEnds` at `2704`:
**`chains_spec`**.
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open Chains

public section

namespace Chains

/-- The ends of the chains before `i`: 16 bytes each. -/
theorem length_ends (r : Run) (x : List UInt8) {i : Nat} (hi : i ≤ 64) :
    ((List.range i).map (chainEnd r x)).flatten.length = 16 * i := by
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

/-- **The chains from chain `i`**: the ends of chains `i .. 63` after those before; then `b48`. -/
theorem chains_loop (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 64) :
    ∀ (n i : Nat) {m : MachineData}, i + n = 64 → 0 < n →
      Keep r x ((List.range i).map (chainEnd r x)).flatten m →
      Run.RegIs m .X27 (BitVec.ofNat 64 i) → Run.RegIs m .X10 (r.off 2640) →
      Run.RegIs m .X26 (r.off 16) →
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun st ↦ st.pc = r.pc b48Offset ∧
          r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data) ⟨m, r.pc b16Offset⟩
  | 0, _, _, _, hn, _, _, _, _ => absurd hn (by decide)
  | n + 1, i, m, hin, _, hK, h27, h10, h26 => by
    have hi : i < 64 := by omega
    have hEl := length_ends r x (i := i) (by omega)
    refine seg_b16 hp hc hpre hx hi hEl hK h27 h10 h26 fun m1 k1 g27 g26 gcell ↦ ?_
    refine seg_b15 hp hpre hx hi hEl (length_chainEnd r x hi) k1 g27 g26 gcell
      fun m2 k2 f27 f10 f26 ↦ ?_
    rw [← ends_succ] at k2
    by_cases h : i + 1 = 64
    · simp only [h, ↓reduceIte]
      rw [h] at k2
      refine .done _ ⟨rfl, k2.1, k2.2.1, ?_, ?_, f26, k2.2.2.1, k2.2.2.2.1⟩
      · rw [chainEnds_eq]
        exact k2.2.2.2.2.2.1
      · rw [chainEnds_eq]
        exact length_ends r x (le_refl _)
    · simp only [h, ↓reduceIte]
      exact chains_loop hp hc hpre hx n (i + 1) (by omega) (by omega) k2 f27 f10 f26

end Chains

variable [NativeRustcArm.Host] in
/-- **Region 4, the chains**: from `AtChains x` at `b16` to `AtLeaf` of the chain ends at `b48`. -/
theorem chains_spec : ChainsSpec := by
  intro x r hp hc hpre m ⟨hx, hF, hI, hX, h10, h27, h28, h19, h23, h25, h26, w0, w8⟩
  exact chains_loop hp hc hpre hx 64 0 rfl (by decide)
    ⟨hF, hI, w0, w8, hX, fun _ h ↦ absurd h (by simp), h19, h23, h25, h28⟩ h27 h10 h26

end

end NativeRustcArm.XmssVerifyProof
