module

public import NativeRustcX64.XmssVerify.Chains.Outer

/-!
# Region 4 on x86-64: the chains

`b17` reads chain `i`'s digit `d` and value; a digit above 2 goes straight to `b16`, otherwise
`b18` and the `3 - d` steps lead there; `b16` stores the chain's end at `1776 + 16 i` and goes on
with chain `i + 1` (`chains_loop`, by induction on the chains left). From `AtChains x` at `b17`,
the machine reaches `b55` with the 64 ends `chainEnds` at `1776`: **`chains_spec`**.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcX64.Xmss.XmssVerify

namespace Chains

@[expose] public section

/-- Chain `i`'s end for the codeword `x`, as `wots_leaf` computes it. -/
def chainEnd (r : Run) (x : List UInt8) (i : Nat) : List UInt8 :=
  chain r.pp r.e i (x.getD i 0).toNat (3 - (x.getD i 0).toNat) (r.sig.chainValues.getD i [])

end

public section

theorem chainEnds_eq (r : Run) (x : List UInt8) :
    chainEnds r.pp r.e x r.sig.chainValues = (List.range 64).map (chainEnd r x) := rfl

theorem length_chainEnd (r : Run) (x : List UInt8) {i : Nat} (hi : i < 64) :
    (chainEnd r x i).length = 16 :=
  length_chain _ _ _ _ _ (length_value r hi)

theorem length_ends (r : Run) (x : List UInt8) {i : Nat} (hi : i ≤ 64) :
    ((List.range i).map (chainEnd r x)).flatten.length = 16 * i := by
  rw [length_flatten_uniform _ (fun e he ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact length_chainEnd r x (by simp at hj; omega))]
  simp [Nat.mul_comm]

theorem ends_succ (r : Run) (x : List UInt8) (i : Nat) :
    ((List.range (i + 1)).map (chainEnd r x)).flatten =
      ((List.range i).map (chainEnd r x)).flatten ++ chainEnd r x i := by
  rw [List.range_succ, List.map_append, List.flatten_append]
  simp

variable [Host] {r : Run}

/-- **The chains from chain `i`**: the ends of chains `i .. 63` after those before; then `b55`. -/
theorem chains_loop (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 64) :
    ∀ (n i : Nat) {m : MachineData}, i + n = 64 → 0 < n → r.Frame m →
      KeepRest r x ((List.range i).map (chainEnd r x)).flatten m → Fixed r m →
      Run.RegIs m .rdx (BitVec.ofNat 64 i) →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b55Offset ∧ r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data)
        ⟨m, r.pc b17Offset⟩
  | 0, _, _, _, hn, _, _, _, _ => absurd hn (by decide)
  | n + 1, i, m, hin, _, hF, hK, hf, hdx => by
    have hi : i < 64 := by omega
    have hEl := length_ends r x (i := i) (by omega)
    have hv := length_value r hi
    -- `b16`, from the chain's end at `64`
    have hb16 : ∀ m2, r.Frame m2 →
        KeepRest r x ((List.range i).map (chainEnd r x)).flatten m2 →
        r.WordAt m2 120 (16 * i).toUInt64 → Fixed r m2 → Run.RegIs m2 .rdx (BitVec.ofNat 64 i) →
        BytesAt m2.dmem (r.off 64) (chainEnd r x i) →
        Eventually (step1 Host.exe)
          (fun st ↦ st.pc = r.pc b55Offset ∧
            r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data) ⟨m2, r.pc b16Offset⟩ :=
      fun m2 f2 k2 a2 g2 d2 c2 ↦ seg_b16 hp hpre hx hi hEl (length_chainEnd r x hi) f2 k2 a2 g2 d2
        c2 fun m3 f3 k3 g3 d3 ↦ by
          have k3' : KeepRest r x ((List.range (i + 1)).map (chainEnd r x)).flatten m3 := by
            rw [ends_succ]
            exact k3
          by_cases h : i + 1 = 64
          · simp only [h, ↓reduceIte]
            rw [h] at k3'
            refine .done _ ⟨rfl, ?_, f3, k3'.1, ?_, g3.2.2.2.1, g3.2.2.2.2⟩
            · rw [chainEnds_eq]
              exact length_ends r x (le_refl _)
            · rw [chainEnds_eq]
              exact k3'.2.2.1
          · simp only [h, ↓reduceIte]
            exact chains_loop hp hc hpre hx n (i + 1) (by omega) (by omega) f3 k3' g3 d3
    refine seg_b17 hp hpre hx hi hEl hF hK hf hdx fun m1 f1 k1 a1 g1 c1 ↦ ?_
    by_cases hd : 2 < (x.getD i 0).toNat
    · simp only [hd, ↓reduceIte]
      refine hb16 m1 f1 k1 a1 g1.1 g1.2.1 ?_
      unfold chainEnd
      rw [show 3 - (x.getD i 0).toNat = 0 by omega]
      exact c1
    · simp only [hd, ↓reduceIte]
      have hk : 3 - (x.getD i 0).toNat = 2 - (x.getD i 0).toNat + 1 := by omega
      exact seg_b18 hp hpre hx (by omega) hv f1 k1 a1 g1 c1 fun m2 k2 g2 c2 ↦
        steps hp hc hpre hx (by omega) (2 - (x.getD i 0).toNat) _ (by omega) hv k2 g2 c2
          fun m3 k3 g3 c3 ↦ hb16 m3 k3.1 k3.2.1 k3.2.2.1 g3.1 g3.2.1 (by
            unfold chainEnd
            rw [hk]
            exact c3)

end

end Chains

open Chains in
/-- **Region 4 on x86-64, the chains**: from `AtChains x` at `b17` to
`AtLeaf (chainEnds r.pp r.e x r.sig.chainValues)` at `b55`. -/
public theorem chains_spec [Host] : ChainsSpec := by
  intro x r hp hc hpre m ⟨hx, hF, hI, hxa, h0, h15, hbx, h12, h13, h128, hbp⟩
  exact chains_loop hp hc hpre hx 64 0 rfl (by decide) hF
    ⟨hI, hxa, fun _ h ↦ absurd h (by simp), h128⟩ ⟨h15, hbx, h12, h13, hbp⟩ h0

end NativeRustcX64.XmssVerifyProof
