module

public import NativeRustcX64.XmssVerify.Chains.Outer

/-!
# Region 4 on x86-64: the chains

`b12` reads chain `i`'s digit `d` and value; a digit above 2 goes straight to `b11`, otherwise
`b13` and the `3 - d` steps lead there; `b11` stores the chain's end at `2104 + 18 i` and goes on
with chain `i + 1` (`chains_loop`, by induction on the chains left). From `AtChains x` at `b12`,
the machine reaches `b48` with the 72 ends `chainEnds` at `2104`: **`chains_spec`**.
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
    chainEnds r.pp r.e x r.sig.chainValues = (List.range 72).map (chainEnd r x) := rfl

theorem length_chainEnd (r : Run) (x : List UInt8) {i : Nat} (hi : i < 72) :
    (chainEnd r x i).length = 18 :=
  length_chain _ _ _ _ _ (length_value r hi)

theorem length_ends (r : Run) (x : List UInt8) {i : Nat} (hi : i ≤ 72) :
    ((List.range i).map (chainEnd r x)).flatten.length = 18 * i := by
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

/-- **The chains from chain `i`**: the ends of chains `i .. 71` after those before; then `b48`. -/
theorem chains_loop (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 72) :
    ∀ (n i : Nat) {m : MachineData}, i + n = 72 → 0 < n → r.Frame m →
      KeepRest r x ((List.range i).map (chainEnd r x)).flatten m → Fixed r m →
      Run.RegIs m .rax (BitVec.ofNat 64 i) →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b48Offset ∧ r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data)
        ⟨m, r.pc b12Offset⟩
  | 0, _, _, _, hn, _, _, _, _ => absurd hn (by decide)
  | n + 1, i, m, hin, _, hF, hK, hf, hax => by
    have hi : i < 72 := by omega
    have hEl := length_ends r x (i := i) (by omega)
    -- `b11`, from the chain's end at `112`
    have hb11 : ∀ m2, r.Frame m2 → KeepRest r x ((List.range i).map (chainEnd r x)).flatten m2 →
        ChainSp r i m2 → Fixed r m2 → BytesAt m2.dmem (r.off 112) (chainEnd r x i) →
        Eventually (step1 Host.exe)
          (fun st ↦ st.pc = r.pc b48Offset ∧
            r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data) ⟨m2, r.pc b11Offset⟩ :=
      fun m2 f2 k2 c2 g2 v2 ↦ seg_b11 hp hpre hx hi hEl (length_chainEnd r x hi) f2 k2 c2 g2 v2
        fun m3 f3 k3 g3 a3 ↦ by
          have k3' : KeepRest r x ((List.range (i + 1)).map (chainEnd r x)).flatten m3 := by
            rw [ends_succ]
            exact k3
          by_cases h : i + 1 = 72
          · simp only [h, ↓reduceIte]
            rw [h] at k3'
            refine .done _ ⟨rfl, ?_, f3, k3'.1, ⟨g3.2.2.2, k3'.2.1, k3'.2.2.1⟩, k3'.2.2.2.1, ?_⟩
            · rw [chainEnds_eq]
              exact length_ends r x (le_refl _)
            · rw [chainEnds_eq]
              exact k3'.2.2.2.2.2
          · simp only [h, ↓reduceIte]
            exact chains_loop hp hc hpre hx n (i + 1) (by omega) (by omega) f3 k3' g3 a3
    refine seg_b12 hp hpre hx hi (by omega) hF hK hf hax
      (fun hd m1 f1 k1 c1 g1 v1 ↦ hb11 m1 f1 k1 c1 g1 ?_) (fun hd m1 k1 r1 v1 ↦ ?_)
    · unfold chainEnd
      rw [show 3 - (x.getD i 0).toNat = 0 by omega]
      exact v1
    · have hk : 3 - (x.getD i 0).toNat = 2 - (x.getD i 0).toNat + 1 := by omega
      exact steps hp hc hpre hx (by omega) (2 - (x.getD i 0).toNat) _ (by omega)
        (length_value r hi) k1 r1 v1 fun m3 k3 g3 c3 ↦
          hb11 m3 k3.1 k3.2.1 k3.2.2.1 g3.2 (by
            unfold chainEnd
            rw [hk]
            exact c3)

end

end Chains

open Chains in
/-- **Region 4 on x86-64, the chains**: from `AtChains x` at `b12` to
`AtLeaf (chainEnds r.pp r.e x r.sig.chainValues)` at `b48`. -/
public theorem chains_spec [Host] : ChainsSpec := by
  intro x r hp hc hpre m ⟨hx, hF, hI, ⟨h15, h168, h208⟩, h68, h2032, h0, h12, h13, h14⟩
  exact chains_loop hp hc hpre hx 72 0 rfl (by decide) hF
    ⟨hI, h168, h208, h68, h2032, fun _ h ↦ absurd h (by simp)⟩ ⟨h12, h13, h14, h15⟩ h0

end NativeRustcX64.XmssVerifyProof
