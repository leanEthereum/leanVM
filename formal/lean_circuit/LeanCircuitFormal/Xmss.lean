module

public import LeanCircuitFormal.Spec.Theorems
public import LeanCircuitFormal.Xmss.Lookups
public import LeanCircuitFormal.Xmss.Sem.Chains
public import LeanCircuitFormal.Xmss.Sem.Path
public import LeanCircuitFormal.Xmss.Sem.Leaf
public import LeanCircuitFormal.Xmss.Sem.Stmt

/-!
# The leanXMSS leaf is sound

A witness satisfying `buildXmssCircuit 16` links its cells (`Ctx.links`); signature row `j` then
holds a claim whose two layers are `LayerLanes` (`chains_layer`, `path_layer`, `leaf_layer`, the
message digest's call), so its signature verifies (`verifyWithKeccak_of_lanes`), and the public
input is the claims' statement digest (`stmt_digest`).
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Circuits.Xmss Hash

/-- Signature `j`'s randomizer on layer `θ`. -/
def sigRand (C : Nat → Nat → Nat → K) (j θ : Nat) : UInt64 × UInt64 :=
  (unw (C 2 j (10 + 2 * θ)), unw (C 2 j (11 + 2 * θ)))

/-- The message digest's message lanes of layer `θ`, as words. -/
def sigMsgWords (C : Nat → Nat → Nat → K) (j θ : Nat) : List UInt64 :=
  if θ = 0 then [unw (C 2 j 4), unw (C 2 j 5), unw (C 2 j 6), unw (C 2 j 7)]
  else [unw (C 2 j 18), unw (C 2 j 19)]

theorem toUInt64_sigKey (C : Nat → Nat → Nat → K) (j θ : Nat) :
    (sigKey C j θ).toUInt64 = unw (C 2 j (8 + θ)) := by
  simp [sigKey]

/-- The message digest's call on signature row `j`, layer `θ`, in words. -/
theorem sig_digest {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    (unw (C 2 j (14 + 2 * θ)), unw (C 2 j (15 + 2 * θ))) =
      h16 ([(sigPP C j).1, (sigPP C j).2,
        (sigKey C j θ).toUInt64 ^^^ address 12 0 (layerHi θ) 0, 0] ++ sigMsgWords C j θ ++
        [(sigRand C j θ).1, (sigRand C j θ).2]) := by
  have hc := L.sigMsgCall j hj θ hθ
  have hm : sigMsg θ (C 2 j) = ([(sigPP C j).1, (sigPP C j).2,
      (sigKey C j θ).toUInt64 ^^^ address 12 0 (layerHi θ) 0, 0] ++ sigMsgWords C j θ ++
      [(sigRand C j θ).1, (sigRand C j θ).2]).map word := by
    rcases (by omega : θ = 0 ∨ θ = 1) with rfl | rfl <;>
      simp [sigMsg, sigMsgWords, sigPP, sigRand, toUInt64_sigKey, word_xor, word_zero, word_unw,
        TWEAK_MSG]
  rw [hm] at hc
  have := kcall_h16 (by rcases (by omega : θ = 0 ∨ θ = 1) with rfl | rfl <;> simp [sigMsgWords]) hc
  simp only [Nat.add_zero] at this
  rwa [show 14 + 2 * θ + 1 = 15 + 2 * θ by omega] at this

/-- Signature row `j`'s layer `θ` in lanes. -/
theorem layer_lanes {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j : Nat} (hj : j < 16) (θ : LeanXmss.Layer) :
    LayerLanes θ (sigPP C j) (sigKey C j θ.val) (sigMsgWords C j θ.val) (sigRand C j θ.val)
      (layerDigits C (2 * j + θ.val)) (layerValues C (2 * j + θ.val)) (pathSib C (2 * j + θ.val))
      (pathNodeAt C (2 * j + θ.val)) := by
  have hθ : θ.val < 2 := θ.isLt
  obtain ⟨hlo, hhi, hsum, hchain⟩ := chains_layer L hj hθ
  obtain ⟨hkey, -, -, -, hpath⟩ := path_layer L hj hθ
  have hd := sig_digest L hj hθ
  refine ⟨hkey, ?_, ?_, hsum, hchain, leaf_layer L hj hθ, hpath⟩
  · rw [← hd]; exact hlo
  · rw [← hd]; exact hhi

/-- Signature row `j`'s signature. -/
def sigOf (C : Nat → Nat → Nat → K) (j : Nat) (hidx : sigKey C j 0 < LeanXmss.lifetime) :
    LeanXmss.Signature :=
  xmssSig (sigKey C j 0) hidx (fun θ ↦ sigRand C j θ.val)
    (fun θ ↦ layerDigits C (2 * j + θ.val)) (fun θ ↦ layerValues C (2 * j + θ.val))
    (fun θ ↦ pathSib C (2 * j + θ.val))

/-- **Signature row `j` holds a verifying signature of its claim.** -/
theorem sig_verifies {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j : Nat} (hj : j < 16) :
    ∃ hidx : sigKey C j 0 < LeanXmss.lifetime,
      LeanXmss.verifyWithKeccak (sigClaimOf C j).1 (sigClaimOf C j).2 (sigOf C j hidx) = true := by
  obtain ⟨hk0, -, htop, hroot0, -⟩ := path_layer L hj (θ := 0) (by decide)
  obtain ⟨-, -, -, hroot1, -⟩ := path_layer L hj (θ := 1) (by decide)
  refine ⟨hk0, ?_⟩
  have h0 := layer_lanes L hj LeanXmss.bottomLayer
  have h1 := layer_lanes L hj LeanXmss.topLayer
  simp only [LeanXmss.bottomLayer, LeanXmss.topLayer] at h0 h1
  simp only [Nat.add_zero, ite_true] at hroot0
  simp only [show (1 : Nat) ≠ 0 from by decide, ite_false] at hroot1
  rw [← htop rfl] at h1
  exact verifyWithKeccak_of_lanes (node := fun θ ↦ pathNodeAt C (2 * j + θ.val))
    (bottom := (unw (C 2 j 18), unw (C 2 j 19))) hk0 h0 hroot0 h1 hroot1

end LeanCircuitFormal.Xmss

namespace LeanCircuitFormal

open Xmss

/-- **The leanXMSS leaf is sound.** -/
theorem xmssLeafSound : XmssLeafSound := by
  intro c hc pi w hw
  have L := (Ctx.mk hc hw).links
  choose hidx hv using fun j : Fin 16 ↦ sig_verifies L j.isLt
  refine ⟨fun j ↦ ((sigClaimOf w.cell j).1, (sigClaimOf w.cell j).2, sigOf w.cell j (hidx j)),
    fun j ↦ hv j, ?_⟩
  simpa using stmt_digest L

end LeanCircuitFormal

end
