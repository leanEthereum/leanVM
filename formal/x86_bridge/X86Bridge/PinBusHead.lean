module

public import X86Bridge.PinBusDefs
public import X86Bridge.PinChildHintsCaps

/-!
# P8's head: `prove_balance`'s layouts are the verifier's bus layouts

`layout(blocks)`'s `mu` (`LeafBalanceModel.layoutOf`, `stack_offsets` as `Mso` models it) is `formal/`'s
`stackOffsets` depth of the blocks' sizes (`mu_eq`, as C9's `side_depth`); so `HeadOk` holds where the blocks'
sizes are the verifier's sides (`KappasOk`, a fact of the model's input) and the sides' depths are ordered as the
Rust asserts (`DepthsOk`, a fact of `formal/`'s layout).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open X86.Pilot.LeafBalanceModel (In Blk)

theorem soOf_eq (bs : List Blk) :
    X86.Pilot.LeafBalanceModel.soOf bs = X86.Pilot.LayoutOf.offsets (bs.map fun b => BitVec.ofNat 64 b.kappa) := by
  unfold X86.Pilot.LeafBalanceModel.soOf X86.Pilot.LayoutOf.offsets
  rw [List.length_map]
  congr 1
  funext j
  show _ = (bs.map fun b : Blk => BitVec.ofNat 64 b.kappa).getD j (BitVec.ofNat 64 (⟨none, [], 0, 0⟩ : Blk).kappa)
  rw [List.getD_map]

/-- **`layout(blocks).mu`** is `formal/`'s `stackOffsets` depth of the blocks' sizes. -/
theorem mu_eq (bs : List Blk) (h30 : ∀ b ∈ bs, b.kappa ≤ 30) (hlen : bs.length ≤ 2 ^ 30) :
    (X86.Pilot.LeafBalanceModel.layoutOf bs).mu = (stackOffsets (bs.map (·.kappa))).2 := by
  have h30' : ∀ n ∈ bs.map (·.kappa), n ≤ 30 := by
    intro n hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
    exact h30 b hb
  have hs := sum_pow_le _ h30'
  have hs' : ((bs.map (·.kappa)).map (2 ^ ·)).sum < 2 ^ 64 := by
    rw [List.length_map] at hs
    have : bs.length * 2 ^ 30 ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul_right _ hlen
    omega
  unfold X86.Pilot.LeafBalanceModel.layoutOf
  simp only
  rw [soOf_eq]
  have hk : (bs.map fun b => BitVec.ofNat 64 b.kappa) = (bs.map (·.kappa)).map (BitVec.ofNat 64) := by
    rw [List.map_map]
    rfl
  unfold X86.Pilot.LayoutOf.offsets
  rw [hk, log2Ceil_mso, stackOffsets_tot, stackOffsets_total]
  unfold wtS
  rw [sum_range_getD (fun x => 2 ^ (x.toNat % 64)), List.map_map]
  have e : ((bs.map (·.kappa)).map ((fun x : BitVec 64 => 2 ^ (x.toNat % 64)) ∘ BitVec.ofNat 64)) =
      (bs.map (·.kappa)).map (2 ^ ·) := by
    refine List.map_congr_left fun k hk' => ?_
    have := h30' k hk'
    simp only [Function.comp_apply, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e, Nat.mod_eq_of_lt hs']

/-- **The model's blocks have the verifier's sides' sizes**, each at most `2^30` rows, at most `2^30` blocks. -/
def KappasOk (L : LeanVM.Protocol.Verifier.Layout) (I : In) : Prop :=
  (I.tr 0).map (·.kappa) = sideLogs [0, L.logMemory, L.logBytecode] L.push ∧
  (I.tr 1).map (·.kappa) = sideLogs [0, L.logMemory, L.logBytecode] L.pull ∧
  (I.tr 2).map (·.kappa) = sideLogs [] L.count ∧
  ∀ t < 3, (∀ b ∈ I.tr t, b.kappa ≤ 30) ∧ (I.tr t).length ≤ 2 ^ 30

/-- **`formal/`'s sides' depths as the Rust asserts them**: pull as deep as push, count no deeper, below 64. -/
def DepthsOk (L : LeanVM.Protocol.Verifier.Layout) : Prop :=
  (busLayout [0, L.logMemory, L.logBytecode] L.pull).depth = busD L ∧ (busLayout [] L.count).depth ≤ busD L ∧
    busD L < 64

/-- **`HeadOk`** from the blocks' sizes and `formal/`'s depths. -/
theorem head_ok {L : LeanVM.Protocol.Verifier.Layout} {I : In} (hK : KappasOk L I) (hD : DepthsOk L)
    (h16 : 16 ≤ I.cols.length) : HeadOk L I := by
  obtain ⟨k0, k1, k2, hb⟩ := hK
  obtain ⟨d1, d2, d64⟩ := hD
  have m : ∀ t < 3, (X86.Pilot.LeafBalanceModel.layoutOf (I.tr t)).mu = (stackOffsets ((I.tr t).map (·.kappa))).2 :=
    fun t ht => mu_eq _ (hb t ht).1 (hb t ht).2
  refine ⟨h16, ?_, ?_, ?_, d64⟩
  · rw [m 1 (by decide), k1, ← d1]
    rfl
  · rw [m 2 (by decide), k2]
    exact d2
  · rw [m 0 (by decide), k0]
    rfl

end X86Bridge.Pin

end
