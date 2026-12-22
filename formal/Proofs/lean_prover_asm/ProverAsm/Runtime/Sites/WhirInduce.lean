module

public import ProverAsm.Runtime.Sites.Whir
public import ProverAsm.Model.Whir.Induce.Equiv
public import ProverAsm.Model.Whir.Induce.LanesEquiv

/-!
# The WHIR induction's and lanes' dispatch sites are the C10 sites' tasks

Each parallel loop of the induction and lane models (`ProverAsm.Model.Whir.Induce`) is an instance
of its site's minimal model in `Sites/Whir.lean`, so the site's determinism lemma concludes about
the model's function:

- `induce_basis`'s output (`induceBasis_site`): every tiling of its chunks of `2^lo` outputs writes
  the model's `induceBasis`, which is `queryTableA` (`induceBasis_eq`).
- `induce_basis`'s packed weights (`inducePacked_site`): every tiling of its chunks of `groups`
  packs writes the model's `packWeights`. `groups = padded / 8` is positive exactly when there is a
  query (`groups_pos`); every caller has at least `12`: `induce_basis_auto` runs on a non-final
  level's `config.queries[level]` queries (`recursive_prover_with_prepared_basis`), which are
  `whir_queries`' entries, the specification's `queryTable` (`Spec/Verifier/Parameters.lean`), whose
  every entry is between `12` and `226`.
- `fold_lanes` (`foldLanes_site`): every tiling of its chunks of `512` words writes the model's
  folded lane, `Σ_l weights[l]·lane_l` (`foldLanes_spec`).
- Pass 1 of `transpose_forward_ntt_sparse_ext` (`transposeWindows_site`): the site's address is the
  model's (`stagePos_eq`), so window `w` owns the model's slots `stageIdx w c e`, and every tiling
  writes there the model's step-`lw` values (`pass1_spec`).
- Pass 2 (`transposeStrips_site`): the site's address is the model's (`keptPos_eq`), and every
  tiling writes the model's `kept`, the replicas' sum (`pass2_spec`).
-/

namespace ProverAsm.Runtime

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt ProverAsm.Model.Whir.Induce

@[expose] public section

/-! ## `induce_basis` -/

/-- **Every tiling of `induce_basis`' output chunks writes the query table.** -/
theorem induceBasis_site (m : Nat) (hm : m < 64) (queries : List Nat) (weights : List E)
    (hlen : weights.length = queries.length) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((2 ^ m + 2 ^ (m / 2) - 1) / 2 ^ (m / 2)) cs) (hr : Reorder cs π) (v : Nat → E) :
    runClaims (loopEff (mapRange (chunkLo (2 ^ (m / 2))) (chunkHi (2 ^ (m / 2)) (2 ^ m))
        (fun j _ ↦ (induceBasis m (evalSkAtVks m) queries weights).getD j 0))) π v =
      fun j ↦ if j < 2 ^ m then (queryTableA m queries weights).getD j 0 else v j := by
  rw [induceBasis_deterministic _ ht hr v, induceBasis_eq m hm queries weights hlen]

/-- `groups`, the packs of eight queries, is positive exactly when there is a query. -/
theorem groups_pos (n : Nat) : 0 < (n + 7) / 8 * 8 / 8 ↔ 0 < n := by
  rw [Nat.mul_div_cancel _ (by decide)]; omega

/-- **Every tiling of `induce_basis`' packing chunks writes the model's packs**, for at least one
query. -/
theorem inducePacked_site (weights : List E) (high : Array K) (k n : Nat) (hn : 0 < n) {T : Nat}
    {cs π : List Claim}
    (ht : Tiles T 0 (((n + 7) / 8 * 8 / 8 <<< k + (n + 7) / 8 * 8 / 8 - 1) / ((n + 7) / 8 * 8 / 8)) cs)
    (hr : Reorder cs π) (v : Nat → Weights8) :
    runClaims (loopEff (mapRange (chunkLo ((n + 7) / 8 * 8 / 8))
        (chunkHi ((n + 7) / 8 * 8 / 8) ((n + 7) / 8 * 8 / 8 <<< k))
        (fun j _ ↦ (packWeights weights high k ((n + 7) / 8 * 8 / 8)).getD j (Vector.replicate 8 0)))) π v =
      fun j ↦ if j < (n + 7) / 8 * 8 / 8 <<< k then
        (packWeights weights high k ((n + 7) / 8 * 8 / 8)).getD j (Vector.replicate 8 0) else v j :=
  inducePacked_deterministic _ ((groups_pos n).mpr hn) ht hr v

/-! ## `fold_lanes` -/

/-- **Every tiling of `fold_lanes`' chunks writes the folded lane.** -/
theorem foldLanes_site (stack : Array K) (laneBlock : Nat) (wts : Array E) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((laneBlock + 512 - 1) / 512) cs) (hr : Reorder cs π) (v : Nat → E) :
    runClaims (loopEff (mapRange (chunkLo 512) (chunkHi 512 laneBlock)
        (fun j _ ↦ (foldLanes stack laneBlock wts).getD j 0))) π v =
      fun j ↦ if j < laneBlock then
        ∑ l ∈ Finset.range (min (stack.size / laneBlock) wts.size), wts.getD l 0 * ofK (stack.getD (l * laneBlock + j) 0)
      else v j := by
  rw [foldLanes_deterministic _ ht hr v]
  funext j
  split
  · exact (foldLanes_spec stack laneBlock wts).2 j ‹_›
  · rfl

/-! ## The sparse transform's passes -/

/-- The site's pass-1 address is the model's. -/
theorem stagePos_eq (lw k sl w c e : Nat) (hsl : sl ≤ lw) (he : e < 2 ^ sl) :
    ProverAsm.Runtime.stagePos (2 ^ k) (2 ^ (lw - sl)) (2 ^ sl) w (c * 2 ^ sl + e) = stageIdx lw k sl w c e := by
  have hd : (c * 2 ^ sl + e) / 2 ^ sl = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt he, Nat.zero_add]
  have hm : (c * 2 ^ sl + e) % 2 ^ sl = e := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  have hw : 2 ^ lw = 2 ^ (lw - sl) * 2 ^ sl := by rw [← pow_add]; congr 1; omega
  rw [ProverAsm.Runtime.stagePos, hd, hm, stageIdx, hw]
  ring

/-- The site's pass-2 address is the model's: row `r`, column `c·2^sl + e`. -/
theorem keptPos_eq (lw sl c r e : Nat) (hsl : sl ≤ lw) (he : e < 2 ^ sl) :
    keptPos (2 ^ (lw - sl)) (2 ^ sl) c (r * 2 ^ sl + e) = r * 2 ^ lw + c * 2 ^ sl + e := by
  have hd : (r * 2 ^ sl + e) / 2 ^ sl = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt he, Nat.zero_add]
  have hm : (r * 2 ^ sl + e) % 2 ^ sl = e := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  have hw : 2 ^ lw = 2 ^ (lw - sl) * 2 ^ sl := by rw [← pow_add]; congr 1; omega
  rw [keptPos, hd, hm, hw]
  ring

/-- What pass 1's window does to a stage slot: the model's value if the slot's owner is occupied. -/
def stageWrite (occupied : Array Bool) (stage : Array E) (k lw sl p : Nat) (x : E) : E :=
  if occupied.getD ((stageOwner (2 ^ k) (2 ^ (lw - sl)) (2 ^ sl) p).getD 0) false = true then stage.getD p 0 else x

/-- **Every tiling of pass 1's windows writes the model's step-`lw` values** in the strips of the
occupied windows. -/
theorem transposeWindows_site (L : List (Nat × E)) (hs : L.Pairwise (fun a b ↦ a.1 ≤ b.1)) (logD lw k R sl : Nat)
    (g : Geom logD lw k R sl) (occupied : Array Bool) (hocc : occupied.size = 2 ^ (R + k)) (chunk : Nat)
    (hc : 0 < chunk) {T : Nat} {cs π : List Claim} (ht : Tiles T 0 (2 ^ R * 2 ^ k) cs) (hr : Reorder cs π)
    (v : Nat → E) (w : Nat) (hw : w < occupied.size) (hwo : occupied.getD w false = true)
    (c : Nat) (hcl : c < 2 ^ (lw - sl)) (e : Nat) (he : e < 2 ^ sl) :
    runClaims (loopEff (mapOwn (ownerOf (stageOwner (2 ^ k) (2 ^ (lw - sl)) (2 ^ sl)))
        (stageWrite occupied (pass1 (AdditiveNtt.standard logD) L occupied logD lw (2 ^ k) (2 ^ k * 2 ^ lw)
          (2 ^ sl) chunk) k lw sl))) π v (stageIdx lw k sl w c e) =
      partialT L lw (w * 2 ^ lw + c * 2 ^ sl + e) := by
  have hsl := g.hsl
  rw [transposeWindows_deterministic (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _) _ ht hr v]
  have hlt : stageIdx lw k sl w c e < 2 ^ R * 2 ^ (lw - sl) * 2 ^ k * 2 ^ sl := by
    have := stageIdx_lt lw k sl R w c e hsl (by rw [← hocc]; exact hw) hcl he
    have h2 : 2 ^ (R + k + lw) = 2 ^ R * 2 ^ (lw - sl) * 2 ^ k * 2 ^ sl := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    omega
  have hown : stageOwner (2 ^ k) (2 ^ (lw - sl)) (2 ^ sl) (stageIdx lw k sl w c e) = some w :=
    (stageOwner_iff (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _) w _).mpr
      ⟨c * 2 ^ sl + e, by
        have := Nat.mul_le_mul_right (2 ^ sl) (show c + 1 ≤ 2 ^ (lw - sl) by omega)
        rw [Nat.succ_mul] at this; omega, stagePos_eq lw k sl w c e hsl he⟩
  beta_reduce
  rw [ite_eq_left hlt, stageWrite, hown, Option.getD_some, ite_eq_left hwo]
  exact (pass1_spec L hs logD lw k R sl g occupied hocc chunk hc).2 w hw hwo c hcl e he

/-- **Every tiling of pass 2's strips writes the model's `kept`**, the replicas' sum at every
position of the message domain. -/
theorem transposeStrips_site (L : List (Nat × E)) (lw k R sl : Nat) (hsl : sl ≤ lw) (hs' : lw + k ≤ 64)
    (occupied : Array Bool) (stage : Array E) (hst : StageOk L lw k R sl occupied stage)
    (plans : List (List (List (Nat × K)))) (hplans : PlansOk L lw k R plans) (chunk : Nat) (hc : 0 < chunk)
    {T : Nat} {cs π : List Claim} (ht : Tiles T 0 (2 ^ (lw - sl)) cs) (hr : Reorder cs π) (v : Nat → E) :
    runClaims (loopEff (mapOwn (ownerOf (keptOwner (2 ^ k) (2 ^ (lw - sl)) (2 ^ sl)))
        (fun p _ ↦ (pass2 occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) (2 ^ lw) (2 ^ R) chunk).getD p 0)))
        π v =
      fun p ↦ if p < 2 ^ k * 2 ^ lw then keptVal L lw k R p else v p := by
  have hw : 2 ^ k * 2 ^ (lw - sl) * 2 ^ sl = 2 ^ k * 2 ^ lw := by
    rw [Nat.mul_assoc, ← pow_add]; congr 2; omega
  rw [transposeStrips_deterministic _ ht hr v, hw]
  funext p
  split
  · exact (pass2_spec L lw k R sl hsl hs' occupied stage hst plans hplans chunk hc).2 p ‹_›
  · rfl

end

end ProverAsm.Runtime
