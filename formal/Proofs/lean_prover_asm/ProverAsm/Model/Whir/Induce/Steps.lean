module

public import ProverAsm.Model.Whir.Induce.Transpose

/-!
# A step of the transposed NTT on a buffer

Both passes of the sparse induction hold some positions of the domain in a buffer, entry `x` at
the position `G x`, and butterfly blocks of `2·half` entries, the halves `half` apart, which are
blocks of `2^(s+1)` positions, the halves `2^s` apart. `butterfly_partialT`: a butterfly with its
block's twiddle takes the block from step `s` to step `s + 1`. `layer_partialT`: so do the
butterflies of a list of distinct blocks, each on its own block. `partialT_block_zero`: a block
of positions without a nonzero holds zero at both steps, so a layer may skip it.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover

/-- The positions of a buffer's block of `2·half` entries at `lo` are block `B` of `2^(s+1)`
positions, the halves `2^s` apart, in order. -/
def BlockMap (G : Nat → Nat) (s B lo half : Nat) : Prop :=
  ∀ u < half, ∃ U < 2 ^ s, G (lo + u) = B * 2 ^ (s + 1) + U ∧ G (lo + half + u) = B * 2 ^ (s + 1) + 2 ^ s + U

/-- **One butterfly**: with the twiddle of block `B`, it takes the block from step `s` to step
`s + 1`. -/
theorem butterfly_partialT (L : List (Nat × E)) (s B : Nat) (hs : s < 64) (data : Array E)
    (lo half : Nat) (hsize : lo + 2 * half ≤ data.size) (G : Nat → Nat) (hG : BlockMap G s B lo half)
    (hd : ∀ x, lo ≤ x → x < lo + 2 * half → data.getD x 0 = partialT L s (G x)) (x : Nat) :
    (transposeButterflyExt (hatAt s (B * 2 ^ (s + 1))) data lo half).getD x 0 =
      if lo ≤ x ∧ x < lo + 2 * half then partialT L (s + 1) (G x) else data.getD x 0 := by
  rw [transposeButterflyExt_getD _ _ _ _ _ hsize, bfAfter]
  by_cases htop : lo ≤ x ∧ x < lo + half
  · obtain ⟨U, hU, h0, h1⟩ := hG (x - lo) (by omega)
    rw [show lo + (x - lo) = x by omega] at h0
    rw [show lo + half + (x - lo) = x + half by omega] at h1
    rw [ite_of_pos htop, ite_of_pos (by omega), hd x htop.1 (by omega), hd (x + half) (by omega) (by omega),
      h0, h1, (partialT_step L s B U hs hU).1]
  · rw [ite_of_neg htop]
    by_cases hbot : lo + half ≤ x ∧ x < lo + half + half
    · obtain ⟨U, hU, h0, h1⟩ := hG (x - lo - half) (by omega)
      rw [show lo + (x - lo - half) = x - half by omega] at h0
      rw [show lo + half + (x - lo - half) = x by omega] at h1
      rw [ite_of_pos hbot, ite_of_pos (by omega), hd x (by omega) (by omega),
        hd (x - half) (by omega) (by omega), h0, h1, (partialT_step L s B U hs hU).2]
    · rw [ite_of_neg hbot, ite_of_neg (by omega)]

theorem div_eq_iff_block (x b n : Nat) (hn : 0 < n) : x / n = b ↔ b * n ≤ x ∧ x < b * n + n := by
  rw [Nat.div_eq_iff hn]
  omega

/-- **A layer on distinct blocks**: the butterflies of the blocks of `bs`, block `b` at
`b·(2·half)` with the twiddle of its block `Bof b` of positions, take the listed blocks from step
`s` to step `s + 1` and leave the rest. -/
theorem layer_partialT (L : List (Nat × E)) (s : Nat) (hs : s < 64) (half : Nat) (hh : 0 < half)
    (G : Nat → Nat) (Bof : Nat → Nat) (tw : Nat → K) :
    ∀ (bs : List Nat) (data : Array E), bs.Nodup →
      (∀ b ∈ bs, (b + 1) * (2 * half) ≤ data.size) →
      (∀ b ∈ bs, tw b = hatAt s (Bof b * 2 ^ (s + 1))) →
      (∀ b ∈ bs, BlockMap G s (Bof b) (b * (2 * half)) half) →
      (∀ x, x / (2 * half) ∈ bs → data.getD x 0 = partialT L s (G x)) →
      ∀ x, (bs.foldl (fun d b ↦ transposeButterflyExt (tw b) d (b * (2 * half)) half) data).getD x 0 =
        if x / (2 * half) ∈ bs then partialT L (s + 1) (G x) else data.getD x 0
  | [], data, _, _, _, _, _, x => by simp
  | b :: bs, data, hnd, hsize, htw, hG, hd, x => by
    have hn : 0 < 2 * half := by omega
    rw [List.foldl_cons]
    have hb : (b + 1) * (2 * half) ≤ data.size := hsize b (List.mem_cons_self ..)
    have hstep := butterfly_partialT L s (Bof b) hs data (b * (2 * half)) half
      (by rw [Nat.succ_mul] at hb; omega) G (hG b (List.mem_cons_self ..))
      (fun x h1 h2 ↦ hd x (by
        rw [(div_eq_iff_block x b _ hn).mpr ⟨h1, by omega⟩]; exact List.mem_cons_self ..))
    rw [← htw b (List.mem_cons_self ..)] at hstep
    have hsz := size_transposeButterflyExt (tw b) data (b * (2 * half)) half
    have hnd' := List.nodup_cons.mp hnd
    rw [layer_partialT L s hs half hh G Bof tw bs _ hnd'.2
      (fun b' hb' ↦ by rw [hsz]; exact hsize b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' ↦ htw b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' ↦ hG b' (List.mem_cons_of_mem _ hb'))
      (fun x hx ↦ by
        have hxb : x / (2 * half) ≠ b := fun h ↦ hnd'.1 (h ▸ hx)
        rw [hstep x, ite_of_neg (fun h ↦ hxb ((div_eq_iff_block x b _ hn).mpr ⟨h.1, by omega⟩))]
        exact hd x (List.mem_cons_of_mem _ hx)) x, hstep x]
    by_cases hx : x / (2 * half) = b
    · have := (div_eq_iff_block x b _ hn).mp hx
      rw [ite_of_pos (show x / (2 * half) ∈ b :: bs by rw [hx]; exact List.mem_cons_self ..)]
      by_cases hx' : x / (2 * half) ∈ bs
      · rw [ite_of_pos hx']
      · rw [ite_of_neg hx', ite_of_pos ⟨this.1, by omega⟩]
    · by_cases hx' : x / (2 * half) ∈ bs
      · rw [ite_of_pos hx', ite_of_pos (List.mem_cons_of_mem _ hx')]
      · rw [ite_of_neg hx', ite_of_neg (fun h ↦ hx ((div_eq_iff_block x b _ hn).mpr ⟨h.1, by omega⟩)),
          ite_of_neg (by simp [hx, hx'])]

/-- **A block without a nonzero holds zero**, at step `s` and at step `s + 1`. -/
theorem partialT_block_zero (L : List (Nat × E)) (s B U : Nat) (hU : U < 2 ^ (s + 1))
    (h : ∀ qw ∈ L, qw.1 >>> (s + 1) ≠ B) :
    partialT L s (B * 2 ^ (s + 1) + U) = 0 ∧ partialT L (s + 1) (B * 2 ^ (s + 1) + U) = 0 := by
  have hB := (div_mod_two_pow B U (s + 1) hU).1
  refine ⟨partialT_eq_zero L s _ fun qw hqw he ↦ h qw hqw ?_, partialT_eq_zero L (s + 1) _ fun qw hqw he ↦
    h qw hqw (he.trans hB)⟩
  rw [Nat.shiftRight_add, he, ← Nat.shiftRight_add, hB]

end ProverAsm.Model.Whir.Induce

end
