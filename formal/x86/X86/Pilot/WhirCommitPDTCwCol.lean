module

public import X86.Pilot.WhirCommitPDTColTic2
public import X86.Pilot.WhirCommitPDSDefs

/-!
# `top_layers`' codeword as `layers`' columns

`ticG_tic`: `ticG`'s first `g ≤ r` layers on rows of `nn` words are `tic`'s on rows of `nn 2^(r - g)`. `cwT_col`: word
`w` of slab `s` of block `b` (layer `log_inv_rate`) of `Args.cwT` is `layers`' column at block `b`, layer
`log_inv_rate`, over the `2^g` slabs' word `w` of the codeword (`g = split - log_inv_rate`).
-/

namespace X86.Pilot.WhirCommit

open X86.Pilot.Lay X86.Pilot.TransformCache X86.Pilot.TfB

@[expose] public section

theorem ticG_tic (tw : Nat → BitVec 64 → BitVec 64) (nn : Nat) :
    ∀ g r, g ≤ r → ∀ (L : Nat) (x : BitVec 64) (f : Nat → BitVec 64) (i : Nat),
      ticG tw nn g r L x f i = tic tw (nn * 2 ^ (r - g)) g L x f i
  | 0, r, _, L, x, f, i => by cases r <;> rfl
  | g + 1, r, hr, L, x, f, i => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [ticG, tic]
    rw [show r' + 1 - (g + 1) = r' - g by omega,
      show nn * 2 ^ (r' - g) * 2 ^ g = nn * 2 ^ r' by rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega]
    split <;> rw [ticG_tic tw nn g r' (by omega)]

/-- A slab: `rw 2^(log_domain - split)` words. -/
def Args.slab (a : Args) : Nat := a.rw * 2 ^ (a.ld - a.split)

/-- **`cwT` by columns**: word `w` of slab `s` of block `b` is `layers`' column. -/
theorem cwT_col (a : Args) (h1 : a.lir ≤ a.split) (h2 : a.split ≤ a.ld) (hg : a.split - a.lir < 63) (b : Nat)
    {s w : Nat} (hs : s < 2 ^ (a.split - a.lir)) (hw : w < a.slab) :
    a.cwT (b * a.blk + (s * a.slab + w)) = colF (preP (fun L x => twP a.ld L x) (a.split - a.lir) a.lir
      (BitVec.ofNat 64 b) (a.split - a.lir)) (fun k => a.cw0 (b * a.blk + (k * a.slab + w))) s := by
  have hb : a.blk = a.slab * 2 ^ (a.split - a.lir) := by
    unfold Args.blk Args.slab
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hlt : s * a.slab + w < a.blk := by
    rw [hb]
    have := Nat.mul_le_mul_right a.slab (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ _)] at this
    omega
  have hpos : 0 < a.blk := by omega
  have hd : (b * a.blk + (s * a.slab + w)) / a.blk = b := by
    rw [Nat.mul_comm b, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hm : (b * a.blk + (s * a.slab + w)) % a.blk = s * a.slab + w := by
    rw [Nat.mul_comm b, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  unfold Args.cwT
  rw [hd, hm, ticG_tic _ _ _ _ (by omega),
    show a.rw * 2 ^ (a.ld - a.lir - (a.split - a.lir)) = a.slab by unfold Args.slab; congr 2; omega,
    tic_col _ hw _ _ _ _ _ hs, CT.col_tic_all _ _ hg _ _ _ _ hs]

end

end X86.Pilot.WhirCommit
