/-
  LeanVM.Guest.B1.Sig.XmssPops

  What `verify_lean_xmss` pops at the honest words: each hinted run's words are its hint's entry.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestTop
public import LeanVM.Guest.Pops
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `verify_lean_xmss`'s pushes, honestly

The honest words of each run a hint fills are the entry the signature's hints push
(`xmssHints`, through `xmssHints_eq`): the claim's hint (`xh_claimHint`), the randomizer
(`xh_randHint`), the stream's edge (`xh_edgeHint`), the index's shifts and windows (`xh_indexHint`,
`xh_windowsHint`), the digit groups (`xh_digitsHint`), the chains' starts (`xh_startsHint`), the
stream (`xh_gridHint`), the siblings (`xh_sibsHint`) and the Q cells (`xh_qHint`). The guest pops
them in the order of `xmssHints`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Memory
open HashSig LeanXmss

@[expose] public section

/-- A list's entries, read back from the front. -/
theorem xp_map_getD_range {α : Type} (l : List α) (d : α) {n : ℕ} (hn : l.length = n) :
    (List.range n).map (fun i => l.getD i d) = l := by
  subst hn
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- Chunks `f 0, …, f (n - 1)`, each `k` long, are `k n` long. -/
theorem xp_length_flatMap {α : Type} {k : ℕ} (f : ℕ → List α) (hf : ∀ m, (f m).length = k) :
    ∀ n, ((List.range n).flatMap f).length = k * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, xp_length_flatMap f hf n]
    simp [hf, Nat.mul_succ]

/-- Entry `k m + z` of the chunks `f 0, …, f (n - 1)`, each `k` long, is entry `z` of `f m`. -/
theorem xp_getD_flatMap_range {α : Type} {k : ℕ} (f : ℕ → List α) (hf : ∀ m, (f m).length = k) (d : α) :
    ∀ {n m z : ℕ}, m < n → z < k → ((List.range n).flatMap f).getD (k * m + z) d = (f m).getD z d
  | 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, z, hm, hz => by
    have hl : ∀ n, ((List.range n).flatMap f).length = k * n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · rw [List.getD_append _ _ _ _ (by
        rw [hl]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h))]
      exact xp_getD_flatMap_range f hf d h hz
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
      simp

/-- A value's two cells. -/
theorem length_bytesCells (v : List UInt8) : (bytesCells v).length = 2 := rfl

/-- Four digits, most significant first, folded back into their byte. -/
theorem fold4_digits {v : ℕ} (hv : v < 256) :
    [byteDigit v 0, byteDigit v 1, byteDigit v 2, byteDigit v 3].foldl (fun b d => 4 * b + d) 0 = v := by
  simp only [List.foldl, byteDigit]
  norm_num
  omega

/-! ## The honest pushes -/

section Pushes

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xh_claimHint :
    (List.range (guest_const% CLAIM_HINT)).map (fun i => xHonestAt rd p pk e m sig (.h i)) =
      claimHint (xdRoot pk) (xdP pk) m.bytes.toList :=
  xp_map_getD_range _ 0 (by rw [claimHint_eq xd_len_P xd_len_msg]; rfl)

theorem xh_randHint :
    (List.range 2).map (fun j => xHonestAt rd p pk e m sig (.rnd j)) = randomizerHint (xdR sig) :=
  xp_map_getD_range _ 0 (length_bytesCells _)

theorem xh_edgeHint :
    (List.range 2).map (fun j => xHonestAt rd p pk e m sig (.edge j)) = (keyStream (xdEnds pk e m sig)).2 :=
  xp_map_getD_range _ 0 (by rw [keyStream_edges (length_xdEnds pk e m sig)]; rfl)

theorem xh_indexHint :
    (List.range 4).map (fun w => xHonestAt rd p pk e m sig (.his w)) =
      ((List.range 4).map fun v ↦ e.val / 2 ^ (8 * v)).map lowWord := by
  rw [List.map_map]
  rfl

theorem xh_windowsHint :
    (List.range 4).map (fun w => xHonestAt rd p pk e m sig (.win w)) =
      ((List.range 4).map fun v ↦ e.val / 2 ^ (8 * v)).map fun x ↦ count (x % 2 ^ 8) := by
  rw [List.map_map]
  rfl

/-- **The digit groups** are the digest's bytes in the exponent. -/
theorem xh_digitsHint :
    (List.range 20).map (fun g => xHonestAt rd p pk e m sig (.grp g)) =
      digitHints ((List.range 80).map fun i ↦ xDigit (xdD pk e m sig) i) := by
  set ds := (List.range 80).map fun i ↦ xDigit (xdD pk e m sig) i with hds
  have hlen : ds.length = 80 := by simp [hds]
  have hget : ∀ k (hk : k < 80), ds[k]'(by omega) = byteDigit (xdByte pk e m sig (k / 4)) (k % 4) := by
    intro k hk
    simp [hds, xDigit, xdByte]
  unfold digitHints
  rw [hlen, show (80 + digitGroup - 1) / digitGroup = 20 from rfl]
  refine List.map_congr_left fun g hg => ?_
  have hg := List.mem_range.mp hg
  have e : (ds.drop (digitGroup * g)).take digitGroup = [ds[4 * g]'(by omega), ds[4 * g + 1]'(by omega),
      ds[4 * g + 2]'(by omega), ds[4 * g + 3]'(by omega)] := by
    refine List.ext_getElem (by simp [hlen, digitGroup]; omega) fun j h1 h2 => ?_
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.getElem_take, List.getElem_drop]
    interval_cases j <;> simp [digitGroup]
  rw [e, hget _ (by omega), hget _ (by omega), hget _ (by omega), hget _ (by omega)]
  simp only [show 4 * g / 4 = g by omega, show (4 * g + 1) / 4 = g by omega, show (4 * g + 2) / 4 = g by omega,
    show (4 * g + 3) / 4 = g by omega, show 4 * g % 4 = 0 by omega, show (4 * g + 1) % 4 = 1 by omega,
    show (4 * g + 2) % 4 = 2 by omega, show (4 * g + 3) % 4 = 3 by omega]
  rw [fold4_digits (xdByte_lt g)]
  rfl

/-- **The chains' starts** are their hint, chain by chain. -/
theorem xh_startsHint :
    (List.range 160).map (fun k => xHonestAt rd p pk e m sig (.start k)) =
      (List.range 80).flatMap fun i ↦ bytesCells (xdVal sig i) := by
  refine List.ext_getElem (by rw [xp_length_flatMap _ (fun _ => length_bytesCells _)]; simp) fun k h1 h2 => ?_
  have hk : k < 160 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ (0 : E) h2]
  have h := xp_getD_flatMap_range (fun i => bytesCells (xdVal sig i)) (fun _ => length_bytesCells _) (0 : E)
    (n := 80) (m := k / 2) (z := k % 2) (by omega) (Nat.mod_lt _ (by norm_num))
  rw [show 2 * (k / 2) + k % 2 = k by omega] at h
  rw [h]
  rfl

theorem xh_gridHint :
    (List.range 97).map (fun k => xHonestAt rd p pk e m sig (.st (k + 1))) = (keyStream (xdEnds pk e m sig)).1 :=
  xp_map_getD_range _ 0 (by rw [keyStream_cells (length_xdEnds pk e m sig)]; simp)

/-- **The siblings** are the path's, level by level. -/
theorem xh_sibsHint :
    (List.range 64).map (fun k => xHonestAt rd p pk e m sig (.sib k)) =
      (List.range 32).flatMap fun l ↦ bytesCells (xdSib sig l) := by
  refine List.ext_getElem (by rw [xp_length_flatMap _ (fun _ => length_bytesCells _)]; simp) fun k h1 h2 => ?_
  have hk : k < 64 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ (0 : E) h2]
  have h := xp_getD_flatMap_range (fun l => bytesCells (xdSib sig l)) (fun _ => length_bytesCells _) (0 : E)
    (n := 32) (m := k / 2) (z := k % 2) (by omega) (Nat.mod_lt _ (by norm_num))
  rw [show 2 * (k / 2) + k % 2 = k by omega] at h
  rw [h]
  rfl

theorem xh_qHint : (List.range 48).map (fun k => xHonestAt rd p pk e m sig (.q k)) = lxQ e.val :=
  xp_map_getD_range _ 0 (by simp [lxQ, lxWindow, LeanXmss.logLifetime, List.range'])

end Pushes

/-! ## The pops -/

/-- **A leanXMSS signature's hints as the guest pops them**: the claim's hint, the randomizer, the
stream's edge, the index, the windows, the digit groups, the chains' starts, the stream, the
siblings, the Q cells. -/
def xmssPops (pk : PublicKey) (m : Message) (sig : Signature) : List Pop :=
  xdHints pk sig.fields.leafIndex m sig

/-- **The guest's pops are the hints, stream by stream.** -/
theorem xmssPops_sameStreams (pk : PublicKey) (m : Message) (sig : Signature) :
    SameStreams (xmssPops pk m sig) (xmssHints pk.fields m sig.fields) :=
  SameStreams.of_eq (xmssHints_eq pk sig.fields.leafIndex m sig rfl).symm

end
end LeanVM.Guest.B1.Sig
