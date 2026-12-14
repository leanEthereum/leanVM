/-
  LeanVM.Guest.B1.Sig.XmssPops

  What `verify_lean_xmss` pops at the honest words: each hinted run's words are its hint's entry.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonest
public import LeanVM.Guest.Pops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`'s pushes, honestly

The honest words of each run a hint fills are the entry the signature's hints push
(`Prover.xmssHints`): the claim's hint (`xh_claimHint`), the index's shifts and windows
(`xh_indexHint`, `xh_windowsHint`), the Q cells (`xh_qHint`), the grid and its edges
(`xh_gridHint`, `xh_edgesHint`), the siblings (`xh_sibsHint`), the randomizer (`xh_randHint`), the
digit groups (`xh_digitsHint`), and the chains' starts (`xh_startsHint`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Memory

@[expose] public section

/-- A value's two cells. -/
theorem length_valueCells (v : HashSig.Digest) : (valueCells v).length = 2 := by
  simp [valueCells_eq, Prover.cellsOfBytes, HashSig.littleEndianBytes]

/-- Four digits, most significant first, folded back into their byte. -/
theorem fold4_digits {v : ℕ} (hv : v < 256) :
    [byteDigit v 0, byteDigit v 1, byteDigit v 2, byteDigit v 3].foldl (fun b d => 4 * b + d) 0 = v := by
  simp only [List.foldl, byteDigit]
  norm_num
  omega

/-- **A digest's digit groups**, as the guest hints them, are its bytes in the exponent. -/
theorem digits_groups (D : HashSig.Digest) :
    (List.range 18).map (fun g => gen ^ (D.toNat / 2 ^ (8 * g) % 256)) =
      Prover.digitHints ((List.finRange LeanXmss.chainCount).map fun i ↦
        (HashSig.digestDigits D i : HashSig.WinternitzDigit).val) := by
  set ds := (List.finRange LeanXmss.chainCount).map fun i ↦
    (HashSig.digestDigits D i : HashSig.WinternitzDigit).val with hds
  have hlen : ds.length = 72 := by simp [hds, LeanXmss.chainCount]
  have hget : ∀ k (hk : k < 72), ds[k]'(by omega) = byteDigit (D.toNat / 2 ^ (8 * (k / 4)) % 256) (k % 4) := by
    intro k hk
    simp only [hds, List.getElem_map, List.getElem_finRange]
    exact digestDigits_val _ hk
  unfold Prover.digitHints Prover.digitGroup
  rw [hlen, show (72 + 4 - 1) / 4 = 18 from rfl]
  refine List.map_congr_left fun g hg => ?_
  have hg := List.mem_range.mp hg
  have e : (ds.drop (4 * g)).take 4 = [ds[4 * g]'(by omega), ds[4 * g + 1]'(by omega), ds[4 * g + 2]'(by omega),
      ds[4 * g + 3]'(by omega)] := by
    refine List.ext_getElem (by simp [hlen]; omega) fun j h1 h2 => ?_
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.getElem_take, List.getElem_drop]
    interval_cases j <;> simp
  rw [e, hget _ (by omega), hget _ (by omega), hget _ (by omega), hget _ (by omega)]
  simp only [show 4 * g / 4 = g by omega, show (4 * g + 1) / 4 = g by omega, show (4 * g + 2) / 4 = g by omega,
    show (4 * g + 3) / 4 = g by omega, show 4 * g % 4 = 0 by omega, show (4 * g + 1) % 4 = 1 by omega,
    show (4 * g + 2) % 4 = 2 by omega, show (4 * g + 3) % 4 = 3 by omega]
  rw [fold4_digits (Nat.mod_lt _ (by norm_num))]
  rfl

/-! ## The honest pushes -/

section Pushes

variable {rd : Reader} {bb p : E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields}

theorem xh_claimHint :
    (List.range (guest_const% LX_CLAIM_HINT)).map (fun i => xHonest rd bb p pk m sig (.c i)) =
      Prover.lxClaimHint (Node.LeanXmssClaim.cells (pk.toPublicKey, m)) :=
  map_getD_range _ 0 (by simp [Prover.lxClaimHint, Prover.claimHint])

theorem xh_indexHint :
    (List.range 4).map (fun w => xHonest rd bb p pk m sig (.his w)) =
      ((List.range (LeanXmss.logLifetime / Prover.lxWindow)).map fun v ↦
        sig.leafIndex.val / 2 ^ (Prover.lxWindow * v)).map fun x ↦ ofK (K.ofBits x) := by
  rw [List.map_map]
  rfl

theorem xh_windowsHint :
    (List.range 4).map (fun w => xHonest rd bb p pk m sig (.win w)) =
      ((List.range (LeanXmss.logLifetime / Prover.lxWindow)).map fun v ↦
        sig.leafIndex.val / 2 ^ (Prover.lxWindow * v)).map fun x ↦ Prover.count (x % 2 ^ Prover.lxWindow) := by
  rw [List.map_map]
  rfl

theorem xh_qHint : (List.range 24).map (fun k => xHonest rd bb p pk m sig (.q k)) = Prover.lxQ sig.leafIndex.val :=
  map_getD_range _ 0 (by simp [Prover.lxQ, Prover.windowQ, Prover.lxWindow, LeanXmss.logLifetime])

theorem xh_gridHint :
    (List.range 80).map (fun k => xHonest rd bb p pk m sig (.st (k + 1))) = (xhGrid pk m sig).1 := by
  refine map_getD_range _ 0 ?_
  simp only [xhGrid, Prover.keyGrid, List.length_map, List.length_range, length_xhValues]

theorem xh_edgesHint :
    (List.range 2).map (fun j => xHonest rd bb p pk m sig (.edge j)) = (xhGrid pk m sig).2 := by
  refine map_getD_range _ 0 ?_
  simp only [xhGrid, Prover.keyGrid, length_xhValues]
  rfl

theorem xh_sibsHint :
    (List.range 64).map (fun k => xHonest rd bb p pk m sig (.sib k)) =
      (List.finRange LeanXmss.logLifetime).flatMap fun l ↦ valueCells (sig.authenticationPath l) := by
  have e : (List.finRange LeanXmss.logLifetime).flatMap (fun l ↦ valueCells (sig.authenticationPath l)) =
      (List.range 32).flatMap fun l ↦ valueCells (xhSib sig l) := by
    show (List.finRange 32).flatMap _ = _
    have hr : (List.finRange 32).map Fin.val = List.range 32 :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [← hr, List.flatMap_map]
    congr 1
    funext l
    have hl : l.val < LeanXmss.logLifetime := l.isLt
    show _ = valueCells (xhSib sig l.val)
    simp only [xhSib, hl, ↓reduceDIte]
  rw [e]
  refine List.ext_getElem (by rw [length_flatMap_chunks _ (fun _ => length_valueCells _)]; simp) fun k h1 h2 => ?_
  have hk : k < 64 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ (0 : E) h2]
  have h := getD_flatMap_range (fun l => valueCells (xhSib sig l)) (fun _ => length_valueCells _) (0 : E)
    (n := 32) (m := k / 2) (z := k % 2) (by omega) (Nat.mod_lt _ (by norm_num))
  rw [show 2 * (k / 2) + k % 2 = k by omega] at h
  rw [h]
  rfl

theorem xh_randHint :
    (List.range 3).map (fun j => xHonest rd bb p pk m sig (.rand j)) =
      Prover.randomizerHint (HashSig.littleEndianBytes 18 sig.randomizer) :=
  map_getD_range _ 0 rfl

theorem xh_digitsHint :
    (List.range 18).map (fun g => xHonest rd bb p pk m sig (.grp g)) =
      Prover.digitHints ((List.finRange LeanXmss.chainCount).map fun i ↦
        (HashSig.digestDigits (xhD pk m sig) i : HashSig.WinternitzDigit).val) :=
  digits_groups _

/-- **The chains' starts** are their hint, chain by chain. -/
theorem xh_startsHint :
    (List.range 144).map (fun k => xHonest rd bb p pk m sig (.start k)) =
      (List.finRange LeanXmss.chainCount).flatMap fun i ↦ valueCells (sig.chainValues i) := by
  have e : (List.finRange LeanXmss.chainCount).flatMap (fun i ↦ valueCells (sig.chainValues i)) =
      (List.range 72).flatMap fun i ↦ valueCells (xhChainAt pk m sig i 0) := by
    show (List.finRange 72).flatMap _ = _
    have hr : (List.finRange 72).map Fin.val = List.range 72 :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [← hr, List.flatMap_map]
    congr 1
    funext i
    have hi : i.val < LeanXmss.chainCount := i.isLt
    show _ = valueCells (xhChainAt pk m sig i.val 0)
    simp only [xhChainAt, hi, ↓reduceDIte]
    rfl
  rw [e]
  refine List.ext_getElem (by rw [length_flatMap_chunks _ (fun _ => length_valueCells _)]; simp) fun k h1 h2 => ?_
  have hk : k < 144 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ (0 : E) h2]
  have h := getD_flatMap_range (fun i => valueCells (xhChainAt pk m sig i 0)) (fun _ => length_valueCells _) (0 : E)
    (n := 72) (m := k / 2) (z := k % 2) (by omega) (Nat.mod_lt _ (by norm_num))
  rw [show 2 * (k / 2) + k % 2 = k by omega] at h
  rw [h]
  rfl

end Pushes

/-! ## The pops in the guest's order -/

section Order

variable (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)

/-- The hints' entries. -/
noncomputable def hClaim : Pop := ("lx_claim", Prover.lxClaimHint (Node.LeanXmssClaim.cells (pk.toPublicKey, m)))
noncomputable def hIndex : Pop := ("lx_index", ((List.range (LeanXmss.logLifetime / Prover.lxWindow)).map fun v ↦
  sig.leafIndex.val / 2 ^ (Prover.lxWindow * v)).map fun x ↦ ofK (K.ofBits x))
noncomputable def hWindows : Pop := ("lx_windows", ((List.range (LeanXmss.logLifetime / Prover.lxWindow)).map fun v ↦
  sig.leafIndex.val / 2 ^ (Prover.lxWindow * v)).map fun x ↦ Prover.count (x % 2 ^ Prover.lxWindow))
noncomputable def hQ : Pop := ("lx_q", Prover.lxQ sig.leafIndex.val)
noncomputable def hStream : Pop := ("lx_stream", (xhGrid pk m sig).1)
noncomputable def hEdges : Pop := ("lx_stream_edges", (xhGrid pk m sig).2)
noncomputable def hSibs : Pop := ("lx_sibs", (List.finRange LeanXmss.logLifetime).flatMap fun l ↦
  valueCells (sig.authenticationPath l))
noncomputable def hRand : Pop := ("lx_rand", Prover.randomizerHint (HashSig.littleEndianBytes 18 sig.randomizer))
noncomputable def hDigits : Pop := ("lx_digits", Prover.digitHints
  ((List.finRange LeanXmss.chainCount).map fun i ↦
    (HashSig.digestDigits (xhD pk m sig) i : HashSig.WinternitzDigit).val))
noncomputable def hStarts : Pop := ("wots_chain", (List.finRange LeanXmss.chainCount).flatMap fun i ↦
  valueCells (sig.chainValues i))

/-- The hints, entry by entry. -/
theorem xmssHints_eq : Prover.xmssHintsFields pk m sig =
    [hClaim pk m, hIndex sig, hWindows sig, hQ sig, hStream pk m sig, hEdges pk m sig, hSibs sig, hRand sig,
      hDigits pk m sig, hStarts sig] := rfl

/-- **A leanXMSS signature's hints as the guest pops them**: the claim's hint, the index, the
windows, the grid and its edges, the randomizer, the digit groups, the chains' starts, the
siblings, the Q cells. -/
noncomputable def xmssPops : List Pop :=
  [hClaim pk m, hIndex sig, hWindows sig, hStream pk m sig, hEdges pk m sig, hRand sig, hDigits pk m sig,
    hStarts sig, hSibs sig, hQ sig]

/-- **The guest's pops are the hints, stream by stream.** -/
theorem xmssPops_sameStreams : SameStreams (xmssPops pk m sig) (Prover.xmssHintsFields pk m sig) := by
  rw [xmssHints_eq, xmssPops]
  intro s
  simp only [List.filter_cons, List.filter_nil, hClaim, hIndex, hWindows, hQ, hStream, hEdges, hSibs, hRand,
    hDigits, hStarts]
  by_cases h1 : s = "lx_claim"; · subst h1; simp
  by_cases h2 : s = "lx_index"; · subst h2; simp
  by_cases h3 : s = "lx_windows"; · subst h3; simp
  by_cases h4 : s = "lx_q"; · subst h4; simp
  by_cases h5 : s = "lx_stream"; · subst h5; simp
  by_cases h6 : s = "lx_stream_edges"; · subst h6; simp
  by_cases h7 : s = "lx_sibs"; · subst h7; simp
  by_cases h8 : s = "lx_rand"; · subst h8; simp
  by_cases h9 : s = "lx_digits"; · subst h9; simp
  by_cases h10 : s = "wots_chain"; · subst h10; simp
  simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8,
    Ne.symm h9, Ne.symm h10]

end Order

end
end LeanVM.Guest.B1.Sig
