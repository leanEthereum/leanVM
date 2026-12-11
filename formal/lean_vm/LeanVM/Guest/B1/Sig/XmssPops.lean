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
digit groups (`xh_digitsHint`), and a walked chain's start (`xh_chainHint`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Memory

@[expose] public section

/-- A value's two cells. -/
theorem length_valueCells (v : HashSig.Digest) : (Prover.valueCells v).length = 2 := by
  simp [Prover.valueCells, Prover.cellsOfBytes, HashSig.littleEndianBytes]

/-- Four digits, most significant first, folded back into their byte. -/
theorem fold4_digits {v : ℕ} (hv : v < 256) :
    [byteDigit v 0, byteDigit v 1, byteDigit v 2, byteDigit v 3].foldl (fun b d => 4 * b + d) 0 = v := by
  simp only [List.foldl, byteDigit]
  norm_num
  omega

/-- **A digest's digit groups**, as the guest hints them, are its bytes in the exponent. -/
theorem digits_groups (D : HashSig.Digest) :
    (List.range 18).map (fun g => gen ^ (D.toNat / 2 ^ (8 * g) % 256)) =
      (Prover.digitHints Prover.digitGroup ((List.finRange LeanXmss.chainCount).map fun i ↦
        (HashSig.digestDigits D i : HashSig.WinternitzDigit).val)).flatten := by
  set ds := (List.finRange LeanXmss.chainCount).map fun i ↦
    (HashSig.digestDigits D i : HashSig.WinternitzDigit).val with hds
  have hlen : ds.length = 72 := by simp [hds, LeanXmss.chainCount]
  have hget : ∀ k (hk : k < 72), ds[k]'(by omega) = byteDigit (D.toNat / 2 ^ (8 * (k / 4)) % 256) (k % 4) := by
    intro k hk
    simp only [hds, List.getElem_map, List.getElem_finRange]
    exact digestDigits_val _ hk
  unfold Prover.digitHints Prover.digitGroup
  have hfl : ∀ (l : List ℕ) (f : ℕ → E), (l.map fun i => [f i]).flatten = l.map f := by
    intro l f; induction l <;> simp_all
  rw [hlen, show (72 + 4 - 1) / 4 = 18 from rfl, hfl]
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
      (List.finRange LeanXmss.logLifetime).flatMap fun l ↦ Prover.valueCells (sig.authenticationPath l) := by
  have e : (List.finRange LeanXmss.logLifetime).flatMap (fun l ↦ Prover.valueCells (sig.authenticationPath l)) =
      (List.range 32).flatMap fun l ↦ Prover.valueCells (xhSib sig l) := by
    show (List.finRange 32).flatMap _ = _
    have hr : (List.finRange 32).map Fin.val = List.range 32 :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [← hr, List.flatMap_map]
    congr 1
    funext l
    have hl : l.val < LeanXmss.logLifetime := l.isLt
    show _ = Prover.valueCells (xhSib sig l.val)
    simp only [xhSib, hl, ↓reduceDIte]
  rw [e]
  refine List.ext_getElem (by rw [length_flatMap_chunks _ (fun _ => length_valueCells _)]; simp) fun k h1 h2 => ?_
  have hk : k < 64 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ (0 : E) h2]
  have h := getD_flatMap_range (fun l => Prover.valueCells (xhSib sig l)) (fun _ => length_valueCells _) (0 : E)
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
      (Prover.digitHints Prover.digitGroup ((List.finRange LeanXmss.chainCount).map fun i ↦
        (HashSig.digestDigits (xhD pk m sig) i : HashSig.WinternitzDigit).val)).flatten :=
  digits_groups _

/-- **A walked chain's start** is its hint, on the arm its group takes. -/
theorem xh_chainHint {i : ℕ} (hi : i < LeanXmss.chainCount) :
    [xHonest rd bb p pk m sig (.cv i (xhByte pk m sig (i / 4)) 0),
      xHonest rd bb p pk m sig (.cv i (xhByte pk m sig (i / 4)) 1)] =
      Prover.valueCells (sig.chainValues ⟨i, hi⟩) := by
  have e : xhChainAt pk m sig i 0 = sig.chainValues ⟨i, hi⟩ := by
    simp only [xhChainAt, hi, ↓reduceDIte]
    rfl
  have h0 : xHonest rd bb p pk m sig (.cv i (xhByte pk m sig (i / 4)) 0) =
      (Prover.valueCells (xhChainAt pk m sig i 0)).getD 0 0 := by simp [xHonest]
  have h1 : xHonest rd bb p pk m sig (.cv i (xhByte pk m sig (i / 4)) 1) =
      (Prover.valueCells (xhChainAt pk m sig i 0)).getD 1 0 := by simp [xHonest]
  rw [h0, h1, e]
  exact map_getD_range _ 0 (length_valueCells _)

end Pushes

/-! ## The pops in the guest's order -/

section Order

variable (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)

/-- Chain `i`'s value, `0` past the chains. -/
def xhChainVal (i : ℕ) : HashSig.Digest :=
  if h : i < LeanXmss.chainCount then sig.chainValues ⟨i, h⟩ else 0

/-- Group `g`'s arm's pops: the starts of its walked chains, the digit below `3`. -/
noncomputable def chainPops (g : ℕ) : List Pop :=
  (List.range 4).filterMap fun r =>
    if byteDigit (xhByte pk m sig g) r < 3 then some ("wots_chain", Prover.valueCells (xhChainVal sig (4 * g + r)))
    else none

/-- The walked chains' starts as the hints push them, in chain order. -/
noncomputable def chainHints : List Pop :=
  ((List.finRange LeanXmss.chainCount).filter fun i ↦
      (HashSig.digestDigits (xhD pk m sig) i : HashSig.WinternitzDigit).val < HashSig.chainLength - 1).map fun i ↦
    ("wots_chain", Prover.valueCells (sig.chainValues i))

/-- The hints' first nine entries. -/
noncomputable def hClaim : Pop := ("lx_claim", Prover.lxClaimHint (Node.LeanXmssClaim.cells (pk.toPublicKey, m)))
noncomputable def hIndex : Pop := ("lx_index", ((List.range (LeanXmss.logLifetime / Prover.lxWindow)).map fun v ↦
  sig.leafIndex.val / 2 ^ (Prover.lxWindow * v)).map fun x ↦ ofK (K.ofBits x))
noncomputable def hWindows : Pop := ("lx_windows", ((List.range (LeanXmss.logLifetime / Prover.lxWindow)).map fun v ↦
  sig.leafIndex.val / 2 ^ (Prover.lxWindow * v)).map fun x ↦ Prover.count (x % 2 ^ Prover.lxWindow))
noncomputable def hQ : Pop := ("lx_q", Prover.lxQ sig.leafIndex.val)
noncomputable def hStream : Pop := ("lx_stream", (xhGrid pk m sig).1)
noncomputable def hEdges : Pop := ("lx_stream_edges", (xhGrid pk m sig).2)
noncomputable def hSibs : Pop := ("lx_sibs", (List.finRange LeanXmss.logLifetime).flatMap fun l ↦
  Prover.valueCells (sig.authenticationPath l))
noncomputable def hRand : Pop := ("lx_rand", Prover.randomizerHint (HashSig.littleEndianBytes 18 sig.randomizer))
noncomputable def hDigits : Pop := ("lx_digits", (Prover.digitHints Prover.digitGroup
  ((List.finRange LeanXmss.chainCount).map fun i ↦
    (HashSig.digestDigits (xhD pk m sig) i : HashSig.WinternitzDigit).val)).flatten)

/-- The hints, entry by entry. -/
theorem xmssHints_eq : Prover.xmssHints pk m sig =
    [hClaim pk m, hIndex sig, hWindows sig, hQ sig, hStream pk m sig, hEdges pk m sig, hSibs sig, hRand sig,
      hDigits pk m sig] ++ chainHints pk m sig := rfl

/-- **A leanXMSS signature's hints as the guest pops them**: the claim's hint, the index, the
windows, the grid and its edges, the randomizer, the digit groups, each group's walked chains'
starts, the siblings, the Q cells. -/
noncomputable def xmssPops : List Pop :=
  [hClaim pk m, hIndex sig, hWindows sig, hStream pk m sig, hEdges pk m sig, hRand sig, hDigits pk m sig] ++
    (List.range 18).flatMap (chainPops pk m sig) ++ [hSibs sig, hQ sig]

theorem map_filter_eq {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ l : List α, (l.filter p).map f = l.filterMap fun x => if p x then some (f x) else none
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.filterMap_cons]
    cases p a <;> simp [map_filter_eq p f l]

theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

theorem range_four_mul : ∀ n : ℕ, List.range (4 * n) = (List.range n).flatMap fun g => (List.range 4).map (4 * g + ·)
  | 0 => rfl
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 4 by ring, List.range_add, range_four_mul n, List.range_succ (n := n),
      List.flatMap_append, List.flatMap_singleton]

/-- **The walked chains' starts, group by group, are the hints' in chain order.** -/
theorem chainPops_eq : (List.range 18).flatMap (chainPops pk m sig) = chainHints pk m sig := by
  set F : ℕ → Option Pop := fun i => if h : i < LeanXmss.chainCount then
    (if (HashSig.digestDigits (xhD pk m sig) (⟨i, h⟩ : Fin LeanXmss.chainCount) : HashSig.WinternitzDigit).val <
      HashSig.chainLength - 1 then some ("wots_chain", Prover.valueCells (sig.chainValues ⟨i, h⟩)) else none)
    else none with hF
  have e1 : chainHints pk m sig = (List.range 72).filterMap F := by
    rw [chainHints, map_filter_eq, ← finRange_val, List.filterMap_map]
    refine List.filterMap_congr fun i _ => ?_
    simp only [Function.comp_def, hF, i.isLt, ↓reduceDIte]
    split <;> simp_all
  rw [e1, show (72 : ℕ) = 4 * 18 from rfl, range_four_mul, List.filterMap_flatMap]
  refine List.flatMap_congr fun g hg => ?_
  have hg := List.mem_range.mp hg
  rw [chainPops, List.filterMap_map]
  refine List.filterMap_congr fun r hr => ?_
  have hr := List.mem_range.mp hr
  have hi : 4 * g + r < LeanXmss.chainCount := by show 4 * g + r < 72; omega
  have hd : (HashSig.digestDigits (xhD pk m sig) (⟨4 * g + r, hi⟩ : Fin LeanXmss.chainCount)).val =
      byteDigit ((xhD pk m sig).toNat / 2 ^ (8 * ((4 * g + r) / 4)) % 256) ((4 * g + r) % 4) :=
    digestDigits_val (xhD pk m sig) hi
  simp only [Function.comp_def, hF, hi, ↓reduceDIte]
  rw [hd, show (4 * g + r) / 4 = g by omega, show (4 * g + r) % 4 = r by omega]
  simp only [xhChainVal, hi, ↓reduceDIte]
  rfl

/-- **The guest's pops are the hints, stream by stream.** -/
theorem xmssPops_sameStreams : SameStreams (xmssPops pk m sig) (Prover.xmssHints pk m sig) := by
  rw [xmssHints_eq, xmssPops, chainPops_eq]
  have hW : ∀ s, (chainHints pk m sig).filter (·.1 == s) =
      if "wots_chain" = s then chainHints pk m sig else [] := by
    intro s
    split
    · rename_i h
      subst h
      exact List.filter_eq_self.mpr fun p hp => by simp [chainHints] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
    · rename_i h
      exact List.filter_eq_nil_iff.mpr fun p hp => by
        simp [chainHints] at hp; obtain ⟨_, _, rfl⟩ := hp; simpa using h
  intro s
  simp only [List.filter_append, hW, List.filter_cons, List.filter_nil, hClaim, hIndex, hWindows, hQ, hStream,
    hEdges, hSibs, hRand, hDigits]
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
