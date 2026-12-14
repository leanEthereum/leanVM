/-
  LeanVM.Guest.B1.Sig.SphincsHonest

  `verify_lean_sphincs`'s commands hold at the honest words of a signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpLayerHonest
public import LeanVM.Guest.B1.Sig.SpTop
import LeanVM.Semantics.KeccakBytes
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Sig.SpValues
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# `verify_lean_sphincs`, honestly

The words an honest signature gives `verify_lean_sphincs`'s names (`sphincsRef`), command by
command, on a memory holding its first `256` words and the byte table at `byte_bits`:

* the index windows' range checks, each window a byte or less of the digest (`sph_win_ranges`);
* `R`'s last two bytes, hinted in the exponent, range checked and read in the byte table
  (`sph_rand`);
* the FORS windows' range checks, each half below `32` (`sph_fors_ranges`);
* the top layer's window arms' pins: their `G` and `Q` cells (`sph_top_pins`), at the hinted words
  (`SpValues`);
* a node row holds when its slots are canonical and its output cells hold the step of its children
  (`spThNode_holds`);
* a layer's call's cells, `EP0`, `ep_l` and the key word `treeWord tree + indexWord leaf`
  (`key0_honest` and the others), are layer `l`'s (`spLayerCells_honest`), as `sl_honest` asks.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The bounds -/

theorem bound32W_eq : bound32W = gpow 31 := (gen_pow_word (by decide)).symm

theorem bound8W_eq : bound8W = gpow 7 := (gen_pow_word (by decide)).symm

/-- The index windows' bounds, as exponents: a byte, `5` bits, `3` bits, then bytes. -/
def spWinMax (j : ℕ) : ℕ := if j = 1 then 31 else if j = 2 then 7 else 255

theorem spWinBound_eq (j : ℕ) : spWinBound j = gpow (spWinMax j) := by
  unfold spWinBound spWinMax
  split_ifs
  · exact bound32W_eq
  · exact bound8W_eq
  · exact bound256W_gpow

section Words

variable {rd : Reader} {ρ : SphName → E}

/-! ## The prologue's checks -/

/-- **The index windows' range checks**: window `j`'s value `w j` at most its bound, hinted as
`g^(w j)`, its witnesses from memory. -/
theorem sph_win_ranges (hm : MemOK rd 256) {w : ℕ → ℕ} (hw : ∀ j < 5, w j ≤ spWinMax j)
    (hwin : ∀ j < 5, ρ (.win j) = gpow (w j))
    (hrc : ∀ j < 5, ∀ k < 3, ρ (.rcw j k) = rcWord rd (spWinMax j) (w j) k) :
    Cmd.SatList rd ρ (unroll 0 5 fun j =>
      [.range (sv (.win j)) (sv (.rcw j 0)) (sv (.rcw j 1)) (sv (.rcw j 2)) (.const (spWinBound j))]) := by
  rw [Cmd.satList_unroll]
  intro j _ hj
  have hmax : spWinMax j < 256 := by unfold spWinMax; split_ifs <;> omega
  exact ⟨range_rc hm (hw j hj) hmax (hwin j hj) (hrc j hj 0 (by decide)) (hrc j hj 1 (by decide))
    (hrc j hj 2 (by decide)) (spWinBound_eq j), trivial⟩

/-- **`R`'s last two bytes** `r j < 256`, hinted as `g^(r j)`, their range checks' witnesses from
memory, their byte table words. -/
theorem sph_rand (hm : MemOK rd 256) (hbb : ByteBits rd (ρ .bb)) {r : ℕ → ℕ} (hr : ∀ j < 2, r j < 256)
    (hrand : ∀ j < 2, ρ (.rand (1 + j)) = gpow (r j))
    (hrc : ∀ j < 2, ∀ k < 3, ρ (.rcr j k) = rcWord rd 255 (r j) k) (hb : ∀ j < 2, ρ (.rbyte j) = word (r j) 0) :
    Cmd.SatList rd ρ (unroll 0 2 spByte) := by
  rw [Cmd.satList_unroll]
  intro j _ hj
  refine ⟨range_rc hm (by have := hr j hj; omega) (by decide) (hrand j hj) (hrc j hj 0 (by decide))
    (hrc j hj 1 (by decide)) (hrc j hj 2 (by decide)) bound256W_gpow, ?_, trivial⟩
  show LoadHolds rd (ρ .bb * ρ (.rand (1 + j))) 0 (ρ (.rbyte j))
  rw [hrand j hj, hb j hj, gpow_eq]
  exact loadHolds_mul_gen (hbb _ (hr j hj))

/-- **The FORS windows' range checks**: each half `h i < 32` hinted as `g^(h i)`. -/
theorem sph_fors_ranges (hm : MemOK rd 256) {h : ℕ → ℕ} (hh : ∀ i < 2 * spTrees, h i < 32)
    (hfw : ∀ i < 2 * spTrees, ρ (.fw i) = gpow (h i))
    (hrc : ∀ i < 2 * spTrees, ∀ k < 3, ρ (.rcf i k) = rcWord rd 31 (h i) k) :
    Cmd.SatList rd ρ (unroll 0 (2 * spTrees) fun i =>
      [.range (sv (.fw i)) (sv (.rcf i 0)) (sv (.rcf i 1)) (sv (.rcf i 2)) (.const bound32W)]) := by
  rw [Cmd.satList_unroll]
  intro i _ hi
  exact ⟨range_rc hm (by have := hh i hi; omega) (by decide) (hfw i hi) (hrc i hi 0 (by decide))
    (hrc i hi 1 (by decide)) (hrc i hi 2 (by decide)) bound32W_eq, trivial⟩

/-! ## The arms' pins -/

/-- **The top layer's `G` and `Q` pins**: at the top leaf `l₂`, window `w`'s arm at its bits
(`l₂ mod 8`, `l₂ / 8 mod 256`, a byte whose low `7` bits are `l₂ / 2^11`) writes the hinted `sp_g`
and `sp_top_q` cells. -/
theorem sph_top_pins {l₂ : ℕ} (hg : ∀ w < 3, ρ (.g w) =
      (Prover.spTopWindows.map fun mask => Prover.treeWord (l₂ &&& mask)).getD w 0)
    (hq : ∀ k < 14, ρ (.qt k) = (Prover.windowQ l₂ (Prover.spTopWindows.getD 1 0) 3 ++
      Prover.windowQ l₂ (Prover.spTopWindows.getD 2 0) 11).getD k 0)
    {w b : ℕ} (hw : w < 3)
    (hb : b % 2 ^ spTopN w = (if w = 0 then l₂ % 2 ^ 3 else if w = 1 then l₂ / 2 ^ 3 % 2 ^ 8 else l₂ / 2 ^ 11 % 2 ^ 7))
    (hb8 : w = 1 → b < 2 ^ 8) :
    Cmd.SatList rd ρ ([.eq (sv (.g w)) (kn (be24N (b % 2 ^ spTopN w) (spTopLo w)))] ++
      (if w = 1 then unroll 1 4 fun z => [.eq (sv (.qt (z - 1))) (kn (beWordN b 3 z))]
       else if w = 2 then unroll 1 12 fun z => [.eq (sv (.qt (z + 2))) (kn (beWordN (b % 128) 11 z))]
       else [])) := by
  have hG := topG_honest l₂
  have hQ := topQ_honest l₂
  rw [Cmd.satList_append]
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · show ρ (.g w) = word (be24N (b % 2 ^ spTopN w) (spTopLo w)) 0
    rw [hg w hw, hG, hb]
    interval_cases w <;> rfl
  · split_ifs with h1 h2
    · subst h1
      rw [Cmd.satList_unroll]
      intro z hz1 hz
      refine ⟨?_, trivial⟩
      show ρ (.qt (z - 1)) = word (beWordN b 3 z) 0
      have hb' : b = l₂ / 2 ^ 3 % 2 ^ 8 := by
        have := hb8 rfl; simp [spTopN] at hb; omega
      rw [hq _ (by omega), hQ, hb', List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      congr 2
      omega
    · subst h2
      rw [Cmd.satList_unroll]
      intro z hz1 hz
      refine ⟨?_, trivial⟩
      show ρ (.qt (z + 2)) = word (beWordN (b % 128) 11 z) 0
      have hb' : b % 128 = l₂ / 2 ^ 11 % 2 ^ 7 := by simp [spTopN] at hb; omega
      rw [hq _ (by omega), hQ, hb', List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 2
      omega
    · exact trivial

/-! ## A node row -/

/-- **A node row holds** when its address word is in `K`, both children's slots are canonical and
its output cells hold, at byte `2 c`, the step over its prefix of its children in its bit's order. -/
theorem spThNode_holds {t a : Tm SphName} {cur sib : ℕ → Tm SphName} {z bit : ℕ}
    {out : Option (List (Tm SphName) × Fin 8)} {o0 o1 : Tm SphName} {c : Fin 8}
    (ho : nodeOut cur z out = ([o0, o1], c)) (ha : (a.eval ρ).limb 1 = 0)
    (hx : SlotTail ((cur (2 * z - 1)).eval ρ)) (hy : SlotTail ((sib (2 * z - 1)).eval ρ))
    (hp : placedBytes c (o0.eval ρ) (o1.eval ρ) = kstep (thPre (ρ (.c 0)) (t.eval ρ) (a.eval ρ))
      (nodeOrder bit (slotValue ((cur (2 * z - 2)).eval ρ) ((cur (2 * z - 1)).eval ρ))
        (slotValue ((sib (2 * z - 2)).eval ρ) ((sib (2 * z - 1)).eval ρ))))
    (hc0 : (ρ (.c 0)).limb 2 = 0) (htt : (t.eval ρ).limb 2 = 0) (hat : (a.eval ρ).limb 2 = 0)
    (hcur : ∀ k, ((cur k).eval ρ).limb 2 = 0) (hsib : ∀ k, ((sib k).eval ρ).limb 2 = 0)
    (ho0 : (o0.eval ρ).limb 2 = 0) (ho1 : (o1.eval ρ).limb 2 = 0) :
    (spThNode t a cur sib z bit out).Sat rd ρ := by
  have e : spThNode t a cur sib z bit out = .keccak
      (if bit = 0 then thIns (sv (.c 0)) t a ntTail [cur (2 * z - 2), cur (2 * z - 1)]
          [sib (2 * z - 2), sib (2 * z - 1)]
        else thIns (sv (.c 0)) t a ntTail [sib (2 * z - 2), sib (2 * z - 1)]
          [cur (2 * z - 2), cur (2 * z - 1)]) [o0, o1] (thFlags c) := by
    cases out with
    | none =>
      simp only [nodeOut, Prod.mk.injEq, List.cons.injEq, and_true] at ho
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ho
      by_cases hb : bit = 0 <;> simp only [spThNode, hb, ↓reduceIte] <;> rfl
    | some o =>
      simp only [nodeOut] at ho
      subst ho
      by_cases hb : bit = 0 <;> simp only [spThNode, hb, ↓reduceIte] <;> rfl
  rw [e]
  unfold nodeOrder at hp
  by_cases hb : bit = 0
  · rw [ite_eq_left hb] at hp ⊢
    exact th_two_sat_of ha hx hy hp
      (thWords_tops hc0 htt hat rfl rfl rfl rfl (hcur _) (hcur _) (hsib _) (hsib _)) ho0 ho1
  · rw [ite_eq_right hb] at hp ⊢
    exact th_two_sat_of ha hy hx hp
      (thWords_tops hc0 htt hat rfl rfl rfl rfl (hsib _) (hsib _) (hcur _) (hcur _)) ho0 ho1

end Words

/-! ## A layer's call's cells -/

/-- **A layer's call's cells** `[c0, ep, key, m0, m1, bb]`, the key word `treeWord tree +
indexWord leaf`, are layer `l`'s at `(tree, leaf)` under `P` (`SpLayerCells`). -/
theorem spLayerCells_honest {rd : Reader} {D : SlData} {c0 ep m0 m1 bb : E} {P : List UInt8} {l tree leaf : ℕ}
    (hc0 : cellBytes c0 = P.take 16) (hep : K.toBytes (ep.limb 0) = P.drop 16 ++ HashSig.bigEndian 1 l ++
      List.replicate 5 0) (hepHi : ep.limb 1 = 0) (htr : tree < 2 ^ 24) :
    SpLayerCells (slHonest rd D [c0, ep, Prover.treeWord tree + Prover.indexWord leaf, m0, m1, bb]) P l tree leaf where
  c0 := hc0
  ep := hep
  epHi := hepHi
  key := by
    show IsInK (Prover.treeWord tree + Prover.indexWord leaf)
    exact (isInK_iff _).mpr ⟨_, (ofK_add _ _).symm⟩
  treeLt := htr
  keyT := fun t ht => keyLane_bytes tree ht leaf

/-- A layer's call's first five words have zero top limbs when its cells', its `ep`'s and its signed
slot's do. -/
theorem layerArgs_tops {c0 ep m0 m1 bb : E} {tree leaf : ℕ} (hc0 : c0.limb 2 = 0) (hep : ep.limb 2 = 0)
    (hm0 : m0.limb 2 = 0) (hm1 : m1.limb 2 = 0) :
    ∀ j < 5, ([c0, ep, Prover.treeWord tree + Prover.indexWord leaf, m0, m1, bb].getD j 0).limb 2 = 0 := by
  intro j hj
  interval_cases j
  exacts [hc0, hep, ((isInK_iff _).mpr ⟨_, (ofK_add _ _).symm⟩ : IsInK _).2, hm0, hm1]

/-- **Layer `l`'s callee's commands hold** at an honest call, the callee's words `slHonest` of the
call's arguments: those of `sph_call_holds`. -/
theorem sph_call_body {rd : Reader} {ρ : SphName → E} {l : ℕ} (D : SlData) (hl : D.layer = l)
    (hm : MemOK rd 256) (hbb : ByteBits rd (ρ .bb)) (hP : D.P.length = 18) (hsig : 652 ≤ D.sig.length)
    (hsl : D.signed.length = 18) (hc0 : cellBytes (ρ (.c 0)) = D.P.take 16)
    (hep : K.toBytes (((spEpTm l).eval ρ).limb 0) = D.P.drop 16 ++ HashSig.bigEndian 1 l ++ List.replicate 5 0)
    (hepHi : ((spEpTm l).eval ρ).limb 1 = 0)
    (hkey : (spKeyTm l).eval ρ = Prover.treeWord D.tree + Prover.indexWord D.leaf) (htr : D.tree < 2 ^ 24)
    (hM : slotValue (ρ (.signed l 0)) (ρ (.signed l 1)) = D.signed) (hMt : SlotTail (ρ (.signed l 1)))
    (hsum : D.digits.sum = Sphincs.targetSum) (hc0t : (ρ (.c 0)).limb 2 = 0)
    (hept : ((spEpTm l).eval ρ).limb 2 = 0) (hMt0 : (ρ (.signed l 0)).limb 2 = 0)
    (hMt1 : (ρ (.signed l 1)).limb 2 = 0) :
    Cmd.SatList rd (slHonest rd D ((spLayerArgs l).map (Tm.eval ρ))) spLayerRef.body := by
  subst hl
  have hargs : (spLayerArgs D.layer).map (Tm.eval ρ) = [ρ (.c 0), (spEpTm D.layer).eval ρ,
      Prover.treeWord D.tree + Prover.indexWord D.leaf, ρ (.signed D.layer 0), ρ (.signed D.layer 1), ρ .bb] := by
    simp only [spLayerArgs, List.map_cons, List.map_nil, hkey]
    rfl
  rw [hargs]
  exact sl_honest hm hbb hP hsig hsl (spLayerCells_honest hc0 hep hepHi htr) hM hMt hsum
    (layerArgs_tops hc0t hept hMt0 hMt1)

/-- **Layer `l`'s call holds** at an honest call: its arguments' words layer `l`'s cells at the
layer's `(tree, leaf)`, the signed slot canonical, the layer's signature whole with its digits
summing to the target, and its returned slot the layer's key (`sl_honest`). -/
theorem sph_call_holds {rd : Reader} {ρ : SphName → E} {l : ℕ} (D : SlData) (hl : D.layer = l)
    (hm : MemOK rd 256) (hbb : ByteBits rd (ρ .bb)) (hP : D.P.length = 18) (hsig : 652 ≤ D.sig.length)
    (hsl : D.signed.length = 18) (hc0 : cellBytes (ρ (.c 0)) = D.P.take 16)
    (hep : K.toBytes (((spEpTm l).eval ρ).limb 0) = D.P.drop 16 ++ HashSig.bigEndian 1 l ++ List.replicate 5 0)
    (hepHi : ((spEpTm l).eval ρ).limb 1 = 0)
    (hkey : (spKeyTm l).eval ρ = Prover.treeWord D.tree + Prover.indexWord D.leaf) (htr : D.tree < 2 ^ 24)
    (hM : slotValue (ρ (.signed l 0)) (ρ (.signed l 1)) = D.signed) (hMt : SlotTail (ρ (.signed l 1)))
    (hsum : D.digits.sum = Sphincs.targetSum) (hc0t : (ρ (.c 0)).limb 2 = 0)
    (hept : ((spEpTm l).eval ρ).limb 2 = 0) (hMt0 : (ρ (.signed l 0)).limb 2 = 0)
    (hMt1 : (ρ (.signed l 1)).limb 2 = 0)
    (hleaf : ∀ j < 2, ρ (.leaf l j) = (Prover.bytesCells D.key).getD j 0) :
    Cmd.Sat rd ρ (spLayerCall l) := by
  subst hl
  have hargs : (spLayerArgs D.layer).map (Tm.eval ρ) = [ρ (.c 0), (spEpTm D.layer).eval ρ,
      Prover.treeWord D.tree + Prover.indexWord D.leaf, ρ (.signed D.layer 0), ρ (.signed D.layer 1), ρ .bb] := by
    simp only [spLayerArgs, List.map_cons, List.map_nil, hkey]
    rfl
  show spLayerR rd ((spLayerArgs D.layer).map (Tm.eval ρ)) (((spLayerRetNames D.layer).map Tm.v).map (Tm.eval ρ))
  rw [hargs]
  refine ⟨slHonest rd D _, rfl, sl_honest (args := [ρ (.c 0), (spEpTm D.layer).eval ρ,
      Prover.treeWord D.tree + Prover.indexWord D.leaf, ρ (.signed D.layer 0), ρ (.signed D.layer 1), ρ .bb])
    hm hbb hP hsig hsl (spLayerCells_honest hc0 hep hepHi htr) hM hMt hsum (layerArgs_tops hc0t hept hMt0 hMt1), ?_⟩
  show [(Prover.bytesCells D.key).getD 0 0, (Prover.bytesCells D.key).getD 1 0] =
    [ρ (.leaf D.layer 0), ρ (.leaf D.layer 1)]
  rw [hleaf 0 (by decide), hleaf 1 (by decide)]

end
end LeanVM.Guest.B1.Sig
