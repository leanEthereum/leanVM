/-
  LeanVM.Guest.B1.Digest.ChildAnyHash

  `child_claim_list_any`'s meaning: a child's claims at hinted slots of this node's table, and the
  hash of their cells.
-/

module

public import LeanVM.Guest.B1.Digest.ChildAny
public import LeanVM.Guest.B1.Digest.ClaimChainHash
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# A child's claim list by hinted indices, one hash

The frames of `child_claim_list_any` are `claim_list_chain`'s, on the same records (`recT`), each
claim read at a hinted offset instead of in a run: `ChildAnyM.frames` gives the loops' frames as
`AnyFrameAt`, the last claims as `AnyTailAt`; `hash_frames` makes their cells one
hash; each claim, on a memory image, sits at a slot below the region's size (`claim_global`), its
mark `base · g^J` for its position `J` in the list. `ChildAnyM.out` is `ChildListOut`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-! ## One claim, on a memory image -/

/-- **A claim at a hinted offset**, on a memory image: the offset is `g^oe` for a slot `oe` below
the region's size `last_g · g`, the slot marked, the claim's cells at `entries · g^(CLAIM_CELLS oe)`. -/
theorem claim_global (hm : MemOk rd) {ent reg base lastg lim off : E} {S j : ℕ} {F G : List E}
    (hlim : lim = lastg * gen) (h : ChildClaimAt rd ent reg (base * gen ^ S) lastg j off F)
    (hF : ∀ c < claimCells, G.getD (claimCells * (S + j) + c) 0 = F.getD (claimCells * j + c) 0) :
    ∃ oe, SlotBelow lim oe ∧ LoadHolds rd reg oe (base * gen ^ (S + j)) ∧
      ∀ c < claimCells, LoadHolds rd ent (claimCells * oe + c) (G.getD (claimCells * (S + j) + c) 0) := by
  obtain ⟨⟨y, t1, t2, hrc⟩, hmark, hcells⟩ := h
  obtain ⟨e, e', he, he', rfl, hk⟩ := rc_sound hm hrc
  refine ⟨e, ⟨e + e' + 1, by omega, by rw [hlim, hk, pow_succ], by omega⟩, ?_, fun c hc => ?_⟩
  · rw [loadHolds_mul_gen_pow, Nat.add_zero, mul_assoc, ← pow_add] at hmark
    exact hmark
  · have := hcells c hc
    rw [← pow_mul, Nat.mul_comm e, loadHolds_mul_gen_pow] at this
    rw [hF c hc]
    exact this

private theorem getD_app_l {l l' : List E} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_app_r {l l' : List E} {i : ℕ} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Runs of `w` cells: cell `r` of run `j`. -/
theorem flat_getD {w : ℕ} {F : ℕ → List E} :
    ∀ N, (∀ i < N, (F i).length = w) → ∀ j < N, ∀ r < w,
      ((List.range N).flatMap F).getD (w * j + r) 0 = (F j).getD r 0
  | 0, _, j, hj, _, _ => absurd hj (by omega)
  | N + 1, hF, j, hj, r, hr => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl := length_runs N fun i hi => hF i (by omega)
    rcases Nat.lt_or_ge j N with hjN | hjN
    · have hlt : w * j + r < w * N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjN)
      rw [getD_app_l (by rw [hl]; exact hlt)]
      exact flat_getD N (fun i hi => hF i (by omega)) j hjN r hr
    · obtain rfl : j = N := by omega
      rw [getD_app_r (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]

/-! ## The frames -/

/-- **A frame of the list by hinted indices**, at record `R`: `G` canonical claims at offsets `offs`
(`ChildClaimAt`, marks from `marks`), their cells hashed in `nb` whole blocks from `recT R` into
record `R + 1`'s state. -/
def AnyFrameAt (rd : Reader) (chain : E) (R G nb : ℕ) (ent reg marks lastg : E) : Prop :=
  ∃ offs F : List E, offs.length = G ∧ F.length = claimCells * G ∧
    (∀ j < G, ChildClaimAt rd ent reg marks lastg j (offs.getD j 0) F) ∧ CellsCanonical F G ∧
    ChainR (recT rd chain R) F nb false (recT rd chain (R + 1))

/-- **The last claims**, at record `R`: `r = g^k`, `k < CLAIM_GROUP`, `k` canonical claims at offsets
(marks from `marks`), their cells hashed, padded, from `recT R` into the digest. -/
def AnyTailAt (rd : Reader) (chain : E) (R : ℕ) (ent reg marks lastg r d0 d1 : E) : Prop :=
  ∃ k < claimGroup, r = gen ^ k ∧ ∃ offs cs : List E, offs.length = k ∧ cs.length = claimCells * k ∧
    (∀ j < k, ChildClaimAt rd ent reg marks lastg j (offs.getD j 0) cs) ∧ CellsCanonical cs k ∧
    ChainR (recT rd chain R) (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) true [d0, d1]

private theorem any_loop {G nb : ℕ} {chain ent reg base lastg : E} {R0 j : ℕ}
    (h : CaFrameM G nb rd (chain * gen ^ (keccakState * R0)) ent reg base lastg (gen ^ j)) :
    AnyFrameAt rd chain (R0 + j) G nb ent reg (base * gen ^ (G * j)) lastg := by
  obtain ⟨offs, F, hlo, hl, hcl, hcn, init, hinit, out, hch, hs⟩ := h
  have hst : chain * gen ^ (keccakState * R0) * (gen ^ j) ^ keccakState =
      chain * gen ^ (keccakState * (R0 + j)) := by
    rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  rw [hst] at hinit hs
  rw [← pow_mul, Nat.mul_comm j] at hcl
  refine ⟨offs, F, hlo, hl, hcl, hcn, ?_⟩
  rw [recT_eq hinit, recT_next hs]; exact hch

private theorem any_tail {chain ent reg mk lastg r d0 d1 : E} {R : ℕ}
    (h : AnyTailM rd (chain * gen ^ (keccakState * R)) ent reg mk lastg r d0 d1) :
    AnyTailAt rd chain R ent reg mk lastg r d0 d1 := by
  obtain ⟨k, hk, hr, init, hst, offs, cs, hlo, hl, hcl, hcn, hch⟩ := h
  refine ⟨k, hk, by rw [gen_pow_eq_ofK]; exact hr, offs, cs, hlo, hl, hcl, hcn, ?_⟩
  rw [recT_eq hst, hl]
  exact hch

/-- **`child_claim_list_any`'s frames**: `limit_g = last_g · g`, `bigs = g^a`, `groups = g^bb`
(each its least exponent), record `0` the zero state, the `a` big frames at records `0..a` marking
from `base · g^(CLAIM_BIG j)`, the `bb` groups after them, and the last claims at record `a + bb`. -/
theorem ChildAnyM.frames {e reg base lim b g r d0 d1 : E}
    (h : ChildAnyM rd [e, reg, base, lim, b, g, r] [d0, d1]) :
    ∃ chain lastg a bb, lim = lastg * gen ∧ b = gen ^ a ∧ g = gen ^ bb ∧
      (∀ e', b = gen ^ e' → e' < ordG → a ≤ e') ∧ (∀ e', g = gen ^ e' → e' < ordG → bb ≤ e') ∧
      recT rd chain 0 = zeroRec ∧
      (∀ j < a, AnyFrameAt rd chain j claimBig bigBlocks e reg (base * gen ^ (claimBig * j)) lastg) ∧
      (∀ j < bb, AnyFrameAt rd chain (a + j) claimGroup groupBlocks e reg
        (base * gen ^ (claimBig * a) * gen ^ (claimGroup * j)) lastg) ∧
      AnyTailAt rd chain (a + bb) e reg (base * gen ^ (claimBig * a) * gen ^ (claimGroup * bb)) lastg
        r d0 d1 := by
  obtain ⟨lastg, chain, hlim, hz, hl0, hl1, ht, -, -⟩ := h
  have pw : ∀ (x : E) (a w : ℕ), x = gen ^ a → x ^ w = gen ^ (w * a) := fun x a w hx => by
    rw [hx, ← pow_mul, Nat.mul_comm]
  have hlast : ∀ A M, chain * gen ^ (keccakState * A) * gen ^ (keccakState * M) =
      chain * gen ^ (keccakState * (A + M)) := fun A M => by rw [mul_assoc, ← pow_add, Nat.mul_add]
  have hz0 : chain * gen ^ (keccakState * 0) = chain := by rw [Nat.mul_zero, pow_zero, mul_one]
  obtain ⟨A, hbA, hamin, hallB⟩ := count_from_one (P := CaFrameM claimBig bigBlocks rd chain e reg base lastg)
    (fun hr => (child_claim_list_any_loop0_iff rd 0 b e reg base lastg chain).mp
      (by rw [pow_zero]; exact hr)) hl0
  rw [pw b A _ hbA, pw b A _ hbA] at hl1
  obtain ⟨M, hgM, hmin, hallG⟩ := count_from_one
    (P := CaFrameM claimGroup groupBlocks rd (chain * gen ^ (keccakState * A)) e reg
      (base * gen ^ (claimBig * A)) lastg)
    (fun hr => (child_claim_list_any_loop1_iff rd 0 g _ _ _ _ _).mp (by rw [pow_zero]; exact hr)) hl1
  rw [pw b A _ hbA, pw g M _ hgM, pw b A _ hbA, pw g M _ hgM, hlast] at ht
  refine ⟨chain, lastg, A, M, hlim, hbA, hgM, hamin, hmin, recT_zero hz, fun j hj => ?_,
    fun j hj => any_loop (hallG j hj), any_tail ht⟩
  have := any_loop (R0 := 0) (j := j) (by rw [hz0]; exact hallB j hj)
  rwa [Nat.zero_add] at this

/-! ## The list -/

/-- **`child_claim_list_any`'s meaning is a child's list**: `bigs = g^a`, `groups = g^bb`, `rest = g^c`,
and the `n = CLAIM_BIG a + CLAIM_GROUP bb + c` claims at hinted slots below the region's size, claim
`J` marked `base · g^J`, hashed into the digest (`ChildListOut`). -/
theorem ChildAnyM.out (hm : MemOk rd) {e reg base lim b g r d0 d1 : E}
    (h : ChildAnyM rd [e, reg, base, lim, b, g, r] [d0, d1]) :
    ∃ a bb c, c < claimGroup ∧ b = gen ^ a ∧ g = gen ^ bb ∧ r = gen ^ c ∧
      (∀ e', b = gen ^ e' → e' < ordG → a ≤ e') ∧ (∀ e', g = gen ^ e' → e' < ordG → bb ≤ e') ∧
      ChildListOut rd e reg base lim (claimBig * a + claimGroup * bb + c) [d0, d1] := by
  obtain ⟨chain, lastg, a, bb, hlim, rfl, rfl, hamin, hbmin, h0, hB, hG, k, hk, rfl, offT, cs, hloT, hcl,
    hclT, hcnT, hct⟩ := ChildAnyM.frames h
  choose oB FB hFB using fun j (hj : j < a) => hB j hj
  choose oG FG hFG using fun j (hj : j < bb) => hG j hj
  let FB' : ℕ → List E := fun j => if hj : j < a then FB j hj else []
  let FG' : ℕ → List E := fun j => if hj : j < bb then FG j hj else []
  have eFB : ∀ j (hj : j < a), FB' j = FB j hj := fun j hj => by simp only [FB', hj, ↓reduceDIte]
  have eFG : ∀ j (hj : j < bb), FG' j = FG j hj := fun j hj => by simp only [FG', hj, ↓reduceDIte]
  have hlB := length_runs (F := FB') a fun j hj => by rw [eFB j hj]; exact (hFB j hj).2.1
  have hlG := length_runs (F := FG') bb fun j hj => by rw [eFG j hj]; exact (hFG j hj).2.1
  let A := (List.range a).flatMap FB'
  let B := (List.range bb).flatMap FG'
  have hAB : (A ++ B).length = claimCells * claimBig * a + claimCells * claimGroup * bb := by
    rw [List.length_append, hlB, hlG]
  -- each claim, at its place `J` in the list
  have hcl : ∀ J < claimBig * a + claimGroup * bb + k, ∃ oe, SlotBelow lim oe ∧
      LoadHolds rd reg oe (base * gen ^ J) ∧ ∀ c < claimCells,
        LoadHolds rd e (claimCells * oe + c) ((A ++ B ++ cs).getD (claimCells * J + c) 0) := by
    intro J hJ
    have hcc : (1 : ℕ) ≤ claimCells := by decide
    rcases Nat.lt_or_ge J (claimBig * a) with h1 | h1
    · -- a big frame
      obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < claimBig ∧ J = claimBig * j + i :=
        ⟨J / claimBig, J % claimBig, Nat.mod_lt _ (by decide), (Nat.div_add_mod J claimBig).symm⟩
      have hj : j < a := by
        by_contra hc; have : claimBig * a ≤ claimBig * j := Nat.mul_le_mul_left _ (by omega); omega
      obtain ⟨-, hlF, hc, -⟩ := hFB j hj
      refine claim_global hm hlim (hc i hi) fun c hc' => ?_
      have hidx : claimCells * (claimBig * j + i) + c = claimCells * claimBig * j + (claimCells * i + c) := by
        ring
      have hlt : claimCells * i + c < claimCells * claimBig := by
        have : claimCells * (i + 1) ≤ claimCells * claimBig := Nat.mul_le_mul_left _ hi
        rw [Nat.mul_succ] at this; omega
      have hjA : claimCells * claimBig * j + (claimCells * i + c) < A.length := by
        rw [hlB]; have : claimCells * claimBig * (j + 1) ≤ claimCells * claimBig * a :=
          Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      rw [hidx, getD_app_l (by rw [List.length_append]; omega),
        getD_app_l hjA, flat_getD a (fun j hj => by rw [eFB j hj]; exact (hFB j hj).2.1) j hj _ hlt,
        eFB j hj]
    rcases Nat.lt_or_ge J (claimBig * a + claimGroup * bb) with h2 | h2
    · -- a group
      obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < claimGroup ∧ J = claimBig * a + (claimGroup * j + i) :=
        ⟨(J - claimBig * a) / claimGroup, (J - claimBig * a) % claimGroup, Nat.mod_lt _ (by decide),
          by have := Nat.div_add_mod (J - claimBig * a) claimGroup; omega⟩
      have hj : j < bb := by
        by_contra hc; have : claimGroup * bb ≤ claimGroup * j := Nat.mul_le_mul_left _ (by omega); omega
      obtain ⟨-, hlF, hc, -⟩ := hFG j hj
      have hc' := hc i hi
      rw [mul_assoc, ← pow_add] at hc'
      rw [show claimBig * a + (claimGroup * j + i) = (claimBig * a + claimGroup * j) + i by omega]
      refine claim_global hm hlim hc' fun c hcc' => ?_
      have hidx : claimCells * (claimBig * a + claimGroup * j + i) + c =
          A.length + (claimCells * claimGroup * j + (claimCells * i + c)) := by rw [hlB]; ring
      have hlt : claimCells * i + c < claimCells * claimGroup := by
        have : claimCells * (i + 1) ≤ claimCells * claimGroup := Nat.mul_le_mul_left _ hi
        rw [Nat.mul_succ] at this; omega
      have hjB : claimCells * claimGroup * j + (claimCells * i + c) < B.length := by
        rw [hlG]; have : claimCells * claimGroup * (j + 1) ≤ claimCells * claimGroup * bb :=
          Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      rw [hidx, getD_app_l (by rw [List.length_append]; omega),
        getD_app_r (by omega), Nat.add_sub_cancel_left,
        flat_getD bb (fun j hj => by rw [eFG j hj]; exact (hFG j hj).2.1) j hj _ hlt, eFG j hj]
    · -- the last claims
      obtain ⟨i, rfl⟩ : ∃ i, J = claimBig * a + claimGroup * bb + i := ⟨J - (claimBig * a + claimGroup * bb), by omega⟩
      have hi : i < k := by omega
      have hc' := hclT i hi
      rw [mul_assoc, ← pow_add] at hc'
      refine claim_global hm hlim hc' fun c hcc' => ?_
      have hidx : claimCells * (claimBig * a + claimGroup * bb + i) + c =
          (A ++ B).length + (claimCells * i + c) := by rw [hAB]; ring
      rw [hidx, getD_app_r (by omega), Nat.add_sub_cancel_left]
  choose! o ho using hcl
  have hhash : HashR (A ++ B ++ cs) [d0, d1] :=
    hash_frames (recT rd chain) h0 (FB := FB') (FG := FG')
      (fun j hj => ⟨by rw [eFB j hj]; exact (hFB j hj).2.1, by rw [eFB j hj]; exact (hFB j hj).2.2.2.2⟩)
      (fun j hj => ⟨by rw [eFG j hj]; exact (hFG j hj).2.1, by rw [eFG j hj]; exact (hFG j hj).2.2.2.2⟩) hct
  have hcA := cellsCanonical_flatMap (F := FB') (G := claimBig) a fun j hj => by
    rw [eFB j hj]; exact ⟨(hFB j hj).2.1, (hFB j hj).2.2.2.1⟩
  have hcB := cellsCanonical_flatMap (F := FG') (G := claimGroup) bb fun j hj => by
    rw [eFG j hj]; exact ⟨(hFG j hj).2.1, (hFG j hj).2.2.2.1⟩
  have hcan : CellsCanonical (A ++ B ++ cs) (claimBig * a + claimGroup * bb + k) :=
    cellsCanonical_append (by rw [List.length_append, hcA.1, hcB.1, Nat.mul_add])
      (cellsCanonical_append hcA.1 hcA.2 hcB.2) hcnT
  refine ⟨a, bb, k, hk, rfl, rfl, rfl, hamin, hbmin, false, o, A ++ B ++ cs, ?_,
    fun h => absurd h (by simp), fun J hJ => ?_, HashR.sound2 hhash, hcan, hhash.tops⟩
  · rw [List.length_append, hAB, hcl]; ring
  · obtain ⟨h1, h2, h3⟩ := ho J hJ
    exact ⟨h1, by simpa using h2, h3⟩

end
end LeanVM.Guest.B1.Digest
