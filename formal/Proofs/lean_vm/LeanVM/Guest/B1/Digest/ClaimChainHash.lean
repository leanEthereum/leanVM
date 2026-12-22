/-
  LeanVM.Guest.B1.Digest.ClaimChainHash

  `claim_list_chain`'s meaning is Keccak-256 of the list's cells, as one chain.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimChain
public import LeanVM.Guest.B1.Digest.ChainCat
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# A claim list's frames, one hash

The record chain carries the sponge between frames: record `R` (at `chain · g^(KECCAK_STATE R)`)
holds the thirteen cells of the state its reader continues, record `0` the zero state
(`zero_state`), every later one written by the frame before it. `recT R` is that state; every
reader of record `R` reads it (`recT_eq`), and every frame writes it for the next record
(`recT_next`). The frames are then one chain from the zero state (`hash_frames`, by
`ChainR.frames` and `ChainR.replicate_zero`), the rest's padded blocks its end (`padCells_append`):
`ClaimChainM.hashR`, `HashR` of the `CLAIM_CELLS · n` cells at `entries`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

variable {rd : Reader}

/-! ## Frames joined, generically -/

/-- Two runs, the second after the first. -/
theorem readsAt_cat {p : E} {xs ys : List E} (h1 : ReadsAt rd p xs)
    (h2 : ReadsAt rd (p * gen ^ xs.length) ys) : ReadsAt rd p (xs ++ ys) := fun k hk => by
  rcases Nat.lt_or_ge k xs.length with hk' | hk'
  · rw [List.getElem_append_left hk']; exact h1 k hk'
  · rw [List.getElem_append_right hk']
    have := h2 (k - xs.length) (by simp at hk; omega)
    rw [loadHolds_mul_gen_pow, show xs.length + (k - xs.length) = k by omega] at this
    exact this

/-- Runs of `w` words, run `j` at `p · g^(w j)`, are one run of `w N` words. -/
theorem readsAt_runs {p : E} {w : ℕ} {F : ℕ → List E} :
    ∀ N, (∀ j < N, (F j).length = w ∧ ReadsAt rd (p * gen ^ (w * j)) (F j)) →
      ((List.range N).flatMap F).length = w * N ∧ ReadsAt rd p ((List.range N).flatMap F)
  | 0, _ => ⟨by simp, by simp [readsAt_nil]⟩
  | N + 1, h => by
    obtain ⟨hl, hr⟩ := readsAt_runs N fun j hj => h j (by omega)
    obtain ⟨hl', hr'⟩ := h N (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨by rw [List.length_append, hl, hl', Nat.mul_succ], readsAt_cat hr (by rw [hl]; exact hr')⟩

/-- Runs of `w` words are `w N` words. -/
theorem length_runs {w : ℕ} {F : ℕ → List E} :
    ∀ N, (∀ j < N, (F j).length = w) → ((List.range N).flatMap F).length = w * N
  | 0, _ => by simp
  | N + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      length_runs N fun j hj => h j (by omega), h N (by omega), Nat.mul_succ]

/-- **A list's frames and its tail are one hash**: `a` big frames (`CLAIM_BIG` claims, `bigBlocks` whole
blocks) continuing the states `t 0`, the zero state's words, `t 1`, ..., then `bb` group frames (`groupBlocks` blocks)
continuing `t a`, ..., each writing the next state, then the tail's padded blocks continuing
`t (a + bb)`. -/
theorem hash_frames (hnc : 1 ≤ nc) (t : ℕ → List E) (h0 : t 0 = zeroRec) {a bb : ℕ} {FB FG : ℕ → List E}
    {cs : List E} {d0 d1 : E}
    (hB : ∀ j < a, (FB j).length = nc * claimBig ∧ ChainR (t j) (FB j) (bigBlocks nc) false (t (j + 1)))
    (hG : ∀ j < bb, (FG j).length = nc * claimGroup ∧
      ChainR (t (a + j)) (FG j) (groupBlocks nc) false (t (a + j + 1)))
    (hT : ChainR (t (a + bb)) (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) true
      [d0, d1]) :
    HashR ((List.range a).flatMap FB ++ (List.range bb).flatMap FG ++ cs) [d0, d1] := by
  have hgb : groupBlocks nc = 2 * nc := groupBlocks_eq nc
  have hbb : bigBlocks nc = 16 * nc := bigBlocks_eq nc
  have c2 := ChainR.frames (Bf := groupBlocks nc) (by omega) (by omega) (Nat.succ_pos (16 * cs.length / rate)) bb
    (fun j => t (a + j)) FG (fun j hj => ⟨by rw [(hG j hj).1, hgb]; simp only [claimGroup]; omega, (hG j hj).2⟩) hT
  have c1 := ChainR.frames (Bf := bigBlocks nc) (by omega) (by omega)
    (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)) a t FB
    (fun j hj => ⟨by rw [(hB j hj).1, hbb]; simp only [claimBig]; omega, (hB j hj).2⟩) c2
  have hlB := length_runs a fun j hj => (hB j hj).1
  have hlG := length_runs bb fun j hj => (hG j hj).1
  have eB : nc * claimBig * a = 136 * (nc * a) := by simp only [claimBig]; ring
  have eG : nc * claimGroup * bb = 17 * (nc * bb) := by simp only [claimGroup]; ring
  have hA17 : ((List.range a).flatMap FB ++ (List.range bb).flatMap FG).length % 17 = 0 := by
    rw [List.length_append, hlB, hlG, eB, eG]; omega
  unfold HashR
  rw [h0, ChainR.replicate_zero] at c1
  rw [List.length_append, Nat.mul_add, padCells_append _ _ _ hA17, List.append_assoc]
  have hbl : 16 * (((List.range a).flatMap FB ++ (List.range bb).flatMap FG).length + cs.length) / rate + 1 =
      a * bigBlocks nc + (bb * groupBlocks nc + (16 * cs.length / rate + 1)) := by
    rw [List.length_append, hlB, hlG, eB, eG, hbb, hgb, show a * (16 * nc) = 16 * (nc * a) by ring,
      show bb * (2 * nc) = 2 * (nc * bb) by ring]
    simp only [rate]; omega
  rw [← Nat.mul_add, hbl]
  exact c1

/-! ## Loop counts -/

/-- **A loop called from `1`**: `n = g^M` for its least exponent `M`, every frame `j < M` holding
(none at `1 + n = 0`). -/
theorem count_from_one {n : E} {R : Prop} {P : E → Prop}
    (hiff : R → ∃ M, 0 < M ∧ n = gen ^ M ∧ (∀ j, 0 < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, 0 ≤ j → j < M → P (gen ^ j))
    (h : IsInK (1 + n) ∧ (1 + n ≠ 0 → R)) :
    ∃ M, n = gen ^ M ∧ (∀ e', n = gen ^ e' → e' < ordG → M ≤ e') ∧ ∀ j < M, P (gen ^ j) := by
  by_cases hz : 1 + n = 0
  · have hg : n = 1 := (e_add_eq_zero_iff.mp hz).symm
    exact ⟨0, by rw [hg, pow_zero], fun _ _ _ => Nat.zero_le _, fun j hj => absurd hj (by omega)⟩
  · obtain ⟨M, hM, hnM, hfirst, hall⟩ := hiff (h.2 hz)
    refine ⟨M, hnM, fun e' he _ => ?_, fun j hj => hall j (Nat.zero_le _) hj⟩
    by_contra hlt
    rcases Nat.eq_zero_or_pos e' with h0 | h0
    · exact hz (e_add_eq_zero_iff.mpr (by rw [he, h0, pow_zero]))
    · exact hfirst e' h0 (by omega) he.symm

/-! ## A claim list's records -/

open scoped Classical

/-- The state a reader of record `R` of the chain continues: the record's cells. -/
noncomputable def recT (rd : Reader) (chain : E) (R : ℕ) : List E :=
  Classical.epsilon fun ws => RecAt rd (chain * gen ^ (keccakState * R)) ws

/-- A reader of record `R` continues `recT R`. -/
theorem recT_eq {chain : E} {ws : List E} {R : ℕ} (h : RecAt rd (chain * gen ^ (keccakState * R)) ws) :
    recT rd chain R = ws :=
  (Classical.epsilon_spec (p := fun ws => RecAt rd (chain * gen ^ (keccakState * R)) ws) ⟨ws, h⟩).unique h

/-- Record `0`, written by `zero_state`, holds the zero state. -/
theorem recT_zero {chain : E} (h : RecAt rd chain zeroRec) : recT rd chain 0 = zeroRec :=
  recT_eq (by rwa [Nat.mul_zero, pow_zero, mul_one])

/-- A frame of record `R` writes record `R + 1`'s state. -/
theorem recT_next {chain : E} {ws : List E} {R : ℕ}
    (h : RecAt rd (chain * gen ^ (keccakState * R) * gen ^ keccakState) ws) :
    recT rd chain (R + 1) = ws :=
  recT_eq (by rwa [Nat.mul_succ, pow_add, ← mul_assoc])

/-- **Frame of record `R`**, its hash from `recT R`: its cells and the state of record `R + 1`. -/
theorem frame_recT {G nb : ℕ} {chain blk : E} {R : ℕ} {init : List E} (ht0 : init = recT rd chain R)
    (h : FrameChainM nc G nb rd (chain * gen ^ (keccakState * R)) blk init) :
    ∃ F : List E, F.length = nc * G ∧ ReadsAt rd blk F ∧
      ChainR (recT rd chain R) F nb false (recT rd chain (R + 1)) := by
  obtain ⟨F, hl, hr, out, hch, hs⟩ := h
  exact ⟨F, hl, hr, by rw [recT_next hs, ← ht0]; exact hch⟩

/-- **Loop frame `g^j` on the records from `base`**: the frame of record `base + j`. -/
theorem loopFrame_recT {G nb : ℕ} {chain ent : E} {base j : ℕ}
    (h : LoopFrameM nc G nb rd (chain * gen ^ (keccakState * base)) ent (gen ^ j)) :
    ∃ F : List E, F.length = nc * G ∧ ReadsAt rd (ent * gen ^ (nc * G * j)) F ∧
      ChainR (recT rd chain (base + j)) F nb false (recT rd chain (base + j + 1)) := by
  obtain ⟨init, hinit, hf⟩ := h
  have hst : chain * gen ^ (keccakState * base) * (gen ^ j) ^ keccakState =
      chain * gen ^ (keccakState * (base + j)) := by
    rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  have hblk : ent * (gen ^ j) ^ (nc * G) = ent * gen ^ (nc * G * j) := by
    rw [← pow_mul, Nat.mul_comm j]
  rw [hst] at hinit
  rw [hst, hblk] at hf
  exact frame_recT (recT_eq hinit).symm hf

/-- **A frame of the list**, at record `R`: its `CLAIM_CELLS · G` cells at `blk`, hashed in `nb`
whole blocks from `recT R` into record `R + 1`'s state. -/
def FrameAt (nc : ℕ) (rd : Reader) (chain : E) (R G nb : ℕ) (blk : E) : Prop :=
  ∃ F : List E, F.length = nc * G ∧ ReadsAt rd blk F ∧
    ChainR (recT rd chain R) F nb false (recT rd chain (R + 1))

/-- **The tail of the list**, at record `R`: `r = g^k`, `k < CLAIM_GROUP`, and the `CLAIM_CELLS · k`
cells at `blk` hashed, padded, from `recT R` into the digest. -/
def TailAt (nc : ℕ) (rd : Reader) (chain : E) (R : ℕ) (blk r d0 d1 : E) : Prop :=
  ∃ k < claimGroup, r = gen ^ k ∧ ∃ cs : List E, cs.length = nc * k ∧ ReadsAt rd blk cs ∧
    ChainR (recT rd chain R) (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) true
      [d0, d1]

private theorem tail_at {chain blk r d0 d1 : E} {R : ℕ}
    (h : ClaimTailM nc rd [chain * gen ^ (keccakState * R), blk, r] [d0, d1]) :
    TailAt nc rd chain R blk r d0 d1 := by
  obtain ⟨k, hk, hr, init, hst, cs, hl, hrd, hch⟩ := h
  refine ⟨k, hk, by rw [gen_pow_eq_ofK]; exact hr, cs, hl, hrd, ?_⟩
  rw [recT_eq hst, hl]
  exact hch

/-- **`claim_list_chain`'s frames**: `bigs = g^a`, `groups = g^bb` (each its least exponent),
record `0` the zero state, the `a` big frames at records `0..a`, the `bb` groups after them, and the
tail at record `a + bb`. -/
theorem ClaimChainM.frames (hW : W ∈ listFnsAll) {e ng b g r d0 d1 : E} (h : ClaimChainM W rd [e, ng, b, g, r] [d0, d1]) :
    ∃ chain a bb, b = gen ^ a ∧ g = gen ^ bb ∧ (∀ e', b = gen ^ e' → e' < ordG → a ≤ e') ∧
      (∀ e', g = gen ^ e' → e' < ordG → bb ≤ e') ∧ b ^ claimBig * g ^ claimGroup * r = ng ∧
      recT rd chain 0 = zeroRec ∧
      (∀ j < a, FrameAt W.cells rd chain j claimBig (bigBlocks W.cells) (e * gen ^ (W.cells * claimBig * j))) ∧
      (∀ j < bb, FrameAt W.cells rd chain (a + j) claimGroup (groupBlocks W.cells)
        (e * gen ^ (W.cells * claimBig * a) * gen ^ (W.cells * claimGroup * j))) ∧
      TailAt W.cells rd chain (a + bb)
        (e * gen ^ (W.cells * claimBig * a) * gen ^ (W.cells * claimGroup * bb)) r d0 d1 := by
  obtain ⟨chain, hz, hl0, hl1, ht, -, -, -, heq, -⟩ := h
  have pw : ∀ (x : E) (a w : ℕ), x = gen ^ a → x ^ w = gen ^ (w * a) := fun x a w hx => by
    rw [hx, ← pow_mul, Nat.mul_comm]
  have hlast : ∀ A M, chain * gen ^ (keccakState * A) * gen ^ (keccakState * M) =
      chain * gen ^ (keccakState * (A + M)) := fun A M => by rw [mul_assoc, ← pow_add, Nat.mul_add]
  have hz0 : chain * gen ^ (keccakState * 0) = chain := by rw [Nat.mul_zero, pow_zero, mul_one]
  obtain ⟨A, hbA, hamin, hallB⟩ := count_from_one (P := LoopFrameM W.cells claimBig (bigBlocks W.cells) rd chain e)
    (fun hr => (claim_list_chain_loop0_iff hW rd 0 b e chain).mp (by rw [pow_zero]; exact hr)) hl0
  rw [pw b A _ hbA, pw b A _ hbA] at hl1
  obtain ⟨M, hgM, hmin, hallG⟩ := count_from_one
    (P := LoopFrameM W.cells claimGroup (groupBlocks W.cells) rd (chain * gen ^ (keccakState * A))
      (e * gen ^ (W.cells * claimBig * A)))
    (fun hr => (claim_list_chain_loop1_iff hW rd 0 g _ _).mp (by rw [pow_zero]; exact hr)) hl1
  rw [pw b A _ hbA, pw g M _ hgM, pw b A _ hbA, pw g M _ hgM, hlast] at ht
  refine ⟨chain, A, M, hbA, hgM, hamin, hmin, heq, recT_zero hz, fun j hj => ?_,
    fun j hj => loopFrame_recT (hallG j hj), tail_at ht⟩
  have := loopFrame_recT (base := 0) (j := j) (by rw [hz0]; exact hallB j hj)
  rwa [Nat.zero_add] at this

/-- **`claim_list_chain`'s meaning is a hash**: `bigs = g^a`, `groups = g^bb`, `rest = g^c` with
`c < CLAIM_GROUP`, `n_g = g^n`, `n = CLAIM_BIG a + CLAIM_GROUP bb + c`, and the digest is `HashR` of
the `CLAIM_CELLS · n` cells at `entries`. -/
theorem ClaimChainM.hashR (hW : W ∈ listFnsAll) {e ng b g r d0 d1 : E} (h : ClaimChainM W rd [e, ng, b, g, r] [d0, d1]) :
    ∃ a bb c, c < claimGroup ∧ b = gen ^ a ∧ g = gen ^ bb ∧ r = gen ^ c ∧
      (∀ e', b = gen ^ e' → e' < ordG → a ≤ e') ∧ (∀ e', g = gen ^ e' → e' < ordG → bb ≤ e') ∧
      ng = gen ^ (claimBig * a + claimGroup * bb + c) ∧ ∃ cells : List E,
        cells.length = W.cells * (claimBig * a + claimGroup * bb + c) ∧ ReadsAt rd e cells ∧
        HashR cells [d0, d1] := by
  obtain ⟨chain, a, bb, rfl, rfl, hamin, hbmin, heq, h0, hB, hG, k, hk, rfl, cs, hcl, hcr, hct⟩ :=
    ClaimChainM.frames hW h
  choose FB hFB using fun j (hj : j < a) => hB j hj
  choose FG hFG using fun j (hj : j < bb) => hG j hj
  let FB' : ℕ → List E := fun j => if hj : j < a then FB j hj else []
  let FG' : ℕ → List E := fun j => if hj : j < bb then FG j hj else []
  have hB' : ∀ j < a, (FB' j).length = W.cells * claimBig ∧
      ReadsAt rd (e * gen ^ (W.cells * claimBig * j)) (FB' j) ∧
      ChainR (recT rd chain j) (FB' j) (bigBlocks W.cells) false (recT rd chain (j + 1)) := fun j hj => by
    simp only [FB', hj, ↓reduceDIte]; exact hFB j hj
  have hG' : ∀ j < bb, (FG' j).length = W.cells * claimGroup ∧
      ReadsAt rd (e * gen ^ (W.cells * claimBig * a) * gen ^ (W.cells * claimGroup * j)) (FG' j) ∧
      ChainR (recT rd chain (a + j)) (FG' j) (groupBlocks W.cells) false (recT rd chain (a + j + 1)) := fun j hj => by
    simp only [FG', hj, ↓reduceDIte]; exact hFG j hj
  obtain ⟨hlB, hrB⟩ := readsAt_runs (rd := rd) (p := e) (F := FB') a fun j hj => ⟨(hB' j hj).1, (hB' j hj).2.1⟩
  obtain ⟨hlG, hrG⟩ := readsAt_runs (rd := rd) (p := e * gen ^ (W.cells * claimBig * a)) (F := FG') bb
    fun j hj => ⟨(hG' j hj).1, (hG' j hj).2.1⟩
  refine ⟨a, bb, k, hk, rfl, rfl, rfl, hamin, hbmin, ?_,
    (List.range a).flatMap FB' ++ (List.range bb).flatMap FG' ++ cs, ?_, ?_, ?_⟩
  · rw [← heq, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  · simp only [List.length_append, hlB, hlG, hcl]; ring
  · refine readsAt_cat (readsAt_cat hrB (by rw [hlB]; exact hrG)) ?_
    rw [List.length_append, hlB, hlG, pow_add, ← mul_assoc]
    exact hcr
  · exact hash_frames (ListFns.cells_pos W hW) (recT rd chain) h0 (fun j hj => ⟨(hB' j hj).1, (hB' j hj).2.2⟩)
      (fun j hj => ⟨(hG' j hj).1, (hG' j hj).2.2⟩) hct

end
end LeanVM.Guest.B1.Digest
