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
holds the token its reader continues, written by the frame before it; the first frame and a fresh
tail are record `0`'s readers and continue nothing. `recT R` is that state (`none` at `R = 0`, else
the token); every reader of record `R ≥ 1` reads it (`recT_eq`), and every frame writes it for the
next record (`recT_next`). The frames are then one chain (`hash_frames`, by `ChainR.frames`), the
rest's padded blocks its end (`padCells_append`): `ClaimChainM.hashR`, `HashR` of the
`CLAIM_CELLS · n` cells at `entries`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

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

/-- **A list's frames and its tail are one hash**: `a` big frames (`CLAIM_BIG` claims, `32` whole
blocks) continuing the states `t 0 = none`, `t 1`, ..., then `bb` group frames (`4` blocks)
continuing `t a`, ..., each writing the next state, then the tail's padded blocks continuing
`t (a + bb)`. -/
theorem hash_frames (t : ℕ → Option E) (h0 : t 0 = none) {a bb : ℕ} {FB OB FG OG : ℕ → List E}
    {cs : List E} {d0 d1 : E}
    (hB : ∀ j < a, (FB j).length = claimCells * claimBig ∧ ChainR rd (t j) (FB j) 32 false (OB j) ∧
      t (j + 1) = some ((OB j).getD 2 0))
    (hG : ∀ j < bb, (FG j).length = claimCells * claimGroup ∧
      ChainR rd (t (a + j)) (FG j) 4 false (OG j) ∧ t (a + j + 1) = some ((OG j).getD 2 0))
    (hT : ChainR rd (t (a + bb)) (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) true
      [d0, d1]) :
    HashR rd ((List.range a).flatMap FB ++ (List.range bb).flatMap FG ++ cs) [d0, d1] := by
  have c2 := ChainR.frames (Bf := 4) (by omega) (by omega) (Nat.succ_pos (16 * cs.length / rate)) bb
    (fun j => t (a + j)) FG OG (fun j hj => ⟨by rw [(hG j hj).1]; rfl, (hG j hj).2.1, (hG j hj).2.2⟩)
    hT
  have c1 := ChainR.frames (Bf := 32) (by omega) (by omega)
    (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)) a t FB OB
    (fun j hj => ⟨by rw [(hB j hj).1]; rfl, (hB j hj).2.1, (hB j hj).2.2⟩) c2
  have hlB := length_runs a fun j hj => (hB j hj).1
  have hlG := length_runs bb fun j hj => (hG j hj).1
  have hA17 : ((List.range a).flatMap FB ++ (List.range bb).flatMap FG).length % 17 = 0 := by
    rw [List.length_append, hlB, hlG]; simp only [claimCells, claimBig, claimGroup]; omega
  unfold HashR
  rw [List.length_append, Nat.mul_add, padCells_append _ _ _ hA17, List.append_assoc, ← h0]
  have hbl : 16 * (((List.range a).flatMap FB ++ (List.range bb).flatMap FG).length + cs.length) / rate + 1 =
      a * 32 + (bb * 4 + (16 * cs.length / rate + 1)) := by
    rw [List.length_append, hlB, hlG]; simp only [rate, claimCells, claimBig, claimGroup]; omega
  rw [← Nat.mul_add, hbl]
  exact c1

/-! ## Loop counts -/

/-- **A loop called from `g`**: unless `g + n = 0` (one frame before it, `n = g`), the loop's
relation from `g` gives `n = g^M` for its least exponent `M ≥ 1`, every frame `1 ≤ j < M` holding. -/
theorem count_from_gen {n : E} {R : Prop} {P : E → Prop} (hn : n + 1 ≠ 0)
    (hiff : R → ∃ M, 1 < M ∧ n = gen ^ M ∧ (∀ j, 1 < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, 1 ≤ j → j < M → P (gen ^ j))
    (h : IsInK (gen + n) ∧ (gen + n ≠ 0 → R)) :
    ∃ M, 1 ≤ M ∧ n = gen ^ M ∧ (∀ e', n = gen ^ e' → e' < ordG → M ≤ e') ∧
      ∀ j, 1 ≤ j → j < M → P (gen ^ j) := by
  have h1 : ∀ e', n = gen ^ e' → e' ≠ 0 := fun e' he h0 => hn (by
    rw [he, h0, pow_zero]; exact e_add_eq_zero_iff.mpr rfl)
  by_cases hz : gen + n = 0
  · have hg : n = gen := (e_add_eq_zero_iff.mp hz).symm
    exact ⟨1, le_rfl, by rw [hg, pow_one], fun e' he _ => Nat.one_le_iff_ne_zero.mpr (h1 e' he),
      fun j h1 h2 => absurd h2 (by omega)⟩
  · obtain ⟨M, hM, hnM, hfirst, hall⟩ := hiff (h.2 hz)
    refine ⟨M, by omega, hnM, fun e' he _ => ?_, hall⟩
    by_contra hlt
    have h0 := h1 e' he
    rcases Nat.lt_or_ge 1 e' with h2 | h2
    · exact hfirst e' h2 (by omega) he.symm
    · exact hz (e_add_eq_zero_iff.mpr (by rw [he, show e' = 1 by omega, pow_one]))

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

/-- The state a reader of record `R` of the chain continues: none at `R = 0`, else its token. -/
noncomputable def recT (rd : Reader) (chain : E) : ℕ → Option E
  | 0 => none
  | R + 1 => some (Classical.epsilon fun v => LoadHolds rd chain (keccakState * (R + 1) + fsToken) v)

/-- A reader of record `R ≥ 1` continues `recT R`. -/
theorem recT_eq {chain tok : E} {R : ℕ} (hR : R ≠ 0)
    (ht : LoadHolds rd chain (keccakState * R + fsToken) tok) : recT rd chain R = some tok := by
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  exact congrArg some (loadHolds_unique (Classical.epsilon_spec ⟨tok, ht⟩) ht)

/-- A frame of record `R` writes record `R + 1`'s token. -/
theorem recT_next {chain t : E} {R : ℕ}
    (h : LoadHolds rd chain (keccakState * R + (keccakState + fsToken)) t) :
    recT rd chain (R + 1) = some t :=
  recT_eq (by omega) (by rw [show keccakState * (R + 1) + fsToken =
    keccakState * R + (keccakState + fsToken) by ring]; exact h)

/-- **Frame of record `R`**, its hash from `recT R`: its cells and the token for record `R + 1`. -/
theorem frame_recT {G nb : ℕ} {chain blk : E} {R : ℕ} {t0 : Option E} (ht0 : t0 = recT rd chain R)
    (h : FrameChainM G nb rd (chain * gen ^ (keccakState * R)) blk t0) :
    ∃ F O : List E, F.length = claimCells * G ∧ ReadsAt rd blk F ∧
      ChainR rd (recT rd chain R) F nb false O ∧ recT rd chain (R + 1) = some (O.getD 2 0) := by
  obtain ⟨F, hl, hr, o0, o1, t, hch, hs⟩ := h
  rw [loadHolds_mul_gen_pow] at hs
  exact ⟨F, [o0, o1, t], hl, hr, ht0 ▸ hch, recT_next hs⟩

/-- **Loop frame `g^j` on the records from `base`**, `base + j ≥ 1`: the frame of record
`base + j`. -/
theorem loopFrame_recT {G nb : ℕ} {chain ent : E} {base j : ℕ} (hpos : base + j ≠ 0)
    (h : LoopFrameM G nb rd (chain * gen ^ (keccakState * base)) ent (gen ^ j)) :
    ∃ F O : List E, F.length = claimCells * G ∧ ReadsAt rd (ent * gen ^ (claimCells * G * j)) F ∧
      ChainR rd (recT rd chain (base + j)) F nb false O ∧
      recT rd chain (base + j + 1) = some (O.getD 2 0) := by
  obtain ⟨tok, htok, hf⟩ := h
  have hst : chain * gen ^ (keccakState * base) * (gen ^ j) ^ keccakState =
      chain * gen ^ (keccakState * (base + j)) := by
    rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  have hblk : ent * (gen ^ j) ^ (claimCells * G) = ent * gen ^ (claimCells * G * j) := by
    rw [← pow_mul, Nat.mul_comm j]
  rw [hst, loadHolds_mul_gen_pow] at htok
  rw [hst, hblk] at hf
  exact frame_recT (recT_eq hpos htok).symm hf

/-- **The first frame** (record `0`, fresh). -/
theorem frame0_recT {G nb : ℕ} {chain blk : E} (h : FrameChainM G nb rd chain blk none) :
    ∃ F O : List E, F.length = claimCells * G ∧ ReadsAt rd blk F ∧
      ChainR rd (recT rd chain 0) F nb false O ∧ recT rd chain (0 + 1) = some (O.getD 2 0) :=
  frame_recT (R := 0) rfl (by rw [Nat.mul_zero, pow_zero, mul_one]; exact h)

/-- **A frame of the list**, at record `R`: its `CLAIM_CELLS · G` cells at `blk`, hashed in `nb`
whole blocks from `recT R` into record `R + 1`'s token. -/
def FrameAt (rd : Reader) (chain : E) (R G nb : ℕ) (blk : E) : Prop :=
  ∃ F O : List E, F.length = claimCells * G ∧ ReadsAt rd blk F ∧
    ChainR rd (recT rd chain R) F nb false O ∧ recT rd chain (R + 1) = some (O.getD 2 0)

/-- **The tail of the list**, at record `R`: `r = g^k`, `k < CLAIM_GROUP`, and the `CLAIM_CELLS · k`
cells at `blk` hashed, padded, from `recT R` into the digest. -/
def TailAt (rd : Reader) (chain : E) (R : ℕ) (blk r d0 d1 : E) : Prop :=
  ∃ k < claimGroup, r = gen ^ k ∧ ∃ cs : List E, cs.length = claimCells * k ∧ ReadsAt rd blk cs ∧
    ChainR rd (recT rd chain R) (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) true
      [d0, d1]

private theorem tail_at {f : ℕ} {chain blk r d0 d1 : E} {R : ℕ}
    (hf : f = 1 → R = 0) (hf0 : f ≠ 1 → R ≠ 0)
    (h : ClaimTailM f rd [chain * gen ^ (keccakState * R), blk, r] [d0, d1]) :
    TailAt rd chain R blk r d0 d1 := by
  obtain ⟨k, hk, hr, t0, htok, cs, hl, hrd, hch⟩ := h
  refine ⟨k, hk, by rw [gen_pow_eq_ofK]; exact hr, cs, hl, hrd, ?_⟩
  have ht0 : t0 = recT rd chain R := by
    unfold TokOk at htok
    by_cases h1 : f = 1
    · rw [ite_eq_left h1] at htok; rw [htok, hf h1]; rfl
    · rw [ite_eq_right h1] at htok
      obtain ⟨tok, rfl, hl⟩ := htok
      rw [loadHolds_mul_gen_pow] at hl
      exact (recT_eq (hf0 h1) hl).symm
  rw [← ht0, hl]
  exact hch

/-- **`claim_list_chain`'s frames**: `bigs = g^a`, `groups = g^bb` (each its least exponent), the
`a` big frames at records `0..a`, the `bb` groups after them, and the tail at record `a + bb`. -/
theorem ClaimChainM.frames {e ng b g r d0 d1 : E} (h : ClaimChainM rd [e, ng, b, g, r] [d0, d1]) :
    ∃ chain a bb, b = gen ^ a ∧ g = gen ^ bb ∧ (∀ e', b = gen ^ e' → e' < ordG → a ≤ e') ∧
      (∀ e', g = gen ^ e' → e' < ordG → bb ≤ e') ∧ b ^ claimBig * g ^ claimGroup * r = ng ∧
      (∀ j < a, FrameAt rd chain j claimBig 32 (e * gen ^ (claimCells * claimBig * j))) ∧
      (∀ j < bb, FrameAt rd chain (a + j) claimGroup 4
        (e * gen ^ (claimCells * claimBig * a) * gen ^ (claimCells * claimGroup * j))) ∧
      TailAt rd chain (a + bb)
        (e * gen ^ (claimCells * claimBig * a) * gen ^ (claimCells * claimGroup * bb)) r d0 d1 := by
  obtain ⟨chain, -, hb1, hbn, -, -, -, heq, -⟩ := h
  have pw : ∀ (x : E) (a w : ℕ), x = gen ^ a → x ^ w = gen ^ (w * a) := fun x a w hx => by
    rw [hx, ← pow_mul, Nat.mul_comm]
  have hlast : ∀ A M, chain * gen ^ (keccakState * A) * gen ^ (keccakState * M) =
      chain * gen ^ (keccakState * (A + M)) := fun A M => by rw [mul_assoc, ← pow_add, Nat.mul_add]
  have hz : ∀ x : E, x * gen ^ (keccakState * 0) = x := fun x => by rw [Nat.mul_zero, pow_zero, mul_one]
  have hz' : ∀ x : E, x * gen ^ (claimCells * claimBig * 0) = x := fun x => by
    rw [Nat.mul_zero, pow_zero, mul_one]
  -- the first frame and the loop frames after it, on `chain` from record `0`
  have first : ∀ {G nb N : ℕ}, FrameChainM G nb rd chain e none →
      (∀ j, 1 ≤ j → j < N → LoopFrameM G nb rd chain e (gen ^ j)) →
      ∀ j < N, FrameAt rd chain j G nb (e * gen ^ (claimCells * G * j)) := by
    intro G nb N hf0 hall j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨F, O, h1, h2, h3, h4⟩ := frame0_recT hf0
      exact ⟨F, O, h1, by rw [Nat.mul_zero, pow_zero, mul_one]; exact h2, h3, h4⟩
    · have hl : LoopFrameM G nb rd (chain * gen ^ (keccakState * 0)) e (gen ^ j) := by
        rw [hz]; exact hall j hj0 hj
      have := loopFrame_recT (base := 0) (j := j) (by omega) hl
      rw [Nat.zero_add] at this
      exact this
  by_cases hb : b + 1 = 0
  · have hb' : b = gen ^ 0 := by rw [pow_zero]; exact e_add_eq_zero_iff.mp hb
    have hamin : ∀ e', b = gen ^ e' → e' < ordG → 0 ≤ e' := fun _ _ _ => Nat.zero_le _
    obtain ⟨-, hg1, hgn⟩ := hb1 hb
    by_cases hg : g + 1 = 0
    · have hg' : g = gen ^ 0 := by rw [pow_zero]; exact e_add_eq_zero_iff.mp hg
      have ht := hg1 hg
      rw [pw b 0 _ hb', pw g 0 _ hg', pw b 0 _ hb', pw g 0 _ hg', hlast] at ht
      exact ⟨chain, 0, 0, hb', hg', hamin, fun _ _ _ => Nat.zero_le _, heq,
        fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega),
        tail_at (f := 1) (fun _ => rfl) (fun h => absurd rfl h) ht⟩
    · obtain ⟨hf0, hloop, ht⟩ := hgn hg
      obtain ⟨M, hM1, hgM, hmin, hall⟩ := count_from_gen (P := LoopFrameM claimGroup 4 rd chain e) hg
        (fun hr => (claim_list_chain_loop0_iff rd 1 g chain e).mp (by rw [pow_one]; exact hr)) hloop
      rw [pw b 0 _ hb', pw g M _ hgM, pw b 0 _ hb', pw g M _ hgM, hlast] at ht
      refine ⟨chain, 0, M, hb', hgM, hamin, hmin, heq, fun j hj => absurd hj (by omega),
        fun j hj => ?_, tail_at (f := 0) (fun h => absurd h (by omega)) (fun _ => by omega) ht⟩
      rw [hz', Nat.zero_add]
      exact first hf0 hall j hj
  · obtain ⟨hf0, hloop1, hloop2, ht⟩ := hbn hb
    obtain ⟨A, hA1, hbA, hamin, hallB⟩ := count_from_gen (P := LoopFrameM claimBig 32 rd chain e) hb
      (fun hr => (claim_list_chain_loop1_iff rd 1 b chain e).mp (by rw [pow_one]; exact hr)) hloop1
    rw [pw b A _ hbA, pw b A _ hbA] at hloop2
    obtain ⟨M, hgM, hmin, hallG⟩ := count_from_one
      (P := LoopFrameM claimGroup 4 rd (chain * gen ^ (keccakState * A))
        (e * gen ^ (claimCells * claimBig * A))) (fun hr => (claim_list_chain_loop2_iff rd 0 g _ _).mp
        (by rw [pow_zero]; exact hr))
      hloop2
    rw [pw b A _ hbA, pw g M _ hgM, pw b A _ hbA, pw g M _ hgM, hlast] at ht
    exact ⟨chain, A, M, hbA, hgM, hamin, hmin, heq, first hf0 hallB,
      fun j hj => loopFrame_recT (by omega) (hallG j hj),
      tail_at (f := 0) (fun h => absurd h (by omega)) (fun _ => by omega) ht⟩

/-- **`claim_list_chain`'s meaning is a hash**: `bigs = g^a`, `groups = g^bb`, `rest = g^c` with
`c < CLAIM_GROUP`, `n_g = g^n`, `n = CLAIM_BIG a + CLAIM_GROUP bb + c`, and the digest is `HashR` of
the `CLAIM_CELLS · n` cells at `entries`. -/
theorem ClaimChainM.hashR {e ng b g r d0 d1 : E} (h : ClaimChainM rd [e, ng, b, g, r] [d0, d1]) :
    ∃ a bb c, c < claimGroup ∧ b = gen ^ a ∧ g = gen ^ bb ∧ r = gen ^ c ∧
      (∀ e', b = gen ^ e' → e' < ordG → a ≤ e') ∧ (∀ e', g = gen ^ e' → e' < ordG → bb ≤ e') ∧
      ng = gen ^ (claimBig * a + claimGroup * bb + c) ∧ ∃ cells : List E,
        cells.length = claimCells * (claimBig * a + claimGroup * bb + c) ∧ ReadsAt rd e cells ∧
        HashR rd cells [d0, d1] := by
  obtain ⟨chain, a, bb, rfl, rfl, hamin, hbmin, heq, hB, hG, k, hk, rfl, cs, hcl, hcr, hct⟩ :=
    ClaimChainM.frames h
  choose FB OB hFB using fun j (hj : j < a) => hB j hj
  choose FG OG hFG using fun j (hj : j < bb) => hG j hj
  let FB' : ℕ → List E := fun j => if hj : j < a then FB j hj else []
  let OB' : ℕ → List E := fun j => if hj : j < a then OB j hj else []
  let FG' : ℕ → List E := fun j => if hj : j < bb then FG j hj else []
  let OG' : ℕ → List E := fun j => if hj : j < bb then OG j hj else []
  have hB' : ∀ j < a, (FB' j).length = claimCells * claimBig ∧
      ReadsAt rd (e * gen ^ (claimCells * claimBig * j)) (FB' j) ∧
      ChainR rd (recT rd chain j) (FB' j) 32 false (OB' j) ∧
      recT rd chain (j + 1) = some ((OB' j).getD 2 0) := fun j hj => by
    simp only [FB', OB', hj, ↓reduceDIte]; exact hFB j hj
  have hG' : ∀ j < bb, (FG' j).length = claimCells * claimGroup ∧
      ReadsAt rd (e * gen ^ (claimCells * claimBig * a) * gen ^ (claimCells * claimGroup * j)) (FG' j) ∧
      ChainR rd (recT rd chain (a + j)) (FG' j) 4 false (OG' j) ∧
      recT rd chain (a + j + 1) = some ((OG' j).getD 2 0) := fun j hj => by
    simp only [FG', OG', hj, ↓reduceDIte]; exact hFG j hj
  obtain ⟨hlB, hrB⟩ := readsAt_runs (rd := rd) (p := e) (F := FB') a fun j hj => ⟨(hB' j hj).1, (hB' j hj).2.1⟩
  obtain ⟨hlG, hrG⟩ := readsAt_runs (rd := rd) (p := e * gen ^ (claimCells * claimBig * a)) (F := FG') bb
    fun j hj => ⟨(hG' j hj).1, (hG' j hj).2.1⟩
  refine ⟨a, bb, k, hk, rfl, rfl, rfl, hamin, hbmin, ?_,
    (List.range a).flatMap FB' ++ (List.range bb).flatMap FG' ++ cs, ?_, ?_, ?_⟩
  · rw [← heq, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  · simp only [List.length_append, hlB, hlG, hcl]; ring
  · refine readsAt_cat (readsAt_cat hrB (by rw [hlB]; exact hrG)) ?_
    rw [List.length_append, hlB, hlG, pow_add, ← mul_assoc]
    exact hcr
  · exact hash_frames (recT rd chain) rfl (fun j hj => ⟨(hB' j hj).1, (hB' j hj).2.2⟩)
      (fun j hj => ⟨(hG' j hj).1, (hG' j hj).2.2⟩) hct

end
end LeanVM.Guest.B1.Digest
