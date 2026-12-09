/-
  LeanVM.Guest.B1.Digest.MonoWalk

  The gap walk of `child_claim_list_mono`: its slots, its claims, its records and its digest.
-/

module

public import LeanVM.Guest.B1.Digest.MonoBodyRef
import LeanVM.Guest.B1.Digest.MonoBody
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The gap walk

Claim `j` of a frame moves the walk's slot `P` on by its hinted gap `g^e`, `e < 2^32` (read
through: `load_gpow`), and sits at slot `P + e + j`. From an offset `O` the slots `os` strictly
increase in `[O, O')` (`MonoWalk O os O'`), each marked in the region's coverage slot, its
`CLAIM_CELLS` cells read at `entries · g^(CLAIM_CELLS o)` (`MonoAt`). Record `q` of a chain,
`chain · g^(MONO_REC q)` (`monoRecAt`), holds the walk's slot and entry at an offset (`RecOk`) and
a token naming the sponge after the claims before it (`TokAt`).

`monoClaims_at` walks a frame's claims, `frame_step` and `walkFrame_rec` a frame, `monoFrames` a
frame loop, `monoLast_walk` the last claims. `monoBody_walk` gives `child_claim_list_mono` at its
record chain: `bigs = g^a`, `groups = g^b`, `rest = g^c`, its `CLAIM_BIG a + CLAIM_GROUP b + c`
claims walked from `0` to `O`, their digest, every record `1 ≤ q ≤ a + b` at an offset at most
`O`, and `region · g^O = q · region` for a `q` range checked against `limit`
(`child_claim_list_mono_walk` on the core relation). `monoSlots` puts every slot below the log of
`limit`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Walks -/

/-- **A gap walk from offset `O` to `O'`**: the slots strictly increasing, in `[O, O')`, and
`O' ≤ O + |os| · 2^32`. -/
def MonoWalk (O : ℕ) (os : List ℕ) (O' : ℕ) : Prop :=
  (∀ i j, i < j → j < os.length → os.getD i 0 < os.getD j 0) ∧
    (∀ j < os.length, O ≤ os.getD j 0 ∧ os.getD j 0 < O') ∧ O ≤ O' ∧
    O' ≤ O + os.length * 2 ^ 32

private theorem getD_app_left {α : Type} (l l' : List α) {i : ℕ} (d : α) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_app_right {α : Type} (l l' : List α) {i : ℕ} (d : α) (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem monoWalk_nil (O : ℕ) : MonoWalk O [] O :=
  ⟨fun _ _ _ h => absurd h (by simp), fun _ h => absurd h (by simp), le_rfl, by simp⟩

theorem monoWalk_single {O e : ℕ} (he : e < 2 ^ 32) : MonoWalk O [O + e] (O + e + 1) := by
  refine ⟨fun i j hij hj => by simp at hj; omega, fun j hj => ?_, by omega, by simp; omega⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  simp

theorem monoWalk_append {O O' O'' : ℕ} {os os' : List ℕ} (h1 : MonoWalk O os O')
    (h2 : MonoWalk O' os' O'') : MonoWalk O (os ++ os') O'' := by
  obtain ⟨m1, b1, l1, u1⟩ := h1
  obtain ⟨m2, b2, l2, u2⟩ := h2
  refine ⟨fun i j hij hj => ?_, fun j hj => ?_, by omega, ?_⟩
  · rw [List.length_append] at hj
    by_cases hj1 : j < os.length
    · rw [getD_app_left os os' (i := j) 0 hj1, getD_app_left os os' (i := i) 0 (by omega)]
      exact m1 i j hij hj1
    · rw [getD_app_right os os' (i := j) 0 (by omega)]
      by_cases hi1 : i < os.length
      · rw [getD_app_left os os' (i := i) 0 hi1]
        have := (b1 i hi1).2
        have := (b2 (j - os.length) (by omega)).1
        omega
      · rw [getD_app_right os os' (i := i) 0 (by omega)]
        exact m2 _ _ (by omega) (by omega)
  · rw [List.length_append] at hj
    by_cases hj1 : j < os.length
    · rw [getD_app_left os os' (i := j) 0 hj1]
      have := b1 j hj1
      omega
    · rw [getD_app_right os os' (i := j) 0 (by omega)]
      have := b2 (j - os.length) (by omega)
      omega
  · rw [List.length_append, Nat.add_mul]
    omega

/-- A walk from `0` of fewer than `2^32` claims ends below the order of `g`. -/
theorem MonoWalk.lt_order {os : List ℕ} {O : ℕ} (hw : MonoWalk 0 os O) (hn : os.length < 2 ^ 32) :
    O < 2 ^ 64 - 1 := by
  have := hw.2.2.2
  have : os.length * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  omega

variable {rd : Reader}

/-- **The claims of a walk**: claim `j` at slot `os j`, the mark in the region's coverage slot, its
`CLAIM_CELLS` cells at `entries · g^(CLAIM_CELLS · os j)`. -/
def MonoAt (rd : Reader) (region entries mark : E) (os : List ℕ) (cells : List E) : Prop :=
  cells.length = claimCells * os.length ∧ ∀ j < os.length, LoadHolds rd region (os.getD j 0) mark ∧
    ∀ c < claimCells, LoadHolds rd entries (claimCells * os.getD j 0 + c)
      (cells.getD (claimCells * j + c) 0)

theorem monoAt_nil (rd : Reader) (region entries mark : E) : MonoAt rd region entries mark [] [] :=
  ⟨rfl, fun _ h => absurd h (by simp)⟩

theorem monoAt_append {region entries mark : E} {os os' : List ℕ} {cells cells' : List E}
    (h1 : MonoAt rd region entries mark os cells) (h2 : MonoAt rd region entries mark os' cells') :
    MonoAt rd region entries mark (os ++ os') (cells ++ cells') := by
  obtain ⟨l1, c1⟩ := h1
  obtain ⟨l2, c2⟩ := h2
  have hcc : claimCells = 2 := rfl
  unfold MonoAt
  rw [hcc] at l1 l2 c1 c2 ⊢
  refine ⟨by rw [List.length_append, List.length_append, l1, l2]; ring, fun j hj => ?_⟩
  rw [List.length_append] at hj
  by_cases hj1 : j < os.length
  · rw [getD_app_left _ _ _ hj1]
    refine ⟨(c1 j hj1).1, fun c hc => ?_⟩
    rw [getD_app_left cells cells' (i := 2 * j + c) _ (by omega)]
    exact (c1 j hj1).2 c hc
  · rw [getD_app_right os os' (i := j) _ (by omega)]
    obtain ⟨h1, h2⟩ := c2 (j - os.length) (by omega)
    refine ⟨h1, fun c hc => ?_⟩
    rw [getD_app_right cells cells' (i := 2 * j + c) _ (by omega), show 2 * j + c - cells.length = 2 * (j - os.length) + c by omega]
    exact h2 c hc

/-- A pointer loaded through is nonzero. -/
theorem ne_zero_of_load (hm : MemOk rd) {p v : E} {o : ℕ} (h : LoadHolds rd p o v) : p ≠ 0 := by
  rw [← Nat.add_zero o, ← loadHolds_mul_gen_pow] at h
  obtain ⟨f, -, hf⟩ := load_gpow hm h
  rintro rfl
  rw [zero_mul] at hf
  exact pow_ne_zero f gen_ne_zero hf.symm

/-! ## A frame's claims -/

/-- **A frame's claims walk**: from the slot `region · g^O` and the entry
`entries · g^(CLAIM_CELLS O)`, `G` claims (`MonoClaimAt`) sit at slots `os` walking from `O` to
`P + G`, the walk's pointers then at `P`. -/
theorem monoClaims_at (hm : MemOk rd) {cov0 ent0 mark region entries : E} {gaps cells : List E}
    {G O : ℕ} (hl : cells.length = claimCells * G)
    (hcl : ∀ j < G, MonoClaimAt rd cov0 ent0 mark gaps j cells) (hc0 : cov0 = region * gen ^ O)
    (he0 : ent0 = entries * gen ^ (claimCells * O)) :
    ∃ (os : List ℕ) (P : ℕ), os.length = G ∧ MonoWalk O os (P + G) ∧
      covW cov0 gaps G = region * gen ^ P ∧ entW ent0 gaps G = entries * gen ^ (claimCells * P) ∧
      MonoAt rd region entries mark os cells ∧
      ∀ i < G, entW ent0 gaps (i + 1) * gen ^ (claimCells * i) = entries * gen ^ (claimCells * os.getD i 0) := by
  have hcc : claimCells = 2 := rfl
  have aux : ∀ j ≤ G, ∃ (os : List ℕ) (P : ℕ), os.length = j ∧ MonoWalk O os (P + j) ∧
      covW cov0 gaps j = region * gen ^ P ∧ entW ent0 gaps j = entries * gen ^ (claimCells * P) ∧
      ∀ i < j, (LoadHolds rd region (os.getD i 0) mark ∧ ∀ c < claimCells,
        LoadHolds rd entries (claimCells * os.getD i 0 + c) (cells.getD (claimCells * i + c) 0)) ∧
        entW ent0 gaps (i + 1) * gen ^ (claimCells * i) = entries * gen ^ (claimCells * os.getD i 0) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨[], O, rfl, by simpa using monoWalk_nil O, hc0, he0,
        fun i hi => absurd hi (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨os, P, hlen, hw, hcv, hev, hcl'⟩ := ih (by omega)
      obtain ⟨⟨t, ht⟩, hmk, hcells⟩ := hcl j (by omega)
      obtain ⟨e, he, hg⟩ := load_gpow hm ht
      have hcov : covW cov0 gaps (j + 1) = region * gen ^ (P + e) := by
        rw [covW, hcv, hg, pow_add, mul_assoc]
      have hent : entW ent0 gaps (j + 1) = entries * gen ^ (claimCells * (P + e)) := by
        rw [entW, hev, hg, hcc, mul_assoc, ← pow_add, ← pow_add,
          show 2 * P + (e + e) = 2 * (P + e) by ring]
      refine ⟨os ++ [P + e + j], P + e, by simp [hlen], ?_, hcov, hent, fun i hi => ?_⟩
      · have := monoWalk_append hw (monoWalk_single (O := P + j) he)
        rwa [show P + j + e + 1 = P + e + (j + 1) by ring, show P + j + e = P + e + j by ring] at this
      · by_cases hij : i < j
        · rw [getD_app_left os [P + e + j] (i := i) _ (by omega)]
          exact hcl' i hij
        · have hi' : i = j := by omega
          rw [hi', getD_app_right os [P + e + j] (i := j) _ (by omega), hlen, Nat.sub_self]
          refine ⟨⟨?_, fun c hc => ?_⟩, ?_⟩
          · rw [hcov, loadHolds_mul_gen_pow] at hmk
            simpa using hmk
          · have := hcells c hc
            rw [hent, loadHolds_mul_gen_pow,
              show claimCells * (P + e) + (claimCells * j + c) = claimCells * (P + e + j) + c by ring]
              at this
            simpa using this
          · rw [hent, mul_assoc, ← pow_add, show claimCells * (P + e) + claimCells * j = claimCells * (P + e + j) by
              ring]
            rfl
  obtain ⟨os, P, hlen, hw, hcv, hev, hcl'⟩ := aux G le_rfl
  exact ⟨os, P, hlen, hw, hcv, hev, ⟨by rw [hl, hlen], fun j hj => (hcl' j (by omega)).1⟩,
    fun i hi => (hcl' i hi).2⟩

/-! ## Records -/

/-- **Record `q` of a walk's chain**, `chain · (g^q)^MONO_REC`. -/
def monoRecAt (chain : E) (q : ℕ) : E := chain * (gen ^ q) ^ monoRec

theorem monoRecAt_zero (chain : E) : monoRecAt chain 0 = chain := by simp [monoRecAt]

theorem monoRecAt_succ (chain : E) (q : ℕ) :
    monoRecAt chain (q + 1) = monoRecAt chain q * gen ^ monoRec := by
  rw [monoRecAt, monoRecAt, pow_succ gen q, mul_pow, mul_assoc]

theorem monoRecAt_add (chain : E) (a q : ℕ) :
    monoRecAt (monoRecAt chain a) q = monoRecAt chain (a + q) := by
  rw [monoRecAt, monoRecAt, monoRecAt, pow_add, mul_pow, mul_assoc]

/-- **A record holds the walk's slot and entry at offset `O`**: `region · g^O` and
`entries · g^(CLAIM_CELLS O)` in its cells `KECCAK_STATE` and the next. -/
def RecOk (rd : Reader) (rec region entries : E) (O : ℕ) : Prop :=
  LoadHolds rd rec keccakState (region * gen ^ O) ∧
    LoadHolds rd rec (keccakState + 1) (entries * gen ^ (claimCells * O))

/-- **A record's token names the state `S`** (on a table's reader): its cell `FS_TOKEN`. -/
def TokAt (rd : Reader) (rec : E) (S : KeccakState) : Prop :=
  ∃ tok, LoadHolds rd rec fsToken tok ∧ (rd.free = false → rd.rows ≤ 2 ^ 30 → rd.TokenOf tok S)

private theorem load_next {rec v : E} {o : ℕ} (h : LoadHolds rd rec (monoRec + o) v) :
    LoadHolds rd (rec * gen ^ monoRec) o v :=
  (loadHolds_mul_gen_pow _ _ _ _ _).mpr h

/-! ## Frames -/

/-- **One frame**, its record `rec`: from the walk's pointers at `O` and the state the hash
continues, its `G` claims walk to `O'`, the next record `rec · g^MONO_REC` holds the walk's pointers
at `O'` and the token after the claims' `nb` blocks. -/
theorem frame_core (hm : MemOk rd) {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb)
    (hnb : 0 < nb) {rec cov0 ent0 mark region entries : E} {t0 : Option E} {O n : ℕ}
    {pre : List UInt8} (hpre : pre.length = rate * n)
    (h0 : rd.free = false → rd.rows ≤ 2 ^ 30 → InitR rd t0 (absorbChunks n zeroState pre))
    (hc0 : cov0 = region * gen ^ O) (he0 : ent0 = entries * gen ^ (claimCells * O))
    {gaps cells : List E} (hl : cells.length = claimCells * G)
    (hcl : ∀ j < G, MonoClaimAt rd cov0 ent0 mark gaps j cells)
    (hcG : LoadHolds rd rec (monoRec + keccakState) (covW cov0 gaps G * gen ^ G))
    (heE : LoadHolds rd rec (monoRec + keccakState + 1)
      (entW ent0 gaps G * gen ^ (claimCells * G)))
    {o0 o1 t : E} (hch : ChainR rd t0 cells nb false [o0, o1, t])
    (ht : LoadHolds rd rec (monoRec + fsToken) t) :
    ∃ (os : List ℕ) (O' : ℕ), os.length = G ∧ MonoWalk O os O' ∧
      MonoAt rd region entries mark os cells ∧ RecOk rd (rec * gen ^ monoRec) region entries O' ∧
      TokAt rd (rec * gen ^ monoRec) (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + nb) := by
  obtain ⟨os, P, hlen, hw, hcv, hev, hat, -⟩ := monoClaims_at hm hl hcl hc0 he0
  refine ⟨os, P + G, hlen, hw, hat, ⟨load_next ?_, load_next ?_⟩, ⟨t, load_next ht, fun hf hr => ?_⟩, ?_⟩
  · rwa [hcv, mul_assoc, ← pow_add] at hcG
  · rwa [hev, mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_assoc] at heE
  · exact (ChainR.token hf hr hpre (h0 hf hr) (by rw [hl]; exact hB) hnb hch).1
  · rw [List.length_append, hpre, length_cellsBytes, hl, hB, Nat.mul_add]

/-- **A frame of a frame loop** (`MonoFrameM`) at counter `g^q`, from record `q`. -/
theorem frame_step (hm : MemOk rd) {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb)
    (hnb : 0 < nb) {cG cE : E} (hcG : cG = gen ^ G) (hcE : cE = gen ^ (claimCells * G))
    {chain mark region entries : E} {q O n : ℕ} {pre : List UInt8} (hpre : pre.length = rate * n)
    (hf : MonoFrameM G nb cG cE rd chain mark (gen ^ q))
    (hr : RecOk rd (monoRecAt chain q) region entries O)
    (ht : TokAt rd (monoRecAt chain q) (absorbChunks n zeroState pre)) :
    ∃ (os : List ℕ) (cells : List E) (O' : ℕ), os.length = G ∧ MonoWalk O os O' ∧
      MonoAt rd region entries mark os cells ∧ RecOk rd (monoRecAt chain (q + 1)) region entries O' ∧
      TokAt rd (monoRecAt chain (q + 1)) (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + nb) := by
  subst hcG hcE
  obtain ⟨cov0, ent0, tok, h1, h2, gaps, cells, -, hl, hcl, hcv, hev, htk, o0, o1, t, hch, ht'⟩ := hf
  change LoadHolds rd (monoRecAt chain q) _ _ at h1 h2 hcv hev htk ht'
  obtain ⟨tok', htk', hS⟩ := ht
  obtain rfl := loadHolds_unique htk htk'
  rw [monoRecAt_succ]
  obtain ⟨os, O', hlen, hw, hat, hr', ht'', hpl⟩ := frame_core hm hB hnb hpre (t0 := some tok)
    (fun hf hr => hS hf hr) (loadHolds_unique h1 hr.1) (loadHolds_unique h2 hr.2) hl hcl hcv hev
    hch ht'
  exact ⟨os, cells, O', hlen, hw, hat, hr', ht'', hpl⟩

/-- **A first frame** (`WalkFrameM`) into the chain `chain`: record `1` after it. -/
theorem walkFrame_rec (hm : MemOk rd) {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb)
    (hnb : 0 < nb) {cG cE : E} (hcG : cG = gen ^ G) (hcE : cE = gen ^ (claimCells * G))
    {chain cov0 ent0 mark region entries : E} {t0 : Option E} {O n : ℕ} {pre : List UInt8}
    (hpre : pre.length = rate * n)
    (h0 : rd.free = false → rd.rows ≤ 2 ^ 30 → InitR rd t0 (absorbChunks n zeroState pre))
    (hc0 : cov0 = region * gen ^ O) (he0 : ent0 = entries * gen ^ (claimCells * O))
    (hw : WalkFrameM G nb cG cE rd chain cov0 ent0 mark t0) :
    ∃ (os : List ℕ) (cells : List E) (O' : ℕ), os.length = G ∧ MonoWalk O os O' ∧
      MonoAt rd region entries mark os cells ∧ RecOk rd (monoRecAt chain 1) region entries O' ∧
      TokAt rd (monoRecAt chain 1) (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + nb) := by
  subst hcG hcE
  obtain ⟨gaps, cells, -, hl, hcl, hcv, hev, o0, o1, t, hch, ht⟩ := hw
  rw [show monoRecAt chain 1 = chain * gen ^ monoRec by simp [monoRecAt]]
  obtain ⟨os, O', hlen, hw, hat, hr', ht', hpl⟩ :=
    frame_core hm hB hnb hpre h0 hc0 he0 hl hcl hcv hev hch ht
  exact ⟨os, cells, O', hlen, hw, hat, hr', ht', hpl⟩

/-- **A frame loop's frames** `k ≤ j < M` from record `k`: after `d` of them, the walk to `O`, the
record `k + d` at `O` and its token, and every record `k + d'`, `d' ≤ d`, at an offset at most `O`. -/
theorem monoFrames (hm : MemOk rd) {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb)
    (hnb : 0 < nb) {cG cE : E} (hcG : cG = gen ^ G) (hcE : cE = gen ^ (claimCells * G))
    {chain mark region entries : E} {k M O0 n0 : ℕ} {pre : List UInt8}
    (hpre0 : pre.length = rate * n0)
    (hstep : ∀ j, k ≤ j → j < M → MonoFrameM G nb cG cE rd chain mark (gen ^ j))
    (hr0 : RecOk rd (monoRecAt chain k) region entries O0)
    (ht0 : TokAt rd (monoRecAt chain k) (absorbChunks n0 zeroState pre)) :
    ∀ d, k + d ≤ M → ∃ (os : List ℕ) (cells : List E) (O : ℕ), os.length = G * d ∧
      MonoWalk O0 os O ∧ MonoAt rd region entries mark os cells ∧
      RecOk rd (monoRecAt chain (k + d)) region entries O ∧
      TokAt rd (monoRecAt chain (k + d)) (absorbChunks (n0 + nb * d) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n0 + nb * d) ∧
      ∀ d' ≤ d, ∃ O' ≤ O, RecOk rd (monoRecAt chain (k + d')) region entries O' := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨[], [], O0, rfl, monoWalk_nil O0, monoAt_nil rd _ _ _, hr0, by simpa using ht0,
      by simpa using hpre0, fun d' hd' => ⟨O0, le_rfl, ?_⟩⟩
    obtain rfl : d' = 0 := by omega
    exact hr0
  | succ d ih =>
    intro hd
    obtain ⟨os, cells, O, hlen, hw, hat, hr, ht, hpl, hall⟩ := ih (by omega)
    obtain ⟨os2, c2, O', hlen2, hw2, hat2, hr2, ht2, hpl2⟩ :=
      frame_step hm hB hnb hcG hcE hpl (hstep (k + d) (by omega) (by omega)) hr ht
    have hn : n0 + nb * (d + 1) = n0 + nb * d + nb := by ring
    refine ⟨os ++ os2, cells ++ c2, O', by rw [List.length_append, hlen, hlen2]; ring,
      monoWalk_append hw hw2, monoAt_append hat hat2, hr2, ?_, ?_, fun d' hd' => ?_⟩
    · rw [cellsBytes_append, ← List.append_assoc, hn]; exact ht2
    · rw [cellsBytes_append, ← List.append_assoc, hn]; exact hpl2
    · rcases Nat.lt_or_ge d' (d + 1) with h | h
      · obtain ⟨O'', hO'', hr''⟩ := hall d' (by omega)
        exact ⟨O'', le_trans hO'' hw2.2.2.1, hr''⟩
      · obtain rfl : d' = d + 1 := by omega
        exact ⟨O', le_rfl, hr2⟩

/-! ## The last claims -/

/-- A fresh last claims' state is the zero state. -/
theorem tokOk_fresh {rec : E} {t0 : Option E} (h : TokOk rd 1 rec t0) :
    InitR rd t0 (absorbChunks 0 zeroState []) := by
  obtain rfl : t0 = none := by simpa [TokOk] using h
  rfl

/-- A continuing last claims' state is the one its record's token names. -/
theorem tokOk_tokAt {rec : E} {S : KeccakState} {t0 : Option E} (hS : TokAt rd rec S)
    (h : TokOk rd 0 rec t0) (hf : rd.free = false) (hr : rd.rows ≤ 2 ^ 30) : InitR rd t0 S := by
  obtain ⟨tok, rfl, hl⟩ : ∃ tok, t0 = some tok ∧ LoadHolds rd rec fsToken tok := by
    simpa [TokOk] using h
  obtain ⟨tok', hl', hT⟩ := hS
  obtain rfl := loadHolds_unique hl hl'
  exact hT hf hr

/-- **`child_claim_list_mono_last__L{k}_L{f}`** from the walk's pointers at `O` and the state after
`pre`: `k` claims walking from `O` to `O'`, their digest after `pre`, and the walk's end
`region · g^O' = q · reg` for a `q` range checked against `limit`. -/
theorem monoLast_walk (hm : MemOk rd) {k f : ℕ} (hk : k < 64)
    {rec cov0 ent0 reg mark limit d0 d1 region entries : E} {O n : ℕ} {pre : List UInt8}
    (h : MonoLastM k f rd [rec, cov0, ent0, reg, mark, limit] [d0, d1])
    (hc0 : cov0 = region * gen ^ O) (he0 : ent0 = entries * gen ^ (claimCells * O))
    (hpre : pre.length = rate * n)
    (h0 : ∀ t0, TokOk rd f rec t0 → rd.free = false → rd.rows ≤ 2 ^ 30 →
      InitR rd t0 (absorbChunks n zeroState pre)) :
    ∃ (os : List ℕ) (cells : List E) (O' : ℕ), os.length = k ∧ MonoWalk O os O' ∧
      MonoAt rd region entries mark os cells ∧
      (rd.free = false → rd.rows ≤ 2 ^ 30 →
        [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) ∧
      ∃ q, region * gen ^ O' = q * reg ∧ RangeChecked rd q limit := by
  obtain ⟨t0, htok, h⟩ := h
  split at h
  · rename_i hk0
    obtain ⟨hch, q, hq, hrc⟩ := h
    refine ⟨[], [], O, by simp [hk0], monoWalk_nil O, monoAt_nil rd _ _ _, fun hf hr => ?_, q,
      by rw [← hc0]; exact hq, hrc⟩
    have := ChainR.digest hf hr hpre (h0 t0 htok hf hr) (cells := []) (len := 0) le_rfl
      (getD_cellsBytes_of_le (by simp)) hch (.inr rfl)
    rw [this, List.take_of_length_le (by simp [digestCells])]
    simp
  · rename_i hk0
    obtain ⟨gaps, cells, -, hl, hcl, hch, q, hq, hrc⟩ := h
    obtain ⟨os, P, hlen, hw, hcv, -, hat, -⟩ := monoClaims_at hm hl hcl hc0 he0
    refine ⟨os, cells, P + k, hlen, hw, hat, fun hf hr => ?_, q, ?_, hrc⟩
    · have := ChainR.digest hf hr hpre (h0 t0 htok hf hr) (cells := cells)
        (len := 16 * (claimCells * k)) (le_of_eq (by rw [hl]))
        (getD_cellsBytes_of_le (le_of_eq (by rw [hl]))) hch (.inr rfl)
      rw [this, List.take_of_length_le (by simp [digestCells]),
        show 16 * (claimCells * k) = (cellsBytes cells).length by simp [hl], List.take_length]
    · rw [← hq, hcv, word_two_pow hk, mul_assoc, ← pow_add]

/-! ## The walk's end -/

/-- **The walk's end is the bound's exponent**: with a claim marked (so `region ≠ 0`),
`region · g^O = q · region`, `q` range checked against `limit`, put `limit = g^L`, `O ≤ L`. -/
theorem monoEnd (hm : MemOk rd) {region entries mark limit q : E} {os : List ℕ} {cells : List E}
    {O : ℕ} (hat : MonoAt rd region entries mark os cells) (hpos : 0 < os.length)
    (hO : O < 2 ^ 64 - 1) (hb : region * gen ^ O = q * region) (hrc : RangeChecked rd q limit) :
    ∃ L < 2 ^ 33, limit = gen ^ L ∧ O ≤ L := by
  have hr0 := ne_zero_of_load hm (hat.2 0 hpos).1
  obtain ⟨y, t1, t2, h1, h2, h3⟩ := hrc
  obtain ⟨e, e', he, he', hx, hk⟩ := rc_sound hm ⟨h1, h2, h3⟩
  rw [hx, mul_comm (gen ^ e)] at hb
  have := gen_pow_inj hO (by omega) (mul_left_cancel₀ hr0 hb)
  exact ⟨e + e', by omega, hk, by omega⟩

/-- **Every slot lies below the log of `limit`.** -/
theorem monoSlots (hm : MemOk rd) {region entries mark limit q : E} {os : List ℕ} {cells : List E}
    {O0 O : ℕ} (hw : MonoWalk O0 os O) (hat : MonoAt rd region entries mark os cells)
    (hO : O < 2 ^ 64 - 1) (hb : region * gen ^ O = q * region) (hrc : RangeChecked rd q limit) :
    ∀ j < os.length, SlotBelow limit (os.getD j 0) := by
  intro j hj
  obtain ⟨L, hL, hlim, hOL⟩ := monoEnd hm hat (by omega) hO hb hrc
  exact ⟨L, hL, hlim, by have := (hw.2.1 j hj).2; omega⟩

/-! ## `child_claim_list_mono` -/

/-- A loop's iterations from `g^k` up to its end `g^b`, `k < b < 2^32`, are those to `b`. -/
private theorem loop_upto {k b : ℕ} (hb : b < 2 ^ 32) (hk : k < b) {P : ℕ → Prop}
    (h : ∃ M, k < M ∧ gen ^ b = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ gen ^ b) ∧
      ∀ j, k ≤ j → j < M → P j) : ∀ j, k ≤ j → j < b → P j := by
  obtain ⟨M, -, hM, hmin, hP⟩ := h
  rcases Nat.lt_or_ge b M with hlt | hge
  · exact absurd rfl (hmin b hk hlt)
  · obtain rfl : M = b := gen_pow_inj (by omega) (by omega) hM.symm
    exact hP

/-- A loop called unless its counter `g^k` is its end `g^b`: its iterations `k ≤ j < b`. -/
private theorem loop_steps {k b : ℕ} (hb : b < 2 ^ 32) (hkb : k ≤ b) {P : ℕ → Prop}
    (h : gen ^ k + gen ^ b ≠ 0 → ∃ M, k < M ∧ gen ^ b = gen ^ M ∧
      (∀ j, k < j → j < M → gen ^ j ≠ gen ^ b) ∧ ∀ j, k ≤ j → j < M → P j) :
    ∀ j, k ≤ j → j < b → P j := by
  rcases Nat.eq_or_lt_of_le hkb with rfl | hlt
  · exact fun j h1 h2 => absurd h2 (by omega)
  · refine loop_upto hb hlt (h fun h0 => ?_)
    have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp h0)
    omega

private theorem pow_add_one_eq_zero {a : ℕ} (ha : a < 2 ^ 32) (h : gen ^ a + 1 = 0) : a = 0 :=
  (gen_pow_eq_one_iff (by omega)).mp (e_add_eq_zero_iff.mp h)

private theorem bigB : 16 * (claimCells * claimBig) = rate * 32 := rfl
private theorem groupB : 16 * (claimCells * claimGroup) = rate * 4 := rfl

/-- **`child_claim_list_mono` at its record chain `chain`**, its calls the program's: `bigs = g^a`,
`groups = g^b`, `rest = g^c`; the `CLAIM_BIG a + CLAIM_GROUP b + c` claims walked from slot `0` to
`O`, marked `base` in the coverage slots from `region`, their cells from `entries`; their digest;
every record `1 ≤ q ≤ a + b` at an offset at most `O`; and `region · g^O = q · region`, `q` range
checked against `limit`. -/
theorem monoBody_walk (hm : MemOk rd) {C : CallRel}
    (hC : ∀ f args rets, C f args rets → coreProgram.Rel rd f args rets)
    {chain e reg base lim b g r d0 d1 : E}
    (h : MonoBodyAt C rd chain [e, reg, base, lim, b, g, r] [d0, d1]) :
    ∃ a bb c, a < 2 ^ 32 ∧ b = gen ^ a ∧ bb < 2 ^ 32 ∧ g = gen ^ bb ∧ c < claimGroup ∧ r = gen ^ c ∧
      ∃ (os : List ℕ) (cells : List E) (O : ℕ), os.length = claimBig * a + claimGroup * bb + c ∧
        MonoWalk 0 os O ∧ MonoAt rd reg e base os cells ∧
        (rd.free = false → rd.rows ≤ 2 ^ 30 → [d0, d1] = digestCells (keccak256 (cellsBytes cells))) ∧
        (∀ q, 1 ≤ q → q ≤ a + bb → ∃ O' ≤ O, RecOk rd (monoRecAt chain q) reg e O') ∧
        ∃ q, reg * gen ^ O = q * reg ∧ RangeChecked rd q lim := by
  obtain ⟨-, hb1, hbn, ⟨tb, htb⟩, tg, htg⟩ := h
  obtain ⟨a, ha, rfl⟩ := load_gpow hm htb
  obtain ⟨bb, hbb, rfl⟩ := load_gpow hm htg
  have hreg0 : reg = reg * gen ^ 0 := by rw [pow_zero, mul_one]
  have hent0 : e = e * gen ^ (claimCells * 0) := by rw [mul_zero, pow_zero, mul_one]
  -- the last claims from record `q` of a chain, after the frames' claims
  have hlast : ∀ {ch : E} {q O n : ℕ} {pre : List UInt8}, pre.length = rate * n →
      RecOk rd (monoRecAt ch q) reg e O → TokAt rd (monoRecAt ch q) (absorbChunks n zeroState pre) →
      LastFromM C rd (monoRecAt ch q) reg base lim r d0 d1 →
      ∃ c < claimGroup, r = gen ^ c ∧ ∃ (os : List ℕ) (cells : List E) (O' : ℕ), os.length = c ∧
        MonoWalk O os O' ∧ MonoAt rd reg e base os cells ∧
        (rd.free = false → rd.rows ≤ 2 ^ 30 →
          [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) ∧
        ∃ q', reg * gen ^ O' = q' * reg ∧ RangeChecked rd q' lim := by
    intro ch q O n pre hpre hr ht hl
    obtain ⟨lc, le, hlc, hle, c, hc, hr', hcall⟩ := hl
    have hml := (ml_iff rd c 0 hc (by omega) _ _).mp (hC _ _ _ hcall)
    obtain ⟨os, cells, O', hlen, hw, hat, hd, hq⟩ := monoLast_walk hm (lt_trans hc (by decide)) hml
      (loadHolds_unique hlc hr.1) (loadHolds_unique hle hr.2) hpre
      fun t0 htok hf hrw => tokOk_tokAt ht htok hf hrw
    exact ⟨c, hc, by rw [hr', gen_pow_eq_ofK], os, cells, O', hlen, hw, hat, hd, hq⟩
  by_cases hb1' : gen ^ a + 1 = 0
  · obtain rfl := pow_add_one_eq_zero ha hb1'
    obtain ⟨-, hg1, hgn⟩ := hb1 hb1'
    by_cases hg1' : gen ^ bb + 1 = 0
    · -- no frames: the last claims fresh from `region` and `entries`
      obtain rfl := pow_add_one_eq_zero hbb hg1'
      obtain ⟨c, hc, hr', hcall⟩ := hg1 hg1'
      have hml := (ml_iff rd c 1 hc (by omega) _ _).mp (hC _ _ _ hcall)
      obtain ⟨os, cells, O, hlen, hw, hat, hd, hq⟩ := monoLast_walk hm (lt_trans hc (by decide)) hml hreg0 hent0
        (pre := []) (n := 0) rfl fun t0 htok _ _ => tokOk_fresh htok
      exact ⟨0, 0, c, by omega, rfl, by omega, rfl, hc,
        by rw [hr', gen_pow_eq_ofK], os, cells, O, by simp [hlen], hw, hat,
        fun hf hr => by simpa using hd hf hr, fun q h1 h2 => absurd h2 (by omega), hq⟩
    · -- the first group frame, the groups' loop from `g`, the last claims
      have hbb0 : bb ≠ 0 := by rintro rfl; exact hg1' (by rw [pow_zero]; exact e_add_eq_zero_iff.mpr rfl)
      obtain ⟨hwf, -, hloop, hl⟩ := hgn hg1'
      obtain ⟨os1, c1, O1, hlen1, hw1, hat1, hr1, ht1, hp1⟩ :=
        walkFrame_rec hm groupB (by decide) cGroup_eq eGroup_eq (pre := []) (n := 0) (t0 := none) rfl
          (fun _ _ => rfl) hreg0 hent0 hwf
      have hstep := loop_steps (k := 1) hbb (by omega) fun hne =>
        (child_claim_list_mono_loop0_iff rd 1 (gen ^ bb) chain base).mp (by
          rw [pow_one] at hne ⊢; exact hC _ _ _ (hloop hne))
      obtain ⟨os2, c2, O2, hlen2, hw2, hat2, hr2, ht2, hp2, hall2⟩ :=
        monoFrames hm groupB (by decide) cGroup_eq eGroup_eq hp1 hstep hr1 ht1 (bb - 1) (by omega)
      have hq : 1 + (bb - 1) = bb := by omega
      rw [hq] at hr2 ht2
      have hlast' : chain * (gen ^ 0) ^ monoRec * (gen ^ bb) ^ monoRec = monoRecAt chain bb := by
        simp [monoRecAt]
      rw [hlast'] at hl
      obtain ⟨c, hc, hr', os3, c3, O3, hlen3, hw3, hat3, hd3, hq3⟩ := hlast hp2 hr2 ht2 hl
      refine ⟨0, bb, c, by omega, by rw [pow_zero], hbb, rfl, hc, hr', os1 ++ os2 ++ os3,
        c1 ++ c2 ++ c3, O3, ?_, monoWalk_append (monoWalk_append hw1 hw2) hw3,
        monoAt_append (monoAt_append hat1 hat2) hat3, fun hf hr => ?_, fun q h1 h2 => ?_, hq3⟩
      · rw [List.length_append, List.length_append, hlen1, hlen2, hlen3]
        have h17 : claimGroup = 17 := rfl
        rw [h17, show claimBig = 136 from rfl]; omega
      · rw [hd3 hf hr]; simp [cellsBytes_append]
      · obtain ⟨O', hO', hr'⟩ := hall2 (q - 1) (by omega)
        rw [show 1 + (q - 1) = q by omega] at hr'
        exact ⟨O', le_trans hO' (le_trans hw3.2.2.1 le_rfl), hr'⟩
  · -- the first big frame, the big frames' loop from `g`, the groups' loop from `1`, the last claims
    have ha0 : a ≠ 0 := by rintro rfl; exact hb1' (by rw [pow_zero]; exact e_add_eq_zero_iff.mpr rfl)
    obtain ⟨hwf, -, hloop1, -, hloop2, hl⟩ := hbn hb1'
    obtain ⟨os1, c1, O1, hlen1, hw1, hat1, hr1, ht1, hp1⟩ :=
      walkFrame_rec hm bigB (by decide) cBig_eq eBig_eq (pre := []) (n := 0) (t0 := none) rfl
        (fun _ _ => rfl) hreg0 hent0 hwf
    have hstep1 := loop_steps (k := 1) ha (by omega) fun hne =>
      (child_claim_list_mono_loop1_iff rd 1 (gen ^ a) chain base).mp (by
        rw [pow_one] at hne ⊢; exact hC _ _ _ (hloop1 hne))
    obtain ⟨os2, c2, O2, hlen2, hw2, hat2, hr2, ht2, hp2, hall2⟩ :=
      monoFrames hm bigB (by decide) cBig_eq eBig_eq hp1 hstep1 hr1 ht1 (a - 1) (by omega)
    have hq : 1 + (a - 1) = a := by omega
    rw [hq] at hr2 ht2
    have hstep2 := loop_steps (k := 0) hbb (by omega) fun hne =>
      (child_claim_list_mono_loop2_iff rd 0 (gen ^ bb) (monoRecAt chain a) base).mp (by
        rw [pow_zero] at hne ⊢; exact hC _ _ _ (hloop2 hne))
    rw [← monoRecAt_zero (monoRecAt chain a)] at hr2 ht2
    obtain ⟨os3, c3, O3, hlen3, hw3, hat3, hr3, ht3, hp3, hall3⟩ :=
      monoFrames hm groupB (by decide) cGroup_eq eGroup_eq hp2 hstep2 hr2 ht2 bb (by omega)
    rw [Nat.zero_add] at hr3 ht3
    have hlast' : chain * (gen ^ a) ^ monoRec * (gen ^ bb) ^ monoRec =
        monoRecAt (monoRecAt chain a) bb := rfl
    rw [hlast'] at hl
    obtain ⟨c, hc, hr', os4, c4, O4, hlen4, hw4, hat4, hd4, hq4⟩ := hlast hp3 hr3 ht3 hl
    refine ⟨a, bb, c, ha, rfl, hbb, rfl, hc, hr', os1 ++ os2 ++ os3 ++ os4, c1 ++ c2 ++ c3 ++ c4, O4,
      ?_, monoWalk_append (monoWalk_append (monoWalk_append hw1 hw2) hw3) hw4,
      monoAt_append (monoAt_append (monoAt_append hat1 hat2) hat3) hat4, fun hf hr => ?_,
      fun q h1 h2 => ?_, hq4⟩
    · rw [List.length_append, List.length_append, List.length_append, hlen1, hlen2, hlen3, hlen4]
      have h17 : claimGroup = 17 := rfl
      rw [h17, show claimBig = 136 from rfl]; omega
    · rw [hd4 hf hr]; simp [cellsBytes_append]
    · have h34 := le_trans hw3.2.2.1 hw4.2.2.1
      rcases Nat.lt_or_ge a q with hqa | hqa
      · obtain ⟨O', hO', hr'⟩ := hall3 (q - a) (by omega)
        rw [Nat.zero_add, monoRecAt_add, show a + (q - a) = q by omega] at hr'
        exact ⟨O', le_trans hO' hw4.2.2.1, hr'⟩
      · obtain ⟨O', hO', hr'⟩ := hall2 (q - 1) (by omega)
        rw [show 1 + (q - 1) = q by omega] at hr'
        exact ⟨O', le_trans hO' h34, hr'⟩

/-- **`child_claim_list_mono`** on the core relation: its arguments, and `monoBody_walk` at some
record chain. -/
theorem child_claim_list_mono_walk {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «child_claim_list_mono» args rets) :
    ∃ entries region base limit bigs groups rest d0 d1 chain,
      args = [entries, region, base, limit, bigs, groups, rest] ∧ rets = [d0, d1] ∧
      MonoBodyAt (coreProgram.Rel rd) rd chain args rets := by
  obtain ⟨chain, hb⟩ := child_claim_list_mono_fwd h
  match args, rets, hb with
  | [e, reg, base, lim, b, g, r], [d0, d1], hb => exact ⟨e, reg, base, lim, b, g, r, d0, d1, chain, rfl, rfl, hb⟩

end
end LeanVM.Guest.B1.Digest
