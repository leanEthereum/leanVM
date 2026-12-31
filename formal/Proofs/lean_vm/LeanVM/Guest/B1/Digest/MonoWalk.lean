/-
  LeanVM.Guest.B1.Digest.MonoWalk

  The gap walk of `child_claim_list_mono`: its slots, its claims, its records and its digest.
-/

module

public import LeanVM.Guest.B1.Digest.MonoBodyRef
import LeanVM.Guest.B1.Digest.MonoBody
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The gap walk

Claim `j` of a frame moves the walk's slot `P` on by its hinted gap `g^e`, `e < 2^32` (read
through: `load_gpow`), and sits at the offset `P + e + SLOT_CELLS j`. From an offset `O` the claims' offsets
`os` walk to `O'` (`MonoWalk O os O'`): each lies at least a slot past the one before, less than `2^32` more.
Each claim's `CLAIM_CELLS` cells are read at `entries · g^o`, its mark after them (`MonoAt`). Record `q` of a
chain, `chain · g^(MONO_REC q)` (`monoRecAt`), holds the walk's slot at an offset (`RecOk`) and the cells of
the sponge after the claims before it (`RecState`).

`monoClaims_at` walks a frame's claims, `frame_step` a frame, `monoFrames` a frame loop,
`monoLast_walk` the last claims. `monoBody_walk` gives `child_claim_list_mono` at its
record chain: `bigs = g^a`, `groups = g^b`, `rest = g^c`, its `CLAIM_BIG a + CLAIM_GROUP b + c`
claims walked from `0` to `O`, their digest, every record `1 ≤ q ≤ a + b` at an offset at most
`O`, and `entries · g^O = q · entries` for a `q` range checked against `limit^SLOT_CELLS`
(`child_claim_list_mono_walk` on the core relation). `monoFits` puts every claim inside the region.

The offsets never wrap around the order of `g`: the claims are read, so `entries · g^o` is an address
below `2^32` for each, and a step of less than `2^33` between two such addresses is their difference
(`MonoWalk.end_le`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Walks -/

/-- **A gap walk from offset `O` to `O'`** through the claims' offsets: each at least where the walk
stands, less than `2^32` past it, the walk then a slot past the claim. -/
def MonoWalk : ℕ → List ℕ → ℕ → Prop
  | O, [], O' => O = O'
  | O, o :: os, O' => O ≤ o ∧ o < O + 2 ^ 32 ∧ MonoWalk (o + slotCells) os O'

private theorem getD_app_left {α : Type} (l l' : List α) {i : ℕ} (d : α) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_app_right {α : Type} (l l' : List α) {i : ℕ} (d : α) (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem monoWalk_nil (O : ℕ) : MonoWalk O [] O := rfl

theorem monoWalk_single {O e : ℕ} (he : e < 2 ^ 32) : MonoWalk O [O + e] (O + e + slotCells) :=
  ⟨by omega, by omega, rfl⟩

theorem monoWalk_append : ∀ {os os' : List ℕ} {O O' O'' : ℕ}, MonoWalk O os O' → MonoWalk O' os' O'' →
    MonoWalk O (os ++ os') O''
  | [], _, _, _, _, rfl, h => h
  | _ :: _, _, _, _, _, ⟨h1, h2, h3⟩, h => ⟨h1, h2, monoWalk_append h3 h⟩

theorem MonoWalk.le : ∀ {os : List ℕ} {O O' : ℕ}, MonoWalk O os O' → O ≤ O'
  | [], _, _, rfl => le_rfl
  | _ :: _, _, _, ⟨h1, _, h3⟩ => by have := MonoWalk.le h3; omega

/-- A walk's claims lie between its ends. -/
theorem MonoWalk.mem : ∀ {os : List ℕ} {O O' : ℕ}, MonoWalk O os O' → ∀ j < os.length,
    O ≤ os.getD j 0 ∧ os.getD j 0 + slotCells ≤ O'
  | [], _, _, _, _, hj => absurd hj (by simp)
  | _ :: _, _, _, ⟨h1, _, h3⟩, 0, _ => ⟨by simpa using h1, by simpa using MonoWalk.le h3⟩
  | _ :: _, _, _, ⟨h1, _, h3⟩, j + 1, hj => by
    have := MonoWalk.mem h3 j (by simpa using hj)
    simp only [List.getD_cons_succ]
    omega

/-- **Along a walk each claim is at least a slot past those before it.** -/
theorem MonoWalk.step : ∀ {os : List ℕ} {O O' : ℕ}, MonoWalk O os O' → ∀ {i j : ℕ}, i < j → j < os.length →
    os.getD i 0 + slotCells ≤ os.getD j 0
  | [], _, _, _, _, _, _, hj => absurd hj (by simp)
  | _ :: _, _, _, ⟨_, _, h3⟩, 0, j + 1, _, hj => by
    simpa using (MonoWalk.mem h3 j (by simpa using hj)).1
  | _ :: _, _, _, ⟨_, _, h3⟩, i + 1, j + 1, hij, hj => by
    simpa using MonoWalk.step h3 (Nat.lt_of_succ_lt_succ hij) (by simpa using hj)

/-- **A walk whose claims are addresses does not wrap**: from a claim at the address `g^p`, `p < 2^32`, it ends
less than `2^32 - p` past that claim's slot. -/
private theorem end_le_aux {entries : E} : ∀ {os : List ℕ} {o p O' : ℕ}, MonoWalk (o + slotCells) os O' →
    entries * gen ^ o = gen ^ p → p < 2 ^ 32 → (∀ o' ∈ os, ∃ p' < 2 ^ 32, entries * gen ^ o' = gen ^ p') →
    O' + p ≤ o + slotCells + 2 ^ 32
  | [], _, _, _, rfl, _, hp, _ => by omega
  | o' :: os, o, p, O', ⟨h1, h2, h3⟩, ho, hp, h => by
    obtain ⟨p', hp', ho'⟩ := h o' (by simp)
    have hd : gen ^ p' = gen ^ (p + (o' - o)) := by
      rw [pow_add, ← ho, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), ho']
    have he : p' = p + (o' - o) := gen_pow_inj (by omega) (by simp only [slotCells] at *; omega) hd
    have := end_le_aux h3 ho' hp' fun o'' h'' => h o'' (by simp [h''])
    omega

/-- **A walk from `0` whose claims are addresses ends below `2^34`.** -/
theorem MonoWalk.end_le {entries : E} {os : List ℕ} {O' : ℕ} (hw : MonoWalk 0 os O')
    (h : ∀ o ∈ os, ∃ p < 2 ^ 32, entries * gen ^ o = gen ^ p) : O' < 2 ^ 34 := by
  match os, hw with
  | [], hw => have : (0 : ℕ) = O' := hw; omega
  | o :: os, ⟨_, h2, h3⟩ =>
    obtain ⟨p, hp, ho⟩ := h o (by simp)
    have := end_le_aux h3 ho hp fun o' h' => h o' (by simp [h'])
    simp only [slotCells] at this
    omega

variable {rd : Reader}

/-- **The claims of a walk**: claim `j`'s `CLAIM_CELLS` cells at `entries · g^(os j)`, the mark after them. -/
def MonoAt (rd : Reader) (entries mark : E) (os : List ℕ) (cells : List E) : Prop :=
  cells.length = claimCells * os.length ∧ ∀ j < os.length,
    LoadHolds rd entries (os.getD j 0 + claimCells) mark ∧
    ∀ c < claimCells, LoadHolds rd entries (os.getD j 0 + c) (cells.getD (claimCells * j + c) 0)

theorem monoAt_nil (rd : Reader) (entries mark : E) : MonoAt rd entries mark [] [] :=
  ⟨rfl, fun _ h => absurd h (by simp)⟩

theorem monoAt_append {entries mark : E} {os os' : List ℕ} {cells cells' : List E}
    (h1 : MonoAt rd entries mark os cells) (h2 : MonoAt rd entries mark os' cells') :
    MonoAt rd entries mark (os ++ os') (cells ++ cells') := by
  obtain ⟨l1, c1⟩ := h1
  obtain ⟨l2, c2⟩ := h2
  unfold MonoAt
  simp only [claimCells] at l1 l2 c1 c2 ⊢
  refine ⟨by rw [List.length_append, List.length_append, l1, l2]; ring, fun j hj => ?_⟩
  rw [List.length_append] at hj
  by_cases hj1 : j < os.length
  · rw [getD_app_left _ _ _ hj1]
    refine ⟨(c1 j hj1).1, fun c hc => ?_⟩
    rw [getD_app_left cells cells' (i := claimCells * j + c) _ (by simp only [claimCells]; omega)]
    exact (c1 j hj1).2 c hc
  · rw [getD_app_right os os' (i := j) _ (by omega)]
    obtain ⟨h1, h2⟩ := c2 (j - os.length) (by omega)
    refine ⟨h1, fun c hc => ?_⟩
    rw [getD_app_right cells cells' (i := claimCells * j + c) _ (by simp only [claimCells]; omega),
      show claimCells * j + c - cells.length = claimCells * (j - os.length) + c by simp only [claimCells]; omega]
    exact h2 c hc

/-- A pointer loaded through is nonzero. -/
theorem ne_zero_of_load (hm : MemOk rd) {p v : E} {o : ℕ} (h : LoadHolds rd p o v) : p ≠ 0 := by
  rw [← Nat.add_zero o, ← loadHolds_mul_gen_pow] at h
  obtain ⟨f, -, hf⟩ := load_gpow hm h
  rintro rfl
  rw [zero_mul] at hf
  exact pow_ne_zero f gen_ne_zero hf.symm

/-! ## A frame's claims -/

/-- **A frame's claims walk**: from the slot `entries · g^O`, `G` claims (`MonoClaimAt`) sit at offsets `os`
walking from `O` to `P + SLOT_CELLS G`, the walk's pointer then at `P`. -/
theorem monoClaims_at (hm : MemOk rd) {slot0 mark entries : E} {gaps cells : List E}
    {G O : ℕ} (hl : cells.length = claimCells * G)
    (hcl : ∀ j < G, MonoClaimAt rd slot0 mark gaps j cells) (h0 : slot0 = entries * gen ^ O) :
    ∃ (os : List ℕ) (P : ℕ), os.length = G ∧ MonoWalk O os (P + slotCells * G) ∧
      slotW slot0 gaps G = entries * gen ^ P ∧ MonoAt rd entries mark os cells ∧
      ∀ i < G, slotW slot0 gaps (i + 1) * gen ^ (slotCells * i) = entries * gen ^ os.getD i 0 := by
  have aux : ∀ j ≤ G, ∃ (os : List ℕ) (P : ℕ), os.length = j ∧ MonoWalk O os (P + slotCells * j) ∧
      slotW slot0 gaps j = entries * gen ^ P ∧
      ∀ i < j, (LoadHolds rd entries (os.getD i 0 + claimCells) mark ∧ ∀ c < claimCells,
        LoadHolds rd entries (os.getD i 0 + c) (cells.getD (claimCells * i + c) 0)) ∧
        slotW slot0 gaps (i + 1) * gen ^ (slotCells * i) = entries * gen ^ os.getD i 0 := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨[], O, rfl, by simpa using monoWalk_nil O, h0, fun i hi => absurd hi (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨os, P, hlen, hw, hsv, hcl'⟩ := ih (by omega)
      obtain ⟨⟨t, ht⟩, hmk, hcells⟩ := hcl j (by omega)
      obtain ⟨e, he, hg⟩ := load_gpow hm ht
      have hslot : slotW slot0 gaps (j + 1) = entries * gen ^ (P + e) := by
        rw [slotW, hsv, hg, pow_add, mul_assoc]
      refine ⟨os ++ [P + slotCells * j + e], P + e, by simp [hlen], ?_, hslot, fun i hi => ?_⟩
      · have := monoWalk_append hw (monoWalk_single (O := P + slotCells * j) he)
        rwa [show P + slotCells * j + e + slotCells = P + e + slotCells * (j + 1) by ring] at this
      · by_cases hij : i < j
        · rw [getD_app_left os [P + slotCells * j + e] (i := i) _ (by omega)]
          exact hcl' i hij
        · have hi' : i = j := by omega
          rw [hi', getD_app_right os [P + slotCells * j + e] (i := j) _ (by omega), hlen, Nat.sub_self]
          refine ⟨⟨?_, fun c hc => ?_⟩, ?_⟩
          · rw [hslot, loadHolds_mul_gen_pow,
              show P + e + (slotCells * j + claimCells) = P + slotCells * j + e + claimCells by ring] at hmk
            simpa using hmk
          · have := hcells c hc
            rw [hslot, loadHolds_mul_gen_pow,
              show P + e + (slotCells * j + c) = P + slotCells * j + e + c by ring] at this
            simpa using this
          · rw [hslot, mul_assoc, ← pow_add, show P + e + slotCells * j = P + slotCells * j + e by ring]
            rfl
  obtain ⟨os, P, hlen, hw, hsv, hcl'⟩ := aux G le_rfl
  exact ⟨os, P, hlen, hw, hsv, ⟨by rw [hl, hlen], fun j hj => (hcl' j (by omega)).1⟩,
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

/-- **A record holds the walk's slot at offset `O`**: `entries · g^O` in its cell `KECCAK_STATE`. -/
def RecOk (rd : Reader) (rec entries : E) (O : ℕ) : Prop :=
  LoadHolds rd rec keccakState (entries * gen ^ O)

private theorem load_next {rec v : E} {o : ℕ} (h : LoadHolds rd rec (monoRec + o) v) :
    LoadHolds rd (rec * gen ^ monoRec) o v :=
  (loadHolds_mul_gen_pow _ _ _ _ _).mpr h

/-! ## Frames -/

/-- **One frame**, its record `rec`: from the walk's slot at `O` and the state the hash
continues, its `G` claims walk to `O'`, the next record `rec · g^MONO_REC` holds the walk's slot
at `O'` and the state after the claims' `nb` blocks. -/
theorem frame_core (hm : MemOk rd) {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb)
    (hnb : 0 < nb) {rec slot0 mark entries : E} {init : List E} {O n : ℕ}
    {pre : List UInt8} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre))
    (hs0 : slot0 = entries * gen ^ O) {gaps cells : List E} (hl : cells.length = claimCells * G)
    (hcl : ∀ j < G, MonoClaimAt rd slot0 mark gaps j cells)
    (hcS : LoadHolds rd rec (monoRec + keccakState) (slotW slot0 gaps G * gen ^ (slotCells * G)))
    {out : List E} (hch : ChainR init cells nb (.state .even) out)
    (ht : RecAt rd (rec * gen ^ monoRec) out) :
    ∃ (os : List ℕ) (O' : ℕ), os.length = G ∧ MonoWalk O os O' ∧
      MonoAt rd entries mark os cells ∧ RecOk rd (rec * gen ^ monoRec) entries O' ∧
      RecState rd (rec * gen ^ monoRec) (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + nb) := by
  obtain ⟨os, P, hlen, hw, hsv, hat, -⟩ := monoClaims_at hm hl hcl hs0
  obtain ⟨hS, hlen'⟩ := ChainR.state hpre h0 (by rw [hl]; exact hB) hnb hch
  refine ⟨os, P + slotCells * G, hlen, hw, hat, load_next ?_, ?_, hlen'⟩
  · rwa [hsv, mul_assoc, ← pow_add] at hcS
  · rw [RecState, ← hS.eq_stateCells ht.1]; exact ht

/-- **A frame of a frame loop** (`MonoFrameM`) at counter `g^q`, from record `q`. -/
theorem frame_step (hm : MemOk rd) {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb)
    (hnb : 0 < nb) {cS : E} (hcS : cS = gen ^ (slotCells * G))
    {chain mark entries : E} {q O n : ℕ} {pre : List UInt8} (hpre : pre.length = rate * n)
    (hf : MonoFrameM G nb cS rd chain mark (gen ^ q))
    (hr : RecOk rd (monoRecAt chain q) entries O)
    (ht : RecState rd (monoRecAt chain q) (absorbChunks n zeroState pre)) :
    ∃ (os : List ℕ) (cells : List E) (O' : ℕ), os.length = G ∧ MonoWalk O os O' ∧
      MonoAt rd entries mark os cells ∧ (∀ x ∈ cells, x.limb 2 = 0) ∧
      RecOk rd (monoRecAt chain (q + 1)) entries O' ∧
      RecState rd (monoRecAt chain (q + 1)) (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + nb) := by
  subst hcS
  obtain ⟨slot0, init, h1, gaps, cells, -, hl, hcl, hsv, hinit, out, hch, ht'⟩ := hf
  change LoadHolds rd (monoRecAt chain q) _ _ at h1 hsv
  change RecAt rd (monoRecAt chain q) _ at hinit
  change RecAt rd (monoRecAt chain q * gen ^ monoRec) _ at ht'
  rw [monoRecAt_succ]
  obtain ⟨os, O', hlen, hw, hat, hr', ht'', hpl⟩ := frame_core hm hB hnb hpre
    (ht.initR hinit) (loadHolds_unique h1 hr) hl hcl hsv hch ht'
  exact ⟨os, cells, O', hlen, hw, hat, ChainR.cells_tops (ht.initR hinit) (by rw [hl]; exact hB) hch,
    hr', ht'', hpl⟩

/-- **A frame loop's frames** `k ≤ j < M` from record `k`: after `d` of them, the walk to `O`, the
record `k + d` at `O` and its state, and every record `k + d'`, `d' ≤ d`, at an offset at most `O`. -/
theorem monoFrames (hm : MemOk rd) {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb)
    (hnb : 0 < nb) {cS : E} (hcS : cS = gen ^ (slotCells * G))
    {chain mark entries : E} {k M O0 n0 : ℕ} {pre : List UInt8}
    (hpre0 : pre.length = rate * n0)
    (hstep : ∀ j, k ≤ j → j < M → MonoFrameM G nb cS rd chain mark (gen ^ j))
    (hr0 : RecOk rd (monoRecAt chain k) entries O0)
    (ht0 : RecState rd (monoRecAt chain k) (absorbChunks n0 zeroState pre)) :
    ∀ d, k + d ≤ M → ∃ (os : List ℕ) (cells : List E) (O : ℕ), os.length = G * d ∧
      MonoWalk O0 os O ∧ MonoAt rd entries mark os cells ∧
      (∀ x ∈ cells, x.limb 2 = 0) ∧ RecOk rd (monoRecAt chain (k + d)) entries O ∧
      RecState rd (monoRecAt chain (k + d)) (absorbChunks (n0 + nb * d) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n0 + nb * d) ∧
      ∀ d' ≤ d, ∃ O' ≤ O, RecOk rd (monoRecAt chain (k + d')) entries O' := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨[], [], O0, rfl, monoWalk_nil O0, monoAt_nil rd _ _, by simp, hr0,
      by simpa using ht0,
      by simpa using hpre0, fun d' hd' => ⟨O0, le_rfl, ?_⟩⟩
    obtain rfl : d' = 0 := by omega
    exact hr0
  | succ d ih =>
    intro hd
    obtain ⟨os, cells, O, hlen, hw, hat, htp, hr, ht, hpl, hall⟩ := ih (by omega)
    obtain ⟨os2, c2, O', hlen2, hw2, hat2, htp2, hr2, ht2, hpl2⟩ :=
      frame_step hm hB hnb hcS hpl (hstep (k + d) (by omega) (by omega)) hr ht
    have hn : n0 + nb * (d + 1) = n0 + nb * d + nb := by ring
    refine ⟨os ++ os2, cells ++ c2, O', by rw [List.length_append, hlen, hlen2]; ring,
      monoWalk_append hw hw2, monoAt_append hat hat2,
      List.forall_mem_append.mpr ⟨htp, htp2⟩, hr2, ?_, ?_,
      fun d' hd' => ?_⟩
    · rw [cellsBytes_append, ← List.append_assoc, hn]; exact ht2
    · rw [cellsBytes_append, ← List.append_assoc, hn]; exact hpl2
    · rcases Nat.lt_or_ge d' (d + 1) with h | h
      · obtain ⟨O'', hO'', hr''⟩ := hall d' (by omega)
        exact ⟨O'', le_trans hO'' hw2.le, hr''⟩
      · obtain rfl : d' = d + 1 := by omega
        exact ⟨O', le_rfl, hr2⟩

/-! ## The last claims -/

/-- **`child_claim_list_mono_last__L{k}`** from a record holding the walk's slot at `O` and the
state after `pre`: `k` claims walking from `O` to `O'`, their digest after `pre`, and the walk's end
`entries · g^O' = q · ent` for a `q` range checked against `limit^SLOT_CELLS`. -/
theorem monoLast_walk (hm : MemOk rd) {k : ℕ} (hk : k < 17)
    {rec ent mark limit d0 d1 entries : E} {O n : ℕ} {pre : List UInt8}
    (h : MonoLastM k rd [rec, ent, mark, limit] [d0, d1]) (hr : RecOk rd rec entries O)
    (hpre : pre.length = rate * n) (ht : RecState rd rec (absorbChunks n zeroState pre)) :
    ∃ (os : List ℕ) (cells : List E) (O' : ℕ), os.length = k ∧ MonoWalk O os O' ∧
      MonoAt rd entries mark os cells ∧ (∀ x ∈ cells, x.limb 2 = 0) ∧
      [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells)) ∧
      ∃ q, entries * gen ^ O' = q * ent ∧ RangeChecked rd q (limit ^ slotCells) := by
  obtain ⟨init, hst, slot0, hc, h⟩ := h
  have h0 := ht.initR hst
  have hs0 := loadHolds_unique hc hr
  split at h
  · rename_i hk0
    obtain ⟨hch, q, hq, hrc⟩ := h
    refine ⟨[], [], O, by simp [hk0], monoWalk_nil O, monoAt_nil rd _ _, by simp, ?_, q,
      by rw [← hs0]; exact hq, hrc⟩
    have := ChainR.digest hpre h0 (cells := []) (len := 0) le_rfl
      (getD_cellsBytes_of_le (by simp)) hch rfl
    rw [this, List.take_of_length_le (by simp [digestCells])]
    simp
  · rename_i hk0
    obtain ⟨gaps, cells, -, hl, hcl, hch, q, hq, hrc⟩ := h
    obtain ⟨os, P, hlen, hw, hsv, hat, -⟩ := monoClaims_at hm hl hcl hs0
    refine ⟨os, cells, P + slotCells * k, hlen, hw, hat, ChainR.pad_tops h0 (by rw [hl]) hch, ?_, q, ?_, hrc⟩
    · have := ChainR.digest hpre h0 (cells := cells)
        (len := 16 * (claimCells * k)) (le_of_eq (by rw [hl]))
        (getD_cellsBytes_of_le (le_of_eq (by rw [hl]))) hch rfl
      rw [this, List.take_of_length_le (by simp [digestCells]),
        show 16 * (claimCells * k) = (cellsBytes cells).length by simp [hl], List.take_length]
    · rw [← hq, hsv, slotStep_eq hk, mul_assoc, ← pow_add]

/-! ## The walk's end -/

/-- **Every claim lies inside the region of `limit`'s log slots**: the walk's end is range checked,
`entries · g^O = q · entries`, and its offsets do not wrap (`MonoWalk.end_le`). -/
theorem monoFits (hm : MemOk rd) {entries mark limit q : E} {os : List ℕ} {cells : List E}
    {O : ℕ} (hw : MonoWalk 0 os O) (hat : MonoAt rd entries mark os cells)
    (hb : entries * gen ^ O = q * entries) (hrc : RangeChecked rd q (limit ^ slotCells)) :
    ∀ j < os.length, SlotFits limit (os.getD j 0) := by
  intro j hj
  have hO : O < 2 ^ 34 := hw.end_le (entries := entries) fun o ho => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have := (hat.2 i hi).2 0 (by decide)
    rw [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ← Nat.add_zero os[i],
      ← loadHolds_mul_gen_pow] at this
    exact load_gpow hm this
  have hr0 := ne_zero_of_load hm (hat.2 0 (by omega)).1
  obtain ⟨y, t1, t2, h1, h2, h3⟩ := hrc
  obtain ⟨e, e', he, he', hx, hk⟩ := rc_sound hm ⟨h1, h2, h3⟩
  rw [hx, mul_comm (gen ^ e)] at hb
  have := gen_pow_inj (by omega) (by omega) (mul_left_cancel₀ hr0 hb)
  exact ⟨e + e', by omega, hk, by have := (hw.mem j hj).2; omega⟩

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

private theorem bigB : 16 * (claimCells * claimBig) = rate * bigBlocks := rfl
private theorem groupB : 16 * (claimCells * claimGroup) = rate * groupBlocks := rfl

/-- **`child_claim_list_mono` at its record chain `chain`**, its calls the program's: `bigs = g^a`,
`groups = g^b`, `rest = g^c`; the `CLAIM_BIG a + CLAIM_GROUP b + c` claims walked from offset `0` to
`O`, their cells from `entries`, each marked `base`; their digest;
every record `1 ≤ q ≤ a + b` at an offset at most `O`; and `entries · g^O = q · entries`, `q` range
checked against `limit`. -/
theorem monoBody_walk (hm : MemOk rd) {C : CallRel}
    (hC : ∀ f args rets, C f args rets → coreProgram.Rel rd f args rets)
    {chain e base lim b g r d0 d1 : E}
    (h : MonoBodyAt C rd chain [e, base, lim, b, g, r] [d0, d1]) :
    ∃ a bb c, a < 2 ^ 32 ∧ b = gen ^ a ∧ bb < 2 ^ 32 ∧ g = gen ^ bb ∧ c < claimGroup ∧ r = gen ^ c ∧
      ∃ (os : List ℕ) (cells : List E) (O : ℕ), os.length = claimBig * a + claimGroup * bb + c ∧
        MonoWalk 0 os O ∧ MonoAt rd e base os cells ∧
        (∀ x ∈ cells, x.limb 2 = 0) ∧ [d0, d1] = digestCells (keccak256 (cellsBytes cells)) ∧
        (∀ q, 1 ≤ q → q ≤ a + bb → ∃ O' ≤ O, RecOk rd (monoRecAt chain q) e O') ∧
        ∃ q, e * gen ^ O = q * e ∧ RangeChecked rd q (lim ^ slotCells) := by
  obtain ⟨hz, he, -, hl0, -, hl1, ⟨c, hc, hr', hcall⟩, ⟨tb, htb⟩, tg, htg⟩ := h
  obtain ⟨a, ha, rfl⟩ := load_gpow hm htb
  obtain ⟨bb, hbb, rfl⟩ := load_gpow hm htg
  -- record `0`: the zero state, the walk at slot `0`
  have hr0 : RecOk rd (monoRecAt chain 0) e 0 := by
    rw [monoRecAt_zero, RecOk, pow_zero, mul_one]; exact he
  have ht0 : RecState rd (monoRecAt chain 0) (absorbChunks 0 zeroState []) := by
    have hS : zeroRec = Digest.stateCells (absorbChunks 0 zeroState []) :=
      InitR.eq_stateCells (by simp) InitR.zeroRec
    rw [monoRecAt_zero, RecState, ← hS]
    exact hz
  have hstep1 := loop_steps (k := 0) ha (by omega) fun hne =>
    (child_claim_list_mono_loop0_iff rd 0 (gen ^ a) chain base).mp (by
      rw [pow_zero] at hne ⊢; exact hC _ _ _ (hl0 hne))
  obtain ⟨os2, c2, O2, hlen2, hw2, hat2, htp2, hr2, ht2, hp2, hall2⟩ :=
    monoFrames hm bigB (by decide) cBig_eq (pre := []) rfl hstep1 hr0 ht0 a (by omega)
  rw [Nat.zero_add] at hr2 ht2
  have hstep2 := loop_steps (k := 0) hbb (by omega) fun hne =>
    (child_claim_list_mono_loop1_iff rd 0 (gen ^ bb) (monoRecAt chain a) base).mp (by
      rw [pow_zero] at hne ⊢; exact hC _ _ _ (hl1 hne))
  rw [← monoRecAt_zero (monoRecAt chain a)] at hr2 ht2
  obtain ⟨os3, c3, O3, hlen3, hw3, hat3, htp3, hr3, ht3, hp3, hall3⟩ :=
    monoFrames hm groupB (by decide) cGroup_eq hp2 hstep2 hr2 ht2 bb (by omega)
  rw [Nat.zero_add] at hr3 ht3
  have hlast' : chain * (gen ^ a) ^ monoRec * (gen ^ bb) ^ monoRec =
      monoRecAt (monoRecAt chain a) bb := rfl
  rw [hlast'] at hcall
  have hml := (ml_iff rd c hc _ _).mp (hC _ _ _ hcall)
  obtain ⟨os4, c4, O4, hlen4, hw4, hat4, htp4, hd4, hq4⟩ :=
    monoLast_walk hm hc hml hr3 hp3 ht3
  refine ⟨a, bb, c, ha, rfl, hbb, rfl, hc, by rw [hr', gen_pow_eq_ofK], os2 ++ os3 ++ os4, c2 ++ c3 ++ c4, O4,
    ?_, monoWalk_append (monoWalk_append hw2 hw3) hw4, monoAt_append (monoAt_append hat2 hat3) hat4,
    List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨htp2, htp3⟩, htp4⟩, ?_,
    fun q h1 h2 => ?_, hq4⟩
  · rw [List.length_append, List.length_append, hlen2, hlen3, hlen4]
  · rw [hd4]; simp [cellsBytes_append]
  · rcases Nat.lt_or_ge a q with hqa | hqa
    · obtain ⟨O', hO', hr'⟩ := hall3 (q - a) (by omega)
      rw [Nat.zero_add, monoRecAt_add, show a + (q - a) = q by omega] at hr'
      exact ⟨O', le_trans hO' hw4.le, hr'⟩
    · obtain ⟨O', hO', hr'⟩ := hall2 q (by omega)
      rw [Nat.zero_add] at hr'
      exact ⟨O', le_trans hO' (le_trans hw3.le hw4.le), hr'⟩

/-- **`child_claim_list_mono`** on the core relation: its arguments, and `monoBody_walk` at some
record chain. -/
theorem child_claim_list_mono_walk {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «child_claim_list_mono» args rets) :
    ∃ entries base limit bigs groups rest d0 d1 chain,
      args = [entries, base, limit, bigs, groups, rest] ∧ rets = [d0, d1] ∧
      MonoBodyAt (coreProgram.Rel rd) rd chain args rets := by
  obtain ⟨chain, hb⟩ := child_claim_list_mono_fwd h
  match args, rets, hb with
  | [e, base, lim, b, g, r], [d0, d1], hb => exact ⟨e, base, lim, b, g, r, d0, d1, chain, rfl, rfl, hb⟩

end
end LeanVM.Guest.B1.Digest
