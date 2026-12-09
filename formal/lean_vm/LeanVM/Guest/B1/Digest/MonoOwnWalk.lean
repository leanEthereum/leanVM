/-
  LeanVM.Guest.B1.Digest.MonoOwnWalk

  A gap walk's frame, read off its atoms: its message is the claims past its popped gaps, and the slot and entry it
  stores are the walk's after them.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwnLoop
public import LeanVM.Guest.B1.Digest.MonoLastTok
public import LeanVM.Guest.B1.Digest.MonoLoopPlaced
import Mathlib.Tactic.Ring

/-!
# A gap walk's frame

`G` claims of a gap walk from the slot after claim `S - 1`'s (`mStart o S`), its atoms popping claims
`S ..< S + G`'s gaps (`gapPops`):

* `gap_vals`: a chain whose message cell `i` is loaded at offset `i` of the entry pointer after claim `i / 2`'s gap
  (`gapPtr`) hashes the claims' cells (`cellsOf`);
* `covPtr`: the coverage slot after `j` gaps; `covPtr_sound`;
* `RecWalk`: record `q` of a chain at `g^c` holds the walk's slot and entry before claim `S`;
* `walk_next`: the slot and entry a frame stores, after its `G` gaps, are the walk's before claim `S + G`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rdm : Reader}

/-- **A gap walk's message is the claims' cells**: claims `S ..< S + k`, the entry pointer `p` at the slot after
claim `S - 1`'s. -/
theorem gap_vals {s : ChainSpec} {as : List Atom} {p : V} {k : ℕ} (hlen : s.msg.length = claimCells * k)
    (hall : ∀ i < claimCells * k, msgCellAt as i (s.msg.getD i none)
      (gapPtr as (as.flatMap atomWit) p (i / claimCells + 1)) = true)
    {σ : Val} (hat : ∀ a ∈ as, a.Holds rdm σ) {eP L N S : ℕ} {o : ℕ → ℕ}
    (he : σ p = gen ^ (eP + claimCells * mStart o S))
    (hpops : (as.flatMap atomWit).map (fun q => (q.1, q.2.words rdm σ)) = gapPops o S k)
    (hinc : ∀ i < k, mStart o (S + i) ≤ o (S + i)) {rg : ℕ} {cells : List E} {mks : ℕ → E}
    (hmem : ChildMem rdm rg eP L N o cells mks) (hSk : S + k ≤ N) :
    s.vals σ = cellsOf cells S k := by
  have hc2 : claimCells = 2 := rfl
  refine List.ext_getElem (by simp [ChainSpec.vals, hlen, cellsOf]) fun i h1 h2 => ?_
  have hi : i < claimCells * k := by simpa [cellsOf] using h2
  have hj : i / claimCells < k := by rw [hc2] at hi ⊢; omega
  obtain ⟨v, a, hv, ha, hc⟩ := msgCellAt_sound (hall i hi)
  have hld := loadedAt_sound hc hat
  rw [gapPtr_sound hat hpops (i / claimCells + 1) (by omega) a ha, he, loadHolds_mul_gen_pow, pow_add,
    loadHolds_mul_gen_pow] at hld
  have hlt : i < s.msg.length := by rw [hlen]; exact hi
  have hm : s.msg[i] = some v := by
    rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  simp only [ChainSpec.vals, List.getElem_map, hm, srcVal, cellsOf, List.getElem_range]
  obtain ⟨-, -, hcell⟩ := hmem (S + i / claimCells) (by omega)
  have hc' := hcell (i % claimCells) (Nat.mod_lt _ (by decide))
  have hslot := slot_gapSum (o := o) (S := S) (i / claimCells) fun i' hi' => hinc i' (by omega)
  have e1 : claimCells * mStart o S + (2 * gapSum o S (i / claimCells + 1) + i) =
      claimCells * o (S + i / claimCells) + i % claimCells := by
    have := Nat.div_add_mod i claimCells
    rw [← hslot, hc2] at *
    omega
  have e2 : claimCells * (S + i / claimCells) + i % claimCells = claimCells * S + i := by
    have := Nat.div_add_mod i claimCells
    rw [Nat.mul_add]; omega
  rw [e1] at hld
  rw [e2] at hc'
  exact loadHolds_eq hld hc'

/-- **The coverage slot after `j` gaps** from `p`: each gap's hint `h` moves it by `h`. -/
def covPtr (as : List Atom) (ws : List (String × Dest)) (p : V) : ℕ → Option V
  | 0 => some p
  | j + 1 => match covPtr as ws p j, witVar ws j with
    | some q, some h => mulBy as q h
    | _, _ => none

theorem covPtr_sound {as : List Atom} {ws : List (String × Dest)} {p : V} {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rdm σ) {o : ℕ → ℕ} {S k : ℕ}
    (hpops : ws.map (fun q => (q.1, q.2.words rdm σ)) = gapPops o S k) :
    ∀ j ≤ k, ∀ q, covPtr as ws p j = some q → σ q = σ p * gen ^ gapSum o S j
  | 0, _, q, h => by
    simp only [covPtr, Option.some.injEq] at h
    subst h
    simp [gapSum]
  | j + 1, hj, q, h => by
    simp only [covPtr] at h
    split at h
    · rename_i q' hh hq hw
      obtain ⟨s, hws⟩ := witVar_sound hw
      have hpj := congrArg (·[j]?) hpops
      simp only [List.getElem?_map, hws, Option.map_some, gapPops, List.getElem?_range (by omega : j < k),
        Option.some.injEq, Prod.mk.injEq, Dest.words, List.map_cons, List.map_nil, List.cons.injEq,
        and_true] at hpj
      rw [mulBy_sound h hat, covPtr_sound hat hpops j (by omega) q' hq, hpj.2, gapSum, mul_assoc, ← pow_add]
    · exact absurd h (by simp)

/-- **Record `q` of a chain at `g^c` holds the walk's slot and entry before claim `S`.** -/
def RecWalk (rd : Reader) (c rg eP : ℕ) (o : ℕ → ℕ) (q S : ℕ) : Prop :=
  LoadHolds rd (gen ^ (c + monoRec * q)) keccakState (gen ^ (rg + mStart o S)) ∧
    LoadHolds rd (gen ^ (c + monoRec * q)) (keccakState + 1) (gen ^ (eP + claimCells * mStart o S))

theorem recWalk_shift {rd : Reader} {c rg eP a q S : ℕ} {o : ℕ → ℕ} :
    RecWalk rd (c + monoRec * a) rg eP o q S ↔ RecWalk rd c rg eP o (a + q) S := by
  unfold RecWalk
  rw [show c + monoRec * a + monoRec * q = c + monoRec * (a + q) by ring]

/-- The slot after claims `S ..< S + G`, `0 < G`. -/
theorem mStart_gapSum {o : ℕ → ℕ} {S G : ℕ} (hG : 0 < G) (hinc : ∀ i < G, mStart o (S + i) ≤ o (S + i)) :
    mStart o S + gapSum o S G + G = mStart o (S + G) := by
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  have h := slot_gapSum (o := o) (S := S) G' fun i hi => hinc i (by omega)
  rw [show S + (G' + 1) = S + G' + 1 by omega, mStart_succ]
  omega

/-- **A frame's stored slot and entry**: from the walk's before claim `S`, after the `G` popped gaps and the step
constants `g^G`, `g^(2 G)`, the walk's before claim `S + G`. -/
theorem walk_next {as : List Atom} {cp ep kc ke cq eq cv ev : V} {G : ℕ} {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rdm σ) {o : ℕ → ℕ} {S rg eP : ℕ} (hG : 0 < G)
    (hpops : (as.flatMap atomWit).map (fun q => (q.1, q.2.words rdm σ)) = gapPops o S G)
    (hinc : ∀ i < G, mStart o (S + i) ≤ o (S + i))
    (hc0 : σ cp = gen ^ (rg + mStart o S)) (he0 : σ ep = gen ^ (eP + claimCells * mStart o S))
    (hcq : covPtr as (as.flatMap atomWit) cp G = some cq) (heq : gapPtr as (as.flatMap atomWit) ep G = some eq)
    (hcv : mulBy as cq kc = some cv) (hev : mulBy as eq ke = some ev) (hkc : σ kc = gen ^ G)
    (hke : σ ke = gen ^ (claimCells * G)) :
    σ cv = gen ^ (rg + mStart o (S + G)) ∧ σ ev = gen ^ (eP + claimCells * mStart o (S + G)) := by
  have hm := mStart_gapSum hG hinc
  constructor
  · rw [mulBy_sound hcv hat, covPtr_sound hat hpops G le_rfl cq hcq, hc0, hkc, ← pow_add, ← pow_add, ← hm]
    congr 1; ring
  · rw [mulBy_sound hev hat, gapPtr_sound hat hpops G le_rfl eq heq, he0, hke, ← pow_add, ← pow_add, ← hm]
    congr 1; simp only [claimCells]; ring

/-- **A list of pops of claims' gaps, split at `A`.** -/
theorem gapPops_split {o : ℕ → ℕ} {S A B : ℕ} {xs ys : List Pop} (h : xs ++ ys = gapPops o S (A + B))
    (hx : xs.length = A) : xs = gapPops o S A ∧ ys = gapPops o (S + A) B := by
  rw [← gapPops_append] at h
  exact List.append_inj h (by rw [hx]; simp [gapPops])

theorem cellsOf_takeM {cells : List E} {S G : ℕ} (hl : claimCells * (S + G) ≤ cells.length) :
    cellsOf cells S G = (cells.drop (claimCells * S)).take (claimCells * G) := by
  refine List.ext_getElem (by simp [cellsOf]; rw [Nat.mul_add] at hl; omega) fun i h1 h2 => ?_
  simp only [cellsOf, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cellsOf] at h1; rw [Nat.mul_add] at hl; omega)]
  rfl

end

end LeanVM.Guest.B1.Digest
