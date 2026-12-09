/-
  LeanVM.Guest.B1.VerifySub.Ctab

  `verify_sub`'s ring map: its grind and sixteen challenges, and their Frobenius coefficients
  `c_table`.
-/

module

import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.VerifySub.Bus
import LeanVM.Guest.B1.KeccakGkr.Lib
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The ring map's challenges and `c_table`

* `vsMapsT_holds`: on a table's reader, the ring grind's nonce absorbed on the sponge
  `verify_keccak` leaves (a full queue, its token naming its permutation), the inlined
  `grind_check` on the permutation's second cell, the ground challenge and fifteen squeezes,
  stored in `map_challenges`: from that sponge, `ringSwitch` reads the nonce and returns the target
  and weight of these sixteen challenges.
* `vsCtabT_holds`: `c_table[8p + b] = f_p · g_b^(2^(8p))`, by eight squarings per block, is
  `ringCoefficients f g`; then the call of `ring_switch_target`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## The ring map's challenges -/

theorem loads_map {p : ℕ} (f : ℕ → ℕ) : ∀ (l : List ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ (l.map fun i ↦ vsLd (f i) p i) nx kret →
      (∀ i ∈ l, LoadHolds rd (σ (.n p)) i (σ (.n (f i)))) ∧ nx
  | [], _, h => ⟨fun _ h ↦ absurd h (by simp), h⟩
  | i :: l, _, h => by
    obtain ⟨li, h⟩ := h
    obtain ⟨hl, hn⟩ := loads_map f l h
    exact ⟨fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact li
      · exact hl x hx, hn⟩

/-- The block of the ring map's squeeze `i`: the permutation, its challenge copied. -/
def vsMapSqz (i : ℕ) : List Stmt :=
  [permA vsZeroMsgs (.n (vsChTok i)) (vsRun (467 + 4 * i) 3), vsCopy (470 + 4 * i) (467 + 4 * i)]

/-- **The fifteen squeezes**: after `n` of them, a run of squeezes from the token `411` to the
token `vsChTok n`, squeeze `i` the challenge `i + 1`. -/
theorem maps_loop (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0) : ∀ (n : ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ ((List.range n).flatMap vsMapSqz) nx kret →
      SqueezesR rd n (σ (.n 411)) ((List.range n).map fun i ↦ σ (.n (vsCh (i + 1))))
        (σ (.n (vsChTok n))) ∧ nx := by
  intro n
  induction n with
  | zero => exact fun h ↦ ⟨⟨rfl, rfl⟩, h⟩
  | succ n ih =>
    intro nx h
    rw [List.range_succ, List.flatMap_append, holdsList_append] at h
    obtain ⟨hs, h'⟩ := ih h
    rw [List.flatMap_singleton, vsMapSqz, holds_cons1] at h'
    obtain ⟨hp, h''⟩ := (holds_permA (by rfl) _ _).1 h'
    obtain ⟨hc, hn⟩ := holds_atom1.1 h''
    rw [vsZeroMsgs_map h8 h9] at hp
    have ht : vsChTok (n + 1) = 467 + 4 * n + 2 := by
      simp only [vsChTok, Nat.add_one_ne_zero, ↓reduceIte]; omega
    refine ⟨?_, hn⟩
    rw [List.range_succ, List.map_append, ht]
    have hc' : σ (.n (vsCh (n + 1))) = σ (.n (467 + 4 * n)) := by
      rw [show vsCh (n + 1) = 470 + 4 * n by simp only [vsCh]; omega]
      exact hc
    simp only [List.map_cons, List.map_nil, hc']
    exact SqueezesR.snoc hs hp

/-- The sixteen challenges, from the sponge's ground challenge. -/
theorem runsFromG_sample16 (S : KeccakState) (c : E) :
    RunsFromG (VerifierProgram.sampleChallenges 16) S c [] (c :: ((⟨S, []⟩ : Fs).squeezeN 15).1)
      ((⟨S, []⟩ : Fs).squeezeN 15).2 :=
  runsFromG_sampleN_succ 15 S c

/-- **The ring map's challenges**, on a table's reader: from the token `404` naming the
permutation of the sponge `s` `verify_keccak` leaves (a full queue), the nonce at the cursor `405`,
`ringSwitch` returns the target and weight of the sixteen challenges stored at `map_challenges`
(`527`), and the token `525` names the state it leaves. -/
theorem vsMapsT_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {κ : ℕ} (hκ : κ ≤ 32)
    (hκw : winTabBits ≤ κ) (L : MemoryImage κ) (hrd : rd.read = L.read)
    (hwin : ExpWinTab rd (σ (.n 4))) (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0)
    {s : Fs} (hs : s.pend.length = rateScalars) (ht : rd.TokenOf (σ (.n 404)) s.perm)
    (h : Stmt.HoldsList C rd σ vsMapsT next kret) :
    ∃ (chs : List E) (S' : KeccakState), chs.length = 16 ∧ (∀ i < 16, σ (.n (vsCh i)) = chs.getD i 0) ∧
      ReadsAt rd (σ (.n 527)) chs ∧ LoadHolds rd (σ (.n 405)) 0 (σ (.n 406)) ∧
      (∀ point sl : List E, RunsTo (ringSwitch point sl) s [σ (.n 406)]
        (ringTarget sl (chs.take ringMapWidth) (chs.drop ringMapWidth),
          fun r ↦ ringWeight point r
            (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth))) ⟨S', []⟩) ∧
      rd.TokenOf (σ (.n 525)) S' ∧ next := by
  simp only [vsMapsT, holdsList_append] at h
  obtain ⟨⟨ln, pk⟩, h⟩ := (holds_fsNonceT _ _ _ _ _).1 h
  obtain ⟨hp, h⟩ := (holds_permA (by rfl) _ _).1 h
  obtain ⟨hpow, h⟩ := gcInlineO_sound hκ hκw L hrd (by decide) (winTabs_of_expWinTab hwin) h
  obtain ⟨c466, h⟩ := holds_atom1.1 h
  obtain ⟨hsq, h⟩ := maps_loop h8 h9 15 h
  obtain ⟨-, h⟩ := h
  obtain ⟨hl, hn⟩ := loads_map vsCh (List.range 16) h
  -- the nonce's permutation
  set nn := σ (.n 406)
  have hab : s.absorb nn dsPowNonce = ⟨s.perm, [(nn, dsPowNonce)]⟩ := by simp [Fs.absorb, hs]
  have hl1 : (s.absorb nn dsPowNonce).pend.length ≤ 4 := by simp [hab]
  have hm : (permIns 1 [.n 407, .n 408] 8).map σ = permMsgs (s.absorb nn dsPowNonce).pend := by
    have e : (s.absorb nn dsPowNonce).pend = [(nn, dsPowNonce)] := by simp [hab]
    rw [e, ← tagMsgs_eq _ (by simp)]
    obtain ⟨a, b⟩ := pk
    simp only [permIns, List.take, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [a, b, h8, h9]
    rfl
  rw [hm] at hp
  have hst : (s.absorb nn dsPowNonce).state = s.perm := by simp [hab]
  obtain ⟨c409, c410, t411⟩ := hp.sound hf hrows hl1 (by rw [hst]; exact ht)
  replace c409 : σ (.n 409) = challengeOf (s.nonceState nn) := c409
  replace c410 : σ (.n 410) = powCell (s.nonceState nn) := c410
  replace t411 : rd.TokenOf (σ (.n 411)) (s.nonceState nn) := t411
  set S := s.nonceState nn
  -- the grind
  have hb : _root_.LeanVM.Parameters.Whir.batchGrindingBits ≠ 0 := by decide
  have hok : s.GrindOk _root_.LeanVM.Parameters.Whir.batchGrindingBits nn :=
    (grindOk_iff hb _).2 (by rw [← c410]; exact hpow)
  have g := runsToG_grind hb s nn (hok.resolve_left hb)
  -- the challenges
  obtain ⟨hrs, ht525, hp525⟩ := hsq.sound hf hrows t411
  set chs := (List.range 16).map fun i ↦ σ (.n (vsCh i)) with hchs
  have hchs' : challengeOf S :: ((⟨S, []⟩ : Fs).squeezeN 15).1 = chs := by
    rw [← hrs, ← c409, ← c466, hchs, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  have hend : ((⟨S, []⟩ : Fs).squeezeN 15).2 = ⟨((⟨S, []⟩ : Fs).squeezeN 15).2.state, []⟩ := by
    cases hT : ((⟨S, []⟩ : Fs).squeezeN 15).2
    rw [hT] at hp525
    simp only at hp525 ⊢
    rw [hp525]
  refine ⟨chs, _, by simp [chs], fun i hi ↦ by simp [chs, List.getD_eq_getElem?_getD, hi],
    fun k hk ↦ ?_, ln, fun point sl ↦ ?_, ht525, hn⟩
  · simp only [chs, List.length_map, List.length_range] at hk
    simpa [chs] using hl k (List.mem_range.2 hk)
  · have r := g.bindFrom (f := fun _ ↦ do
        let challenges ← VerifierProgram.sampleChallenges (2 * ringMapWidth)
        let f := challenges.take ringMapWidth
        let g := challenges.drop ringMapWidth
        let coefficients := ringCoefficients f g
        let target := ringTarget sl f g
        return (target, fun rPrime ↦ ringWeight point rPrime coefficients))
      ((runsFromG_sample16 S (challengeOf S)).bind (runsTo_ret _ _))
    refine RunsTo.of_eq r rfl rfl ?_ hend
    rw [hchs']

/-! ## `c_table` -/

/-- **Eight squarings** from the previous power `a`. -/
theorem vsSqT_holds {b s q : ℕ} {a : E} {nx : Prop}
    (ha : σ (.n (if q = 0 then vsCh (8 + b) else s + 1 + 9 * q - 2)) = a)
    (h : Stmt.HoldsList C rd σ (vsSqT b s q) nx kret) :
    σ (.n (s + 1 + 9 * q + 7)) = a ^ 2 ^ 8 ∧ nx := by
  rw [vsSqT, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
  simp only [List.map_cons, List.map_nil, vsMul] at h
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, hn⟩ := h
  have e2 : ∀ t : ℕ, t + 2 - 1 = t + 1 := fun t ↦ by omega
  simp only [Atom.Holds, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel, e2,
    OfNat.ofNat_ne_zero, one_ne_zero] at m0 m1 m2 m3 m4 m5 m6 m7
  rw [ha] at m0
  refine ⟨?_, hn⟩
  rw [m7, m6, m5, m4, m3, m2, m1, m0]
  ring

/-- The steps of block `b` from term `j`: `k` squaring runs, products and stores. -/
theorem ctab_chain {b s : ℕ} : ∀ (k j : ℕ) {nx : Prop},
    σ (.n (if j = 0 then vsCh (8 + b) else s + 1 + 9 * j - 2)) =
      σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * j) →
    Stmt.HoldsList C rd σ ((List.range' j k).flatMap fun q ↦
      vsSqT b s q ++ [vsMul (s + 1 + 9 * q + 8) (vsCh (q + 1)) (s + 1 + 9 * q + 7),
        vsLd (s + 1 + 9 * q + 8) 528 (8 * (q + 1) + b)]) nx kret →
    (∀ q, j ≤ q → q < j + k → LoadHolds rd (σ (.n 528)) (8 * (q + 1) + b)
      (σ (.n (vsCh (q + 1))) * σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * (q + 1)))) ∧ nx
  | 0, j, _, _, h => ⟨fun q h1 h2 ↦ absurd h2 (by omega), h⟩
  | k + 1, j, _, ha, h => by
    rw [List.range'_succ, List.flatMap_cons, holdsList_append, holdsList_append] at h
    obtain ⟨e7, h⟩ := vsSqT_holds ha h
    obtain ⟨m8, l8, h⟩ := h
    simp only [Atom.Holds] at m8 l8
    have ha' : σ (.n (if j + 1 = 0 then vsCh (8 + b) else s + 1 + 9 * (j + 1) - 2)) =
        σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * (j + 1)) := by
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [show s + 1 + 9 * (j + 1) - 2 = s + 1 + 9 * j + 7 by omega, e7, ← pow_mul, ← pow_add,
        show 8 * (j + 1) = 8 * j + 8 by ring]
    obtain ⟨ih, hn⟩ := ctab_chain k (j + 1) ha' h
    refine ⟨fun q h1 h2 ↦ ?_, hn⟩
    rcases Nat.eq_or_lt_of_le h1 with e | h1
    · rw [← e]
      rw [m8, e7, ← pow_mul, ← pow_add] at l8
      rw [show 8 * (j + 1) = 8 * j + 8 by ring]
      exact l8
    · exact ih q h1 (by omega)

/-- **Block `b` of `c_table`**: `c[8p + b] = f_p · g_b^(2^(8p))`. -/
theorem ctab_block {b : ℕ} {nx : Prop} (h : Stmt.HoldsList C rd σ (vsCtabBlock b) nx kret) :
    (∀ p < 8, LoadHolds rd (σ (.n 528)) (8 * p + b)
      (σ (.n (vsCh p)) * σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * p))) ∧ nx := by
  simp only [vsCtabBlock, holdsList_append] at h
  obtain ⟨m0, l0, h⟩ := h
  simp only [Atom.Holds] at m0 l0
  rw [List.range_eq_range'] at h
  obtain ⟨hc, hn⟩ := ctab_chain (b := b) (s := 529 + 64 * b) 7 0 (by simp) h
  refine ⟨fun p hp ↦ ?_, hn⟩
  rcases p with _ | q
  · rw [m0] at l0
    simpa using l0
  · exact hc q (by omega) (by omega)

theorem ctab_blocks : ∀ (l : List ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ (l.flatMap vsCtabBlock) nx kret →
      (∀ b ∈ l, ∀ p < 8, LoadHolds rd (σ (.n 528)) (8 * p + b)
        (σ (.n (vsCh p)) * σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * p))) ∧ nx
  | [], _, h => ⟨fun _ h ↦ absurd h (by simp), h⟩
  | b :: l, _, h => by
    rw [List.flatMap_cons, holdsList_append] at h
    obtain ⟨hb, h⟩ := ctab_block h
    obtain ⟨hl, hn⟩ := ctab_blocks l h
    exact ⟨fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact hl x hx, hn⟩

/-- `ringCoefficients`' fold from block `j`: block `p` is `f_p` times the row raised to
`2^(8 (j + p))`. -/
theorem ringCoefficients_foldl (g : List E) : ∀ (f acc : List E) (j : ℕ),
    (f.foldl (fun (acc : List E × List E) fP ↦ (acc.1 ++ acc.2.map (fP * ·),
        acc.2.map (frobenius8 · 1))) (acc, g.map (· ^ 2 ^ (8 * j)))).1 =
      acc ++ (List.range f.length).flatMap fun p ↦ g.map fun x ↦ f.getD p 0 * x ^ 2 ^ (8 * (j + p))
  | [], acc, j => by simp
  | fP :: f, acc, j => by
    have hg : (g.map (· ^ 2 ^ (8 * j))).map (frobenius8 · 1) = g.map (· ^ 2 ^ (8 * (j + 1))) := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp, frobenius8, ringMapWidth, ← pow_mul, ← pow_add,
        show 8 * j + 8 * 1 = 8 * (j + 1) by ring]
    have ih := ringCoefficients_foldl g f (acc ++ (g.map (· ^ 2 ^ (8 * j))).map (fP * ·)) (j + 1)
    rw [← hg] at ih
    rw [List.foldl_cons]
    refine ih.trans ?_
    rw [List.append_assoc, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    refine congrArg (acc ++ ·) (congrArg₂ (· ++ ·) ?_ ?_)
    · rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp
    · refine List.flatMap_congr fun p _ ↦ List.map_congr_left fun x _ ↦ ?_
      simp only [List.getD_cons_succ, show j + 1 + p = j + (p + 1) by omega]

/-- **`ringCoefficients` of eight `f`s**, block by block. -/
theorem ringCoefficients_eq {f g : List E} (hf : f.length = 8) :
    ringCoefficients f g =
      (List.range 8).flatMap fun p ↦ g.map fun x ↦ f.getD p 0 * x ^ 2 ^ (8 * (0 + p)) := by
  have hg0 : g.map (· ^ 2 ^ (8 * 0)) = g := by simp
  have e := ringCoefficients_foldl g f [] 0
  rw [hg0, hf, List.nil_append] at e
  exact e

theorem readsAt_flatMap8 {p : E} {F : ℕ → List E} (hF : ∀ q, (F q).length = 8) :
    ∀ n, (∀ q < n, ∀ b < 8, LoadHolds rd p (8 * q + b) ((F q).getD b 0)) →
      ReadsAt rd p ((List.range n).flatMap F)
  | 0, _ => by simp [ReadsAt]
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine readsAt_append.2 ⟨readsAt_flatMap8 hF n fun q hq ↦ h q (by omega), ?_⟩
    have hl : ((List.range n).flatMap F).length = 8 * n := by
      simp [List.length_flatMap, hF, mul_comm]
    rw [hl]
    intro b hb
    rw [loadHolds_mul_gen_pow]
    have := h n (by omega) b (by rw [hF] at hb; exact hb)
    rwa [List.getD_eq_getElem _ _ hb] at this

/-- **`c_table`**: the Frobenius coefficients of the sixteen challenges, then the
call of `ring_switch_target`. -/
theorem vsCtabT_holds {chs : List E} (hl : chs.length = 16)
    (hch : ∀ i < 16, σ (.n (vsCh i)) = chs.getD i 0)
    (h : Stmt.HoldsList C rd σ vsCtabT next kret) :
    ReadsAt rd (σ (.n 528)) (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)) ∧
      C fn_idx% «ring_switch_target» [σ (.n 391), σ (.n 527)] [σ (.n 1041)] ∧ next := by
  simp only [vsCtabT, holdsList_append] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨hb, h⟩ := ctab_blocks (List.range 8) h
  obtain ⟨hc, hn⟩ := h
  refine ⟨?_, hc, hn⟩
  have hft : (chs.take ringMapWidth).length = 8 := by simp [ringMapWidth, hl]
  rw [ringCoefficients_eq hft]
  refine readsAt_flatMap8 (fun q ↦ by simp [ringMapWidth, hl]) 8 fun p hp b hb' ↦ ?_
  have e := hb b (List.mem_range.2 hb') p hp
  rw [hch p (by omega), hch (8 + b) (by omega)] at e
  have h1 : (chs.take ringMapWidth).getD p 0 = chs.getD p 0 := by
    simp [List.getD_eq_getElem?_getD, ringMapWidth, hp]
  have h3 : (chs.drop ringMapWidth).getD b 0 = chs.getD (8 + b) 0 := by
    simp [List.getD_eq_getElem?_getD, ringMapWidth, List.getElem?_drop]
  have hb8 : b < (chs.drop ringMapWidth).length := by simp [ringMapWidth, hl]; omega
  have h4 : (chs.drop ringMapWidth)[b]'hb8 = chs.getD (8 + b) 0 := by
    rw [← List.getD_eq_getElem _ 0 hb8, h3]
  rw [List.getD_eq_getElem _ _ (by simpa using hb8), List.getElem_map]
  simp only [h1, h4, zero_add]
  exact e

end
end LeanVM.Guest.B1.VerifySub
