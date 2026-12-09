/-
  LeanVM.Guest.B1.Whir.CTail

  The closing rounds honestly: each `opening_tail_round` call at its exact arguments,
  its challenge stored in `tail_challenges`, the unused entries zeroed.
-/

module

import LeanVM.Guest.B1.Whir.CLvCommit
public import LeanVM.Guest.B1.Whir.TailRun
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.CLvMsg
import LeanVM.Guest.B1.Whir.CAtoms
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The closing rounds, honestly

* `tailRets S cur cl p`: what `opening_tail_round` returns from the state `S` on the cursor, the
  claim and the words `p` (its meaning's formula, the token any word); `tailState S p` the state.
* `TailC C rd tch tabs j pairs S tok cl cur`: the rounds' calls at their exact arguments and
  returns, each challenge stored at `tch·g^j`.
* `osTailRound_complete`, `osTailRounds_completeA`: the rounds as blocks at fixed values, the
  claim after them `tailRun`'s, the token `tailTok`.
* `osTail_complete`: `tail_challenges` allocated at a given pointer, the rounds, the unused
  entries zeroed.
* `tailCV`: the rounds' calls' values.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- `opening_tail_round`'s returns from the state `S`: a token (any word: zero), the cursor two
words on, the folded claim, the challenge. -/
def tailRets (S : KeccakState) (cur cl : E) (p : E × E) : List E :=
  let s := (⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve
  [0, cur * gen ^ 2, p.1 + s.squeeze.1 * (cl + (1 + s.squeeze.1) * p.2), s.squeeze.1]

theorem tailRets_length (S : KeccakState) (cur cl : E) (p : E × E) : (tailRets S cur cl p).length = 4 :=
  rfl

/-- The state after a closing round. -/
def tailState (S : KeccakState) (p : E × E) : KeccakState :=
  ((⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve).squeeze.2.state

/-- The closing rounds' calls at their exact arguments, each challenge stored at `tch·g^j`. -/
def TailC (C : CallRel) (rd : K → Option E) (tch tabs : E) :
    ℕ → List (E × E) → KeccakState → E → E → E → Prop
  | _, [], _, _, _, _ => True
  | j, p :: rest, S, tok, cl, cur =>
    C fn_idx% «opening_tail_round» [tok, cur, cl, tabs] (tailRets S cur cl p) ∧
      LoadHolds rd tch j ((tailRets S cur cl p).getD 3 0) ∧
      TailC C rd tch tabs (j + 1) rest (tailState S p) 0 ((tailRets S cur cl p).getD 2 0) (cur * gen ^ 2)

/-- **The closing rounds' calls' values**: each `opening_tail_round`'s arguments and returns. -/
def tailCV (tabs : E) : List (E × E) → KeccakState → E → E → E → List (List E)
  | [], _, _, _, _ => []
  | p :: rest, S, tok, cl, cur => ([tok, cur, cl, tabs] ++ tailRets S cur cl p) ::
    tailCV tabs rest (tailState S p) 0 ((tailRets S cur cl p).getD 2 0) (cur * gen ^ 2)

/-- The state after a closing round: its static facts. -/
theorem osTailRound_sf (tch j : ℕ) (st : OsSt) (hsf : st.Sf c) : (osTailRound tch j st).2.Sf c := by
  have k1 : st.k ≤ (osCurS st).2.2.k := osCurS_k st
  have ek : (osTailRound tch j st).2.k = (osCurS st).2.2.k + 4 := rfl
  refine ⟨⟨?_, ?_, ?_, fun m hm ↦ ?_⟩, by show 0 < u128Bound; unfold u128Bound; positivity, ?_⟩
  · show (osCurS st).2.2.k < (osCurS st).2.2.k + 4; omega
  · show (osCurS st).2.2.k + 1 < (osCurS st).2.2.k + 4; omega
  · show (osCurS st).2.2.k + 2 < (osCurS st).2.2.k + 4; omega
  · obtain ⟨a, b, d⟩ := hsf.below.mats m hm; rw [ek]; exact ⟨by omega, by omega, by omega⟩
  · rw [ek]; have := hsf.k; omega

theorem osTailRound_k (tch j : ℕ) (st : OsSt) : st.k ≤ (osTailRound tch j st).2.k := by
  have := osCurS_k st
  show st.k ≤ _ + 4
  omega

theorem osTailRounds_k (tch : ℕ) : ∀ (n j : ℕ) (st : OsSt), st.k ≤ (osTailRounds tch j n st).2.k
  | 0, _, _ => le_rfl
  | n + 1, j, st => le_trans (osTailRound_k tch j st) (osTailRounds_k tch n (j + 1) _)

/-- **One closing round, honestly**, from the sponge's state `S`. -/
theorem osTailRound_complete {tch j : ℕ} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (htch : tch < st.k) (S : KeccakState) (p : E × E)
    (hC : ∀ C rd, HM M H C rd → C fn_idx% «opening_tail_round»
        [σ (.n st.tok), st.cur σ, σ (.n st.claim), σ (.n osTabs)] (tailRets S (st.cur σ) (σ (.n st.claim)) p) ∧
      LoadHolds rd (σ (.n tch)) j ((tailRets S (st.cur σ) (σ (.n st.claim)) p).getD 3 0)) :
    BlkA M H σ st.k (osTailRound tch j st).2.k (osTailRound tch j st).1 (fun σ' ↦
      OsStep c σ σ' st (osTailRound tch j st).2 ∧
      σ' (.n (osTailRound tch j st).2.tok) = 0 ∧
      σ' (.n (osTailRound tch j st).2.claim) = (tailRets S (st.cur σ) (σ (.n st.claim)) p).getD 2 0 ∧
      (osTailRound tch j st).2.cur σ' = st.cur σ * gen ^ 2 ∧
      cvOf (osTailRound tch j st).1 σ' = [[σ (.n st.tok), st.cur σ, σ (.n st.claim), σ (.n osTabs)] ++
        tailRets S (st.cur σ) (σ (.n st.claim)) p]) := by
  set cu := osCurS st with hcu
  set r := cu.2.2.k with hr
  set rets := tailRets S (st.cur σ) (σ (.n st.claim)) p with hrets
  have k1 : st.k ≤ r := osCurS_k st
  have kB := hsf.kB
  have pcu : cu.2.1 < r := osMat_ptr_lt _ _ _ hsf.below.cb
  have hA := osCurS_blkA (M := M) (H := H) σ hsf.below.cb hsf.co
  have b1 := BlkA.seq k1 (show r ≤ r + 4 by omega) hA (B := [.call fn_idx% «opening_tail_round»
      ([st.tok, cu.2.1, st.claim, osTabs].map V.n) (osRun r 4)])
    (OutB := fun σ' ↦ ∀ i < 4, σ' (.n (r + i)) = rets.getD i 0) fun σ1 ha1 ho1 ↦ by
    refine call_blk rets (tailRets_length _ _ _ _) (fun i hi ↦ ?_) fun C rd hH ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · have := hsf.below.tok; omega
      · exact pcu
      · have := hsf.below.claim; omega
      · show 7 < r; omega
    · have e := ho1 C rd hH
      have hargs : [st.tok, cu.2.1, st.claim, osTabs].map (fun i ↦ σ1 (.n i)) =
          [σ (.n st.tok), st.cur σ, σ (.n st.claim), σ (.n osTabs)] := by
        simp only [List.map_cons, List.map_nil]
        rw [e, ha1 _ hsf.below.tok, ha1 _ hsf.below.claim, ha1 osTabs (by show 7 < st.k; omega)]; rfl
      rw [hargs]
      exact (hC C rd hH).1
  have b2 := BlkA.seq (show st.k ≤ r + 4 by omega) (show r + 4 ≤ r + 4 from le_rfl) b1
    (B := [osLd (r + 3) tch j]) (OutB := fun _ ↦ True) fun σ1 ha1 ho1 ↦
      stores_blk fun C rd hH σ' ha ↦ by
        obtain ⟨-, e⟩ := ho1 C rd hH
        simp only [osLd, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load]
        rw [ha _ (by omega), ha _ (by omega), e 3 (by omega), ha1 _ htch]
        exact (hC C rd hH).2
  have ek : (osTailRound tch j st).2.k = r + 4 := rfl
  rw [ek]
  refine BlkA.congr (BlkA.monoH b2.agree fun C rd hH σ' ha ⟨⟨⟨ecu, e0⟩, _⟩, hag⟩ ↦ ?_) (by
    simp only [osTailRound, List.append_assoc, List.cons_append, List.nil_append]; rfl)
  have hok' := hok C rd hH
  have hsf' := osTailRound_sf tch j st hsf
  refine ⟨⟨⟨hsf', matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ hag i hi, (hok'.agree hag).pad⟩,
    by omega, hag⟩, ?_, ?_, ?_, ?_⟩
  · show σ' (.n (r + 0)) = 0; rw [e0 0 (by omega)]; rfl
  · show σ' (.n (r + 2)) = _; exact e0 2 (by omega)
  · show σ' (.n (r + 1)) * gen ^ 0 = _
    rw [e0 1 (by omega)]
    simp [hrets, tailRets, OsSt.cur]
  · show cvOf (cu.1 ++ _) σ' = _
    rw [cvOf_append, cvOf_of_calls (osCurS_calls st)]
    show [] ++ [([V.n st.tok, V.n cu.2.1, V.n st.claim, V.n osTabs] ++ osRun r 4).map σ'] = _
    rw [List.map_append, osRun_vals (tailRets_length _ _ _ _) e0]
    simp only [List.map_cons, List.map_nil, List.nil_append]
    rw [ecu, ha _ hsf.below.claim, ha _ hsf.below.tok, ha osTabs (by show 7 < st.k; omega)]
    rfl

theorem tailRets_claim (S : KeccakState) (cur cl : E) (p : E × E) :
    (tailRets S cur cl p).getD 2 0 =
      p.1 + ((⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve).squeeze.1 *
        (cl + (1 + ((⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve).squeeze.1) * p.2) := rfl

/-- The token after the closing rounds: the one given without a round, zero after one. -/
def tailTok (pairs : List (E × E)) (tok : E) : E := if pairs = [] then tok else 0

/-- **The closing rounds, honestly**, from the sponge's state `S`: the claim after them
`tailRun`'s. -/
theorem osTailRounds_completeA {tch : ℕ} : ∀ (pairs : List (E × E)) (j : ℕ) (st : OsSt) (σ : Val)
    (S : KeccakState), st.Sf c → (∀ C rd, HM M H C rd → st.Ok c σ) → tch < st.k →
    (∀ C rd, HM M H C rd → TailC C rd (σ (.n tch)) (σ (.n osTabs)) j pairs S (σ (.n st.tok))
      (σ (.n st.claim)) (st.cur σ)) →
    BlkA M H σ st.k (osTailRounds tch j pairs.length st).2.k (osTailRounds tch j pairs.length st).1
      (fun σ' ↦ OsStep c σ σ' st (osTailRounds tch j pairs.length st).2 ∧
        σ' (.n (osTailRounds tch j pairs.length st).2.tok) = tailTok pairs (σ (.n st.tok)) ∧
        σ' (.n (osTailRounds tch j pairs.length st).2.claim) = (tailRun pairs S (σ (.n st.claim))).2.1 ∧
        (osTailRounds tch j pairs.length st).2.cur σ' = st.cur σ * gen ^ (2 * pairs.length) ∧
        cvOf (osTailRounds tch j pairs.length st).1 σ' =
          tailCV (σ (.n osTabs)) pairs S (σ (.n st.tok)) (σ (.n st.claim)) (st.cur σ))
  | [], j, st, σ, S, hsf, hok, _, _ => by
    refine BlkA.ofHM (fun _ ↦ 0) fun C rd hH ↦ BlkF.nil fun σ' ha ↦ ?_
    obtain ⟨et, ecl, ec⟩ := OsSt.agree hsf.below ha
    exact ⟨⟨(hok C rd hH).agree ha, le_rfl, ha⟩, et, ecl,
      show st.cur σ' = st.cur σ * gen ^ (2 * 0) by rw [ec]; simp, rfl⟩
  | p :: rest, j, st, σ, S, hsf, hok, htch, hT => by
    set st1 := (osTailRound tch j st).2 with hst1
    set rets := tailRets S (st.cur σ) (σ (.n st.claim)) p with hrets
    have hA := osTailRound_complete (M := M) (H := H) (tch := tch) (j := j) σ hsf hok htch S p fun C rd hH ↦
      ⟨(hT C rd hH).1, (hT C rd hH).2.1⟩
    have hk1 : st.k ≤ st1.k := osTailRound_k tch j st
    have hk2 : st1.k ≤ (osTailRounds tch (j + 1) rest.length st1).2.k :=
      osTailRounds_k tch rest.length (j + 1) st1
    have kB := hsf.kB
    have e : osTailRounds tch j (p :: rest).length st =
        ((osTailRound tch j st).1 ++ (osTailRounds tch (j + 1) rest.length st1).1,
          (osTailRounds tch (j + 1) rest.length st1).2) := rfl
    rw [e]
    refine BlkA.mono (BlkA.seq hk1 hk2 hA (OutB := fun σ' ↦
      OsStep c σ σ' st (osTailRounds tch (j + 1) rest.length st1).2 ∧
      σ' (.n (osTailRounds tch (j + 1) rest.length st1).2.tok) = tailTok (p :: rest) (σ (.n st.tok)) ∧
      σ' (.n (osTailRounds tch (j + 1) rest.length st1).2.claim) =
        (tailRun (p :: rest) S (σ (.n st.claim))).2.1 ∧
      (osTailRounds tch (j + 1) rest.length st1).2.cur σ' = st.cur σ * gen ^ (2 * (p :: rest).length) ∧
      cvOf (osTailRounds tch (j + 1) rest.length st1).1 σ' =
        tailCV (σ (.n osTabs)) rest (tailState S p) 0 (rets.getD 2 0) (st.cur σ * gen ^ 2))
      fun σ1 ha1 ho1 ↦ ?_) fun σ' hh ↦ ?_
    · have hsf1 : st1.Sf c := osTailRound_sf tch j st hsf
      have hih := osTailRounds_completeA rest (j + 1) st1 σ1 (tailState S p) hsf1
        (fun C rd hH ↦ (ho1 C rd hH).1.ok) (lt_of_lt_of_le htch hk1) fun C rd hH ↦ by
          obtain ⟨_, etk, ecl, ecur, _⟩ := ho1 C rd hH
          rw [etk, ecl, ecur, ha1 _ htch, ha1 osTabs (by show 7 < st.k; omega)]
          exact (hT C rd hH).2.2
      refine BlkA.monoH hih fun C rd hH σ' ha ⟨ho, etk, ecl, ecur, ecv⟩ ↦ ?_
      obtain ⟨st1o, etk1, ecl1, ecur1, -⟩ := ho1 C rd hH
      rw [ecl1, tailRets_claim] at ecl
      rw [etk1] at etk
      rw [etk1, ecl1, ecur1, ha1 osTabs (by show 7 < st.k; omega)] at ecv
      refine ⟨⟨ho.ok, le_trans hk1 ho.le, fun i hi ↦ (ho.agree i (by omega)).trans
        (st1o.agree i hi)⟩, ?_, ?_, ?_, ecv⟩
      · rw [etk]; cases rest <;> rfl
      · rw [ecl]; rfl
      · rw [ecur, ecur1, mul_assoc, ← pow_add]
        congr 2
        simp only [List.length_cons]
        ring
    · obtain ⟨⟨-, -, -, -, cv1⟩, ho, etk, ecl, ecur, ecv⟩ := hh
      refine ⟨ho, etk, ecl, ecur, ?_⟩
      show cvOf ((osTailRound tch j st).1 ++ _) σ' = _
      rw [cvOf_append, cv1, ecv]
      rfl

theorem osTailRounds_sf (tch : ℕ) : ∀ (n j : ℕ) (st : OsSt), st.Sf c → (osTailRounds tch j n st).2.Sf c
  | 0, _, _, h => h
  | n + 1, j, st, h => osTailRounds_sf tch n (j + 1) _ (osTailRound_sf tch j st h)

/-- The zeroed entries' values. -/
def tailZeros (m : ℕ) : List E := List.replicate m (word 0 0)

/-- **The closing rounds into `tail_challenges`, honestly**, from the sponge's state `S`: the
buffer allocated at `pT`, the rounds, the unused entries zeroed. -/
theorem osTail_complete {c : OsCfg} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (pT : E) (S : KeccakState) (pairs : List (E × E))
    (hlen : pairs.length = c.yrLog)
    (hT : ∀ C rd, HM M H C rd → TailC C rd pT (σ (.n osTabs)) 0 pairs S (σ (.n st.tok))
      (σ (.n st.claim)) (st.cur σ))
    (hz : ∀ C rd, HM M H C rd → ∀ i < yrLogCap - c.yrLog, LoadHolds rd pT (c.yrLog + i) 0) :
    BlkA M H σ st.k (osTail c st).2.1.k (osTail c st).1 (fun σ' ↦
      OsStep c σ σ' st (osTail c st).2.1 ∧ (osTail c st).2.2 = st.k + 1 ∧
      σ' (.n st.k) = gw yrLogCap ∧ σ' (.n (st.k + 1)) = pT ∧
      σ' (.n (osTail c st).2.1.tok) = tailTok pairs (σ (.n st.tok)) ∧
      σ' (.n (osTail c st).2.1.claim) = (tailRun pairs S (σ (.n st.claim))).2.1 ∧
      (osTail c st).2.1.cur σ' = st.cur σ * gen ^ (2 * c.yrLog) ∧
      cvOf (osTail c st).1 σ' = tailCV (σ (.n osTabs)) pairs S (σ (.n st.tok)) (σ (.n st.claim)) (st.cur σ)) := by
  set k := st.k with hk
  set s0 : OsSt := { st with k := k + 2 } with hs0
  set f := osTailRounds (k + 1) 0 c.yrLog s0 with hf
  set j := f.2.k with hj
  set m := yrLogCap - c.yrLog with hm
  have kB := hsf.kB
  have hsf0 : s0.Sf c := ⟨⟨by have := hsf.below.tok; show st.tok < k + 2; omega,
    by have := hsf.below.cb; show st.cb < k + 2; omega, by have := hsf.below.claim; show st.claim < k + 2; omega,
    fun x hx ↦ by
      obtain ⟨a, b, d⟩ := hsf.below.mats x hx
      exact ⟨show x.out < k + 2 by omega, show x.src < k + 2 by omega, show x.base < k + 2 by omega⟩⟩,
    hsf.co, by have := hsf.k; show osZ c + 2 ≤ k + 2; omega⟩
  have kj : k + 2 ≤ j := osTailRounds_k (k + 1) c.yrLog 0 s0
  -- the buffer and the rounds
  have b1 := BlkA.seq (M := M) (H := H) (show k ≤ k + 2 by omega) kj (heap_blk σ yrLogCap k pT)
    (B := f.1) (OutB := fun σ' ↦ f.2.Ok c σ' ∧
      σ' (.n f.2.tok) = tailTok pairs (σ (.n st.tok)) ∧
      σ' (.n f.2.claim) = (tailRun pairs S (σ (.n st.claim))).2.1 ∧
      f.2.cur σ' = st.cur σ * gen ^ (2 * c.yrLog) ∧
      cvOf f.1 σ' = tailCV (σ (.n osTabs)) pairs S (σ (.n st.tok)) (σ (.n st.claim)) (st.cur σ))
    fun σ1 ha1 ho1 ↦ by
    obtain ⟨etk, ecl, ec⟩ := OsSt.agree hsf.below ha1
    have hok0 : ∀ C rd, HM M H C rd → s0.Ok c σ1 := fun C rd hH ↦ by
      have h := (hok C rd hH).agree ha1
      exact ⟨hsf0, h.mats, h.pad⟩
    have hT0 : ∀ C rd, HM M H C rd → TailC C rd (σ1 (.n (k + 1))) (σ1 (.n osTabs)) 0 pairs S
        (σ1 (.n s0.tok)) (σ1 (.n s0.claim)) (s0.cur σ1) := fun C rd hH ↦ by
      obtain ⟨-, e1⟩ := ho1 C rd hH
      rw [e1, show σ1 (.n s0.tok) = σ (.n st.tok) from etk, show s0.cur σ1 = st.cur σ from ec,
        show σ1 (.n s0.claim) = σ (.n st.claim) from ecl, ha1 osTabs (by show 7 < k; omega)]
      exact hT C rd hH
    have h := osTailRounds_completeA (M := M) (H := H) (tch := k + 1) pairs 0 s0 σ1 S hsf0 hok0
      (show k + 1 < k + 2 by omega) hT0
    rw [hlen] at h
    refine h.monoH fun C rd hH σ' _ ⟨ho, etk', ecl', ecur', ecv'⟩ ↦ ?_
    rw [show σ1 (.n s0.tok) = σ (.n st.tok) from etk] at etk'
    rw [show σ1 (.n s0.claim) = σ (.n st.claim) from ecl] at ecl'
    rw [show σ1 (.n s0.tok) = σ (.n st.tok) from etk, show σ1 (.n s0.claim) = σ (.n st.claim) from ecl,
      show s0.cur σ1 = st.cur σ from ec, ha1 osTabs (by show 7 < k; omega)] at ecv'
    exact ⟨ho.ok, etk', ecl', by rw [ecur', show s0.cur σ1 = st.cur σ from ec], ecv'⟩
  -- the unused entries
  have b2 := BlkA.seq (M := M) (H := H) (show k ≤ j by omega) (show j ≤ j + m by omega) b1
    (B := ((List.range m).map fun i ↦ [osCst (j + i) (word 0 0), osLd (j + i) (k + 1) (c.yrLog + i)]).flatten)
    (OutB := fun _ ↦ True) fun σ1 ha1 ho1 ↦ by
    refine BlkA.ofHM (lstF j (tailZeros m)) (fun C rd hH σ' ha hr ↦ ⟨?_, trivial⟩) (noWin_flatten_map fun _ ↦ rfl)
    obtain ⟨⟨-, e1⟩, -⟩ := ho1 C rd hH
    have ep : σ' (.n (k + 1)) = pT := by rw [ha _ (by omega), e1]
    rw [allOk_flatten]
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    have v : σ' (.n (j + i)) = word 0 0 := by
      rw [lstF_at hr (by simp [tailZeros]) i (by simp [tailZeros]; omega)]
      simp [tailZeros, List.getD_eq_getElem?_getD, hi]
    simp only [osCst, osLd, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, holds_load, v,
      ep, word_zero]
    exact ⟨trivial, hz C rd hH i hi⟩
  have hsfj : f.2.Sf c := osTailRounds_sf (k + 1) c.yrLog 0 s0 hsf0
  have ek : (osTail c st).2.1.k = j + m := rfl
  rw [ek]
  refine BlkA.congr (BlkA.monoH b2.agree fun C rd hH σ' ha ⟨⟨⟨⟨e0, e1⟩, hO, etk, ecl, ecur, ecv⟩, _⟩, hag⟩ ↦ ?_)
    rfl
  refine ⟨⟨⟨⟨⟨by have := hsfj.below.tok; show f.2.tok < j + m; omega,
      by have := hsfj.below.cb; show f.2.cb < j + m; omega,
      by have := hsfj.below.claim; show f.2.claim < j + m; omega,
      fun m' hm' ↦ by obtain ⟨a, b, d⟩ := hsfj.below.mats m' hm'; exact ⟨by omega, by omega, by omega⟩⟩,
      hsfj.co, by have := hsfj.k; show osZ c + 2 ≤ j + m; omega⟩, hO.mats, hO.pad⟩, by omega, hag⟩,
    rfl, e0, e1, etk, ecl, ecur, ?_⟩
  show cvOf (osHeap yrLogCap k ++ f.1 ++ _) σ' = _
  rw [cvOf_append, cvOf_append, cvOf_of_calls (osHeap_calls _ _), ecv, cvOf_of_calls (calls_flatten _ fun a ha ↦ by
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl)]
  simp

end
end LeanVM.Guest.B1.Whir
