/-
  LeanVM.Guest.B1.Whir.CLvMsg

  A level's message honestly: the final lane by `opening_message` with its nonce, and a
  non-final level's next commitment, out-of-domain points and values and query nonce.
-/

module

public import LeanVM.Guest.B1.Whir.CBlk
public import LeanVM.Guest.B1.Whir.Commit
public import LeanVM.Guest.B1.Whir.CCalls
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Positivity

/-!
# A level's message, honestly

* `omRets S ms nonce cur n`: what `opening_message` returns from the state `S` on the words `ms`,
  the nonce and the cursor (its meaning's formula, the token any word).
* `OsStep c σ σ' st st'`: a block's state moved on: its invariants, its next free value, the
  agreement below the old one.
* `osFinalMsg_complete`: the final level's message at its values and its call's.
* `osCommit_complete`: a non-final level's message, out-of-domain points and values and query
  nonce at its values.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- `opening_message`'s returns from the state `S`: its last permutation's challenge and second
cells, a token (any word: zero), the cursor `n` words on. -/
def omRets (S : KeccakState) (ms : List E) (nonce : Option E) (cur : E) (n : ℕ) : List E :=
  [challengeOf (omState S ms nonce), powCell (omState S ms nonce), 0, cur * gen ^ n]

theorem omRets_length (S : KeccakState) (ms : List E) (nonce : Option E) (cur : E) (n : ℕ) :
    (omRets S ms nonce cur n).length = 4 := rfl

/-- **A block's state moved on.** -/
structure OsStep (c : OsCfg) (σ σ' : Val) (st st' : OsSt) : Prop where
  ok : st'.Ok c σ'
  le : st.k ≤ st'.k
  agree : AgreeBelow st.k σ σ'

/-- The cursor, as a block at fixed values. -/
theorem osCurS_blkA {st : OsSt} (σ : Val) (hb : st.cb < st.k) (hco : st.co < u128Bound) :
    BlkA M H σ st.k (osCurS st).2.2.k (osCurS st).1
      (fun σ' ↦ σ' (.n (osCurS st).2.1) = σ (.n st.cb) * gen ^ st.co) :=
  BlkA.ofHM _ (fun _ _ _ ↦ osCurS_blk σ hb hco) (osMat_noWin _ _ _)

/-- **The final level's message, honestly**, from the sponge's state `S`: `opening_message` with
a nonce, its returns `omRets` on the lane `ms` and the nonce `nn`. -/
theorem osFinalMsg_complete {c : OsCfg} {lv : OsLv} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (S : KeccakState) (ms : List E) (nn : E)
    (hC : ∀ C rd, HM M H C rd → C (omName (c.yrLen + lv.folds, 1))
      [σ (.n st.tok), st.cur σ, σ (.n (osFmsg c))]
      (omRets S ms (some nn) (st.cur σ) (c.yrLen + lv.folds + 1))) :
    BlkA M H σ st.k (osFinalMsg c lv st).2.k (osFinalMsg c lv st).1 (fun σ' ↦
      OsStep c σ σ' st (osFinalMsg c lv st).2 ∧
      σ' (.n (osFinalMsg c lv st).2.word0) = challengeOf (omState S ms (some nn)) ∧
      σ' (.n (osFinalMsg c lv st).2.pow0) = powCell (omState S ms (some nn)) ∧
      (osFinalMsg c lv st).2.cur σ' = st.cur σ * gen ^ (c.yrLen + lv.folds + 1) ∧
      (osFinalMsg c lv st).2.claim = st.claim ∧
      cvOf (osFinalMsg c lv st).1 σ' = [[σ (.n st.tok), st.cur σ, σ (.n (osFmsg c))] ++
        omRets S ms (some nn) (st.cur σ) (c.yrLen + lv.folds + 1)] ∧
      σ' (.n (osFinalMsg c lv st).2.tok) = 0) := by
  set cu := osCurS st with hcu
  set r := cu.2.2.k with hr
  set rets := omRets S ms (some nn) (st.cur σ) (c.yrLen + lv.folds + 1) with hrets
  have k1 : st.k ≤ r := osCurS_k st
  have kB := hsf.kB
  have pcu : cu.2.1 < r := osMat_ptr_lt _ _ _ hsf.below.cb
  have hA := osCurS_blkA (M := M) (H := H) σ hsf.below.cb hsf.co
  have hall := BlkA.seq k1 (show r ≤ r + 4 by omega) hA (B := [.call
      (omName (c.yrLen + lv.folds, 1)) ([st.tok, cu.2.1, osFmsg c].map V.n) (osRun r 4)])
    (OutB := fun σ' ↦ ∀ j < 4, σ' (.n (r + j)) = rets.getD j 0) fun σ1 ha1 ho1 ↦ by
    refine call_blk rets (omRets_length _ _ _ _ _) (fun i hi ↦ ?_) fun C rd hH ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · have := hsf.below.tok; omega
      · exact pcu
      · show osB c + 12 < r; omega
    · have e := ho1 C rd hH
      have hargs : [st.tok, cu.2.1, osFmsg c].map (fun i ↦ σ1 (.n i)) =
          [σ (.n st.tok), st.cur σ, σ (.n (osFmsg c))] := by
        simp only [List.map_cons, List.map_nil]
        rw [e, ha1 _ hsf.below.tok, ha1 (osFmsg c) (by show osB c + 12 < st.k; omega)]; rfl
      rw [hargs]
      exact hC C rd hH
  refine BlkA.congr (BlkA.monoH hall.agree fun C rd hH σ' ha ⟨⟨ecu, hret⟩, hag⟩ ↦ ?_) rfl
  have e0 : ∀ j < 4, σ' (.n (r + j)) = rets.getD j 0 := hret
  have ek : (osFinalMsg c lv st).2.k = r + 4 := rfl
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, by rw [ek]; omega, hag⟩, ?_, ?_, ?_, rfl, ?_,
    by rw [show (osFinalMsg c lv st).2.tok = r + 2 from rfl, e0 2 (by omega)]; rfl⟩
  · show r + 2 < r + 4; omega
  · show r + 3 < r + 4; omega
  · show st.claim < r + 4; have := hsf.below.claim; omega
  · intro m hm; obtain ⟨a, b, d⟩ := hsf.below.mats m hm; rw [ek]; exact ⟨by omega, by omega, by omega⟩
  · show 0 < u128Bound; unfold u128Bound; positivity
  · rw [ek]; have := hsf.k; omega
  · exact matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ ha i hi
  · exact (hok'.agree ha).pad
  · rw [show (osFinalMsg c lv st).2.word0 = r + 0 from rfl, e0 0 (by omega)]; rfl
  · rw [show (osFinalMsg c lv st).2.pow0 = r + 1 from rfl, e0 1 (by omega)]; rfl
  · simp only [OsSt.cur, show (osFinalMsg c lv st).2.cb = r + 3 from rfl,
      show (osFinalMsg c lv st).2.co = 0 from rfl, pow_zero, mul_one]
    rw [e0 3 (by omega)]; rfl
  · show cvOf (cu.1 ++ _) σ' = _
    rw [cvOf_append, cvOf_of_calls (osCurS_calls st), cvOf_call, List.map_append,
      osRun_vals (omRets_length _ _ _ _ _) e0]
    simp only [List.map_nil, List.nil_append, List.map_cons]
    rw [ecu, ha (osFmsg c) (by show osB c + 12 < st.k; omega), ha _ hsf.below.tok]
    rfl

end
end LeanVM.Guest.B1.Whir
