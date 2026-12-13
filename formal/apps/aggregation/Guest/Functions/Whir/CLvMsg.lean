/-
  Guest.Functions.Whir.CLvMsg

  A level's message honestly: the final lane by `opening_message` with its nonce, and a
  non-final level's next commitment, out-of-domain points and values and query nonce.
-/

module

public import Guest.Functions.Whir.CBlk
public import Guest.Functions.Whir.Commit
public import Guest.Functions.Whir.CCalls
import Guest.Functions.Whir.CAtoms
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Positivity

/-!
# A level's message, honestly

* `omRets S ms nonce cur n t`: what `opening_message` returns from the state `S` on the words
  `ms`, the nonce and the cursor (its meaning's formula), its last permutation's output run at
  the pointer `t`.
* `OsStep c σ σ' st st'`: a block's state moved on: its invariants, its next free value, the
  agreement below the old one.
* `osFinalMsg_complete`: the final level's message at its values and its call's.
* `osCommit_complete`: a non-final level's message, out-of-domain points and values and query
  nonce at its values.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common.Transcript
open Common

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- `opening_message`'s returns from the state `S`: its last permutation's challenge and second
cells, the pointer `t` to its output run, the cursor `n` words on. -/
def omRets (S : KeccakState) (ms : List E) (nonce : Option E) (cur : E) (n : ℕ) (t : E) : List E :=
  [challengeOf (omState ⟨S, []⟩ ms nonce), powCell (omState ⟨S, []⟩ ms nonce), t, cur * gen ^ n]

theorem omRets_length (S : KeccakState) (ms : List E) (nonce : Option E) (cur : E) (n : ℕ) (t : E) :
    (omRets S ms nonce cur n t).length = 4 := rfl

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

/-- The calls of `osPtr`: none. -/
theorem osPtr_calls (s : OsSt) : (osPtr s).1.filterMap callVs = [] := by
  unfold osPtr; split <;> rfl

/-- **The final level's message, honestly**, from the sponge holding the state `S`, its pointer
value `a0` (the run's address, held in memory, or the pointer carried): `opening_message` with a
nonce, its returns `omRets` on the lane `ms` and the nonce `nn`, its output run at `t`. -/
theorem osFinalMsg_complete {c : OsCfg} {lv : OsLv} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (S : KeccakState) (ms : List E) (nn t a0 : E)
    (hsp : ∀ C rd, HM M H C rd → SpHeld rd σ st.run st.sp S)
    (ha0 : ∀ C rd, HM M H C rd → if st.run then RunHeld rd a0 S else a0 = σ (.n st.sp))
    (hC : ∀ C rd, HM M H C rd → C (omName (c.yrLen + lv.folds, 1))
      [a0, st.cur σ, σ (.n (osFmsg c))]
      (omRets S ms (some nn) (st.cur σ) (c.yrLen + lv.folds + 1) t)) :
    BlkA M H σ st.k (osFinalMsg c lv st).2.k (osFinalMsg c lv st).1 (fun σ' ↦
      OsStep c σ σ' st (osFinalMsg c lv st).2 ∧
      σ' (.n (osFinalMsg c lv st).2.word0) = challengeOf (omState ⟨S, []⟩ ms (some nn)) ∧
      σ' (.n (osFinalMsg c lv st).2.pow0) = powCell (omState ⟨S, []⟩ ms (some nn)) ∧
      (osFinalMsg c lv st).2.cur σ' = st.cur σ * gen ^ (c.yrLen + lv.folds + 1) ∧
      (osFinalMsg c lv st).2.claim = st.claim ∧
      cvOf (osFinalMsg c lv st).1 σ' = [[a0, st.cur σ, σ (.n (osFmsg c))] ++
        omRets S ms (some nn) (st.cur σ) (c.yrLen + lv.folds + 1) t] ∧
      σ' (.n (osFinalMsg c lv st).2.sp) = t ∧ (osFinalMsg c lv st).2.run = false) := by
  set m := osPtr st with hm
  obtain ⟨mb, mk, mcb, mco, mcl, mpad, mmats, mrun⟩ := osPtr_facts hsf.below
  rw [← hm] at mb mk mcb mco mcl mpad mmats mrun
  set cu := osCurS m.2 with hcu
  set r := cu.2.2.k with hr
  set rets := omRets S ms (some nn) (st.cur σ) (c.yrLen + lv.folds + 1) t with hrets
  have k1 : m.2.k ≤ r := osCurS_k m.2
  have kB := hsf.kB
  have pcu : cu.2.1 < r := osMat_ptr_lt _ _ _ (by rw [mcb]; have := hsf.below.cb; omega)
  have hA0 := osPtr_blk (M := M) (H := H) (σ := σ) (S := S) (a := a0) hsf.below
    (fun C rd hC hr ↦ (hsp C rd hC).runOf hr) ha0
  have hA := BlkA.seq (M := M) (H := H) mk k1 hA0 (B := cu.1)
    (OutB := fun σ' ↦ σ' (.n cu.2.1) = σ (.n st.cb) * gen ^ st.co) fun σ1 ha1 _ ↦ by
      have h := osCurS_blkA (M := M) (H := H) (st := m.2) σ1 (by rw [mcb]; have := hsf.below.cb; omega)
        (by rw [mco]; exact hsf.co)
      rw [mcb, mco, ha1 st.cb hsf.below.cb] at h
      exact h
  have hall := BlkA.seq (by omega) (show r ≤ r + 4 by omega) hA (B := [.call
      (omName (c.yrLen + lv.folds, 1)) ([m.2.sp, cu.2.1, osFmsg c].map V.n) (osRun r 4)])
    (OutB := fun σ' ↦ ∀ j < 4, σ' (.n (r + j)) = rets.getD j 0) fun σ1 ha1 ho1 ↦ by
    refine call_blk rets (omRets_length _ _ _ _ _ _) (fun i hi ↦ ?_) fun C rd hH ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · have := mb.sp; omega
      · exact pcu
      · show osB c + 12 < r; omega
    · obtain ⟨⟨e0, -⟩, e⟩ := ho1 C rd hH
      have hargs : [m.2.sp, cu.2.1, osFmsg c].map (fun i ↦ σ1 (.n i)) =
          [a0, st.cur σ, σ (.n (osFmsg c))] := by
        simp only [List.map_cons, List.map_nil]
        rw [e, e0, ha1 (osFmsg c) (by show osB c + 12 < st.k; omega)]; rfl
      rw [hargs]
      exact hC C rd hH
  have hstm : (osFinalMsg c lv st).1 = m.1 ++ cu.1 ++ [.call
      (omName (c.yrLen + lv.folds, 1)) ([m.2.sp, cu.2.1, osFmsg c].map V.n) (osRun r 4)] := by
    simp only [osFinalMsg, List.append_assoc]; rfl
  rw [hstm]
  refine BlkA.monoH hall.agree fun C rd hH σ' ha ⟨⟨⟨⟨ep, _⟩, ecu⟩, hret⟩, hag⟩ ↦ ?_
  have e0 : ∀ j < 4, σ' (.n (r + j)) = rets.getD j 0 := hret
  have ek : (osFinalMsg c lv st).2.k = r + 4 := rfl
  have hok' := hok C rd hH
  have hcl : (osFinalMsg c lv st).2.claim = st.claim := mcl
  refine ⟨⟨⟨⟨⟨?_, fun h ↦ ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, by rw [ek]; omega, hag⟩, ?_, ?_, ?_, hcl,
    ?_, by rw [show (osFinalMsg c lv st).2.sp = r + 2 from rfl, e0 2 (by omega)]; rfl,
    by show m.2.run = false; exact mrun⟩
  · show r + 2 < r + 4; omega
  · have : m.2.run = false := mrun
    have h' : m.2.run = true := h
    rw [this] at h'; cases h'
  · show r + 3 < r + 4; omega
  · show m.2.claim < r + 4; rw [mcl]; have := hsf.below.claim; omega
  · intro p hp
    have hp' : st.pad = some p := by rw [← mpad]; exact hp
    have := hsf.below.pad p hp'; rw [ek]; omega
  · intro q hq
    have hq' : q ∈ st.mats := by rw [← mmats]; exact hq
    obtain ⟨a, b, d⟩ := hsf.below.mats q hq'; rw [ek]; exact ⟨by omega, by omega, by omega⟩
  · show 0 < u128Bound; unfold u128Bound; positivity
  · rw [ek]; have := hsf.k; omega
  · show MatsOk σ' m.2.mats
    rw [mmats]; exact matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ ha i hi
  · show PadOk σ' m.2.pad
    rw [mpad]; exact (hok'.agree ha).pad
  · rw [show (osFinalMsg c lv st).2.word0 = r + 0 from rfl, e0 0 (by omega)]; rfl
  · rw [show (osFinalMsg c lv st).2.pow0 = r + 1 from rfl, e0 1 (by omega)]; rfl
  · simp only [OsSt.cur, show (osFinalMsg c lv st).2.cb = r + 3 from rfl,
      show (osFinalMsg c lv st).2.co = 0 from rfl, pow_zero, mul_one]
    rw [e0 3 (by omega)]; rfl
  · rw [cvOf_append, cvOf_append, cvOf_of_calls (osPtr_calls st), cvOf_of_calls (osCurS_calls _),
      cvOf_call, List.map_append, osRun_vals (omRets_length _ _ _ _ _ _) e0]
    simp only [List.map_nil, List.nil_append, List.map_cons]
    rw [ep, ecu, ha (osFmsg c) (by show osB c + 12 < st.k; omega)]
    rfl

end
end LeanVM.Guest.Functions.Whir
