/-
  LeanVM.Guest.B1.Whir.CTail

  The closing rounds honestly: each `plain_round` call at its exact arguments,
  its challenge stored in `tail_challenges`, the unused entries zeroed.
-/

module

public import LeanVM.Guest.B1.Whir.TailRun
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.CLvMsg
import LeanVM.Guest.B1.Whir.CAtoms
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The closing rounds, honestly

* `tailRets S cur cl p t`: what `plain_round` returns from the state `S` on the cursor,
  the claim and the words `p` (its meaning's formula), its output run at the pointer `t`;
  `tailState S p` the state.
* `TailC C rd tch j pairs S sp cl cur ts`: the rounds' calls at their exact arguments and
  returns, the sponge's pointer `sp` first, then the rounds' `ts`, each challenge stored at
  `tch·g^j`.
* `osTailRound_complete`, `osTailRounds_completeA`: the rounds as blocks at fixed values, the
  first materializing the sponge's pointer (`osPtr`), the claim after them `tailRun`'s.
* `osTail_complete`: `tail_challenges` allocated at a given pointer, the rounds, the unused
  entries zeroed.
* `tailCV`: the rounds' calls' values.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- `plain_round`'s returns from the state `S`: the pointer `t` to its output run, the
cursor two words on, the folded claim, the challenge. -/
def tailRets (S : KeccakState) (cur cl : E) (p : E × E) (t : E) : List E :=
  let s := (⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve
  [t, cur * gen ^ 2, p.1 + s.squeeze.1 * (cl + (1 + s.squeeze.1) * p.2), s.squeeze.1]

theorem tailRets_length (S : KeccakState) (cur cl : E) (p : E × E) (t : E) :
    (tailRets S cur cl p t).length = 4 :=
  rfl

/-- The state after a closing round. -/
def tailState (S : KeccakState) (p : E × E) : KeccakState :=
  ((⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve).squeeze.2.state

/-- The closing rounds' calls at their exact arguments, the sponge's pointer `sp` first, then
each round's returned `ts`, each challenge stored at `tch·g^j`. -/
def TailC (C : CallRel) (rd : K → Option E) (tch : E) :
    ℕ → List (E × E) → KeccakState → E → E → E → List E → Prop
  | _, [], _, _, _, _, _ => True
  | j, p :: rest, S, sp, cl, cur, ts =>
    C fn_idx% «plain_round» [sp, cur, cl] (tailRets S cur cl p (ts.getD 0 0)) ∧
      LoadHolds rd tch j ((tailRets S cur cl p (ts.getD 0 0)).getD 3 0) ∧
      TailC C rd tch (j + 1) rest (tailState S p) (ts.getD 0 0)
        ((tailRets S cur cl p (ts.getD 0 0)).getD 2 0) (cur * gen ^ 2) ts.tail

/-- **The closing rounds' calls' values**: each `plain_round`'s arguments and returns. -/
def tailCV : List (E × E) → KeccakState → E → E → E → List E → List (List E)
  | [], _, _, _, _, _ => []
  | p :: rest, S, sp, cl, cur, ts => ([sp, cur, cl] ++ tailRets S cur cl p (ts.getD 0 0)) ::
    tailCV rest (tailState S p) (ts.getD 0 0) ((tailRets S cur cl p (ts.getD 0 0)).getD 2 0)
      (cur * gen ^ 2) ts.tail

/-- The state after a closing round: its static facts, the sponge a pointer. -/
theorem osTailRound_sf (tch j : ℕ) (st : OsSt) (hsf : st.Sf c) :
    (osTailRound tch j st).2.Sf c ∧ (osTailRound tch j st).2.run = false := by
  obtain ⟨mb, mk, -, -, -, -, -, -⟩ := osPtr_facts hsf.below
  have k1 : (osPtr st).2.k ≤ (osCurS (osPtr st).2).2.2.k := osCurS_k _
  have ek : (osTailRound tch j st).2.k = (osCurS (osPtr st).2).2.2.k + 4 := rfl
  refine ⟨⟨⟨?_, fun h ↦ absurd h (by simp [osTailRound, osCurS, osPtr]), ?_, ?_, fun p hp ↦ ?_,
    fun m hm ↦ ?_⟩, by show 0 < u128Bound; unfold u128Bound; positivity, ?_⟩, rfl⟩
  · show (osCurS (osPtr st).2).2.2.k < (osCurS (osPtr st).2).2.2.k + 4; omega
  · show (osCurS (osPtr st).2).2.2.k + 1 < (osCurS (osPtr st).2).2.2.k + 4; omega
  · show (osCurS (osPtr st).2).2.2.k + 2 < (osCurS (osPtr st).2).2.2.k + 4; omega
  · have := hsf.below.pad p hp; rw [ek]; omega
  · obtain ⟨a, b, d⟩ := hsf.below.mats m hm; rw [ek]; exact ⟨by omega, by omega, by omega⟩
  · rw [ek]; have := hsf.k; omega

theorem osTailRound_k (tch j : ℕ) (st : OsSt) : st.k ≤ (osTailRound tch j st).2.k := by
  have := osCurS_k (osPtr st).2
  have h2 : st.k ≤ (osPtr st).2.k := by
    show st.k ≤ if st.run then st.k + 1 else st.k
    split <;> omega
  show st.k ≤ _ + 4
  omega

theorem osTailRounds_k (tch : ℕ) : ∀ (n j : ℕ) (st : OsSt), st.k ≤ (osTailRounds tch j n st).2.k
  | 0, _, _ => le_rfl
  | n + 1, j, st => le_trans (osTailRound_k tch j st) (osTailRounds_k tch n (j + 1) _)

/-- **One closing round, honestly**, from the sponge holding the state `S`, its pointer value
`a0`: `plain_round`'s output run at `t`, the sponge then a pointer to it. -/
theorem osTailRound_complete {tch j : ℕ} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (htch : tch < st.k) (S : KeccakState) (p : E × E) (a0 t : E)
    (hS : ∀ C rd, HM M H C rd → st.run = true → RunOf σ (osRun st.sp 13) S)
    (ha0 : ∀ C rd, HM M H C rd → if st.run then RunHeld rd a0 S else a0 = σ (.n st.sp))
    (hC : ∀ C rd, HM M H C rd → C fn_idx% «plain_round»
        [a0, st.cur σ, σ (.n st.claim)] (tailRets S (st.cur σ) (σ (.n st.claim)) p t) ∧
      LoadHolds rd (σ (.n tch)) j ((tailRets S (st.cur σ) (σ (.n st.claim)) p t).getD 3 0)) :
    BlkA M H σ st.k (osTailRound tch j st).2.k (osTailRound tch j st).1 (fun σ' ↦
      OsStep c σ σ' st (osTailRound tch j st).2 ∧
      σ' (.n (osTailRound tch j st).2.sp) = t ∧
      σ' (.n (osTailRound tch j st).2.claim) = (tailRets S (st.cur σ) (σ (.n st.claim)) p t).getD 2 0 ∧
      (osTailRound tch j st).2.cur σ' = st.cur σ * gen ^ 2 ∧
      cvOf (osTailRound tch j st).1 σ' = [[a0, st.cur σ, σ (.n st.claim)] ++
        tailRets S (st.cur σ) (σ (.n st.claim)) p t]) := by
  set m := osPtr st with hm
  obtain ⟨mb, mk0, -, -, -, -, -, mrun⟩ := osPtr_facts hsf.below
  rw [← hm] at mb mk0 mrun
  have mk : st.k ≤ m.2.k := mk0
  set cu := osCurS m.2 with hcu
  set r := cu.2.2.k with hr
  set rets := tailRets S (st.cur σ) (σ (.n st.claim)) p t with hrets
  have k1 : m.2.k ≤ r := osCurS_k m.2
  have kB := hsf.kB
  have pcu : cu.2.1 < r := osMat_ptr_lt _ _ _ (show st.cb < m.2.k by have := hsf.below.cb; omega)
  have hA0 := osPtr_blk (M := M) (H := H) (σ := σ) (S := S) (a := a0) hsf.below hS ha0
  have hA := BlkA.seq (M := M) (H := H) mk k1 hA0 (B := cu.1)
    (OutB := fun σ' ↦ σ' (.n cu.2.1) = σ (.n st.cb) * gen ^ st.co) fun σ1 ha1 _ ↦ by
      have h := osCurS_blkA (M := M) (H := H) (st := m.2) σ1
        (show st.cb < m.2.k by have := hsf.below.cb; omega) hsf.co
      rw [show m.2.cb = st.cb from rfl, show m.2.co = st.co from rfl, ha1 st.cb hsf.below.cb] at h
      exact h
  have b1 := BlkA.seq (by omega) (show r ≤ r + 4 by omega) hA (B := [.call fn_idx% «plain_round»
      ([m.2.sp, cu.2.1, st.claim].map V.n) (osRun r 4)])
    (OutB := fun σ' ↦ ∀ i < 4, σ' (.n (r + i)) = rets.getD i 0) fun σ1 ha1 ho1 ↦ by
    refine call_blk rets (tailRets_length _ _ _ _ _) (fun i hi ↦ ?_) fun C rd hH ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · have := mb.sp; omega
      · exact pcu
      · have := hsf.below.claim; omega
    · obtain ⟨⟨ep, -⟩, e⟩ := ho1 C rd hH
      have hargs : [m.2.sp, cu.2.1, st.claim].map (fun i ↦ σ1 (.n i)) =
          [a0, st.cur σ, σ (.n st.claim)] := by
        simp only [List.map_cons, List.map_nil]
        rw [e, ep, ha1 _ hsf.below.claim]; rfl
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
  have hstm : (osTailRound tch j st).1 = m.1 ++ cu.1 ++ [.call fn_idx% «plain_round»
      ([m.2.sp, cu.2.1, st.claim].map V.n) (osRun r 4)] ++ [osLd (r + 3) tch j] := by
    simp only [osTailRound, List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [ek, hstm]
  refine BlkA.monoH b2.agree fun C rd hH σ' ha ⟨⟨⟨⟨⟨ep, _⟩, ecu⟩, e0⟩, _⟩, hag⟩ ↦ ?_
  have hok' := hok C rd hH
  have hsf' := (osTailRound_sf tch j st hsf).1
  refine ⟨⟨⟨hsf', matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ hag i hi, (hok'.agree hag).pad⟩,
    by omega, hag⟩, ?_, ?_, ?_, ?_⟩
  · show σ' (.n (r + 0)) = t; rw [e0 0 (by omega)]; rfl
  · show σ' (.n (r + 2)) = _; exact e0 2 (by omega)
  · show σ' (.n (r + 1)) * gen ^ 0 = _
    rw [e0 1 (by omega)]
    simp [hrets, tailRets, OsSt.cur]
  · have hcalls : (m.1 ++ cu.1 ++ [Stmt.call fn_idx% «plain_round»
        ([m.2.sp, cu.2.1, st.claim].map V.n) (osRun r 4)] ++ [osLd (r + 3) tch j]).filterMap
          callVs = [[m.2.sp, cu.2.1, st.claim].map V.n ++ osRun r 4] := by
      have h1 : m.1.filterMap callVs = [] := osPtr_calls _
      have h2 : cu.1.filterMap callVs = [] := osCurS_calls _
      simp only [calls_append, h1, h2, List.nil_append]
      rfl
    rw [cvOf_of_calls hcalls]
    simp only [List.map_cons, List.map_nil, List.map_append]
    rw [osRun_vals (tailRets_length _ _ _ _ _) e0]
    rw [ep, ecu, ha _ hsf.below.claim]
    rfl

theorem tailRets_claim (S : KeccakState) (cur cl : E) (p : E × E) (t : E) :
    (tailRets S cur cl p t).getD 2 0 =
      p.1 + ((⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve).squeeze.1 *
        (cl + (1 + ((⟨S, []⟩ : Fs).absorbAll [p.1, p.2] dsObserve).squeeze.1) * p.2) := rfl

/-- **The closing rounds, honestly**, from the sponge holding the state `S`, its pointer value
`a0`, the rounds' output runs at `ts`: the claim after them `tailRun`'s. -/
theorem osTailRounds_completeA {tch : ℕ} : ∀ (pairs : List (E × E)) (j : ℕ) (st : OsSt) (σ : Val)
    (S : KeccakState) (a0 : E) (ts : List E), st.Sf c → (∀ C rd, HM M H C rd → st.Ok c σ) → tch < st.k →
    (∀ C rd, HM M H C rd → st.run = true → RunOf σ (osRun st.sp 13) S) →
    (∀ C rd, HM M H C rd → if st.run then RunHeld rd a0 S else a0 = σ (.n st.sp)) →
    (∀ C rd, HM M H C rd → TailC C rd (σ (.n tch)) j pairs S a0
      (σ (.n st.claim)) (st.cur σ) ts) →
    BlkA M H σ st.k (osTailRounds tch j pairs.length st).2.k (osTailRounds tch j pairs.length st).1
      (fun σ' ↦ OsStep c σ σ' st (osTailRounds tch j pairs.length st).2 ∧
        σ' (.n (osTailRounds tch j pairs.length st).2.claim) = (tailRun pairs S (σ (.n st.claim))).2.1 ∧
        (osTailRounds tch j pairs.length st).2.cur σ' = st.cur σ * gen ^ (2 * pairs.length) ∧
        cvOf (osTailRounds tch j pairs.length st).1 σ' =
          tailCV pairs S a0 (σ (.n st.claim)) (st.cur σ) ts ∧
        (pairs ≠ [] → σ' (.n (osTailRounds tch j pairs.length st).2.sp) = ts.getD (pairs.length - 1) 0 ∧
          (osTailRounds tch j pairs.length st).2.run = false))
  | [], j, st, σ, S, a0, ts, hsf, hok, _, _, _, _ => by
    refine BlkA.ofHM (fun _ ↦ 0) fun C rd hH ↦ BlkF.nil fun σ' ha ↦ ?_
    obtain ⟨-, ecl, ec⟩ := OsSt.agree hsf.below ha
    exact ⟨⟨(hok C rd hH).agree ha, le_rfl, ha⟩, ecl,
      show st.cur σ' = st.cur σ * gen ^ (2 * 0) by rw [ec]; simp, rfl, fun h ↦ absurd rfl h⟩
  | p :: rest, j, st, σ, S, a0, ts, hsf, hok, htch, hS, ha0, hT => by
    set st1 := (osTailRound tch j st).2 with hst1
    set rets := tailRets S (st.cur σ) (σ (.n st.claim)) p (ts.getD 0 0) with hrets
    have hA := osTailRound_complete (M := M) (H := H) (tch := tch) (j := j) σ hsf hok htch S p a0
      (ts.getD 0 0) hS ha0 fun C rd hH ↦ ⟨(hT C rd hH).1, (hT C rd hH).2.1⟩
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
      σ' (.n (osTailRounds tch (j + 1) rest.length st1).2.claim) =
        (tailRun (p :: rest) S (σ (.n st.claim))).2.1 ∧
      (osTailRounds tch (j + 1) rest.length st1).2.cur σ' = st.cur σ * gen ^ (2 * (p :: rest).length) ∧
      cvOf (osTailRounds tch (j + 1) rest.length st1).1 σ' =
        tailCV rest (tailState S p) (ts.getD 0 0) (rets.getD 2 0) (st.cur σ * gen ^ 2)
          ts.tail ∧
      (rest ≠ [] → σ' (.n (osTailRounds tch (j + 1) rest.length st1).2.sp) = ts.tail.getD (rest.length - 1) 0 ∧
        (osTailRounds tch (j + 1) rest.length st1).2.run = false))
      fun σ1 ha1 ho1 ↦ ?_) fun σ' hh ↦ ?_
    · obtain ⟨hsf1, hrun1⟩ := osTailRound_sf tch j st hsf
      have hih := osTailRounds_completeA rest (j + 1) st1 σ1 (tailState S p) (ts.getD 0 0) ts.tail hsf1
        (fun C rd hH ↦ (ho1 C rd hH).1.ok) (lt_of_lt_of_le htch hk1)
        (fun _ _ _ h ↦ by
          have h1 : st1.run = false := hrun1
          rw [h1] at h; cases h)
        (fun C rd hH ↦ by
          obtain ⟨_, esp, -⟩ := ho1 C rd hH
          have h1 : st1.run = false := hrun1
          simp only [h1, Bool.false_eq_true, ↓reduceIte]
          exact esp.symm) fun C rd hH ↦ by
          obtain ⟨_, _, ecl, ecur, _⟩ := ho1 C rd hH
          rw [ecl, ecur, ha1 _ htch]
          exact (hT C rd hH).2.2
      refine BlkA.monoH hih fun C rd hH σ' ha ⟨ho, ecl, ecur, ecv, esp⟩ ↦ ?_
      obtain ⟨st1o, _, ecl1, ecur1, -⟩ := ho1 C rd hH
      rw [ecl1, tailRets_claim] at ecl
      rw [ecl1, ecur1] at ecv
      refine ⟨⟨ho.ok, le_trans hk1 ho.le, fun i hi ↦ (ho.agree i (by omega)).trans
        (st1o.agree i hi)⟩, ?_, ?_, ecv, esp⟩
      · rw [ecl]; rfl
      · rw [ecur, ecur1, mul_assoc, ← pow_add]
        congr 2
        simp only [List.length_cons]
        ring
    · obtain ⟨⟨-, sp1, -, -, cv1⟩, ho, ecl, ecur, ecv, esp⟩ := hh
      refine ⟨ho, ecl, ecur, ?_, fun _ ↦ ?_⟩
      · show cvOf ((osTailRound tch j st).1 ++ _) σ' = _
        rw [cvOf_append, cv1, ecv]
        rfl
      · rcases rest with _ | ⟨q, rest⟩
        · exact ⟨sp1, (osTailRound_sf tch j st hsf).2⟩
        · obtain ⟨e1, e2⟩ := esp (List.cons_ne_nil _ _)
          refine ⟨?_, e2⟩
          rw [e1]
          cases ts <;> simp

theorem osTailRounds_sf (tch : ℕ) : ∀ (n j : ℕ) (st : OsSt), st.Sf c → (osTailRounds tch j n st).2.Sf c
  | 0, _, _, h => h
  | n + 1, j, st, h => osTailRounds_sf tch n (j + 1) _ (osTailRound_sf tch j st h).1

/-- The zeroed entries' values. -/
def tailZeros (m : ℕ) : List E := List.replicate m (word 0 0)

/-- **The closing rounds into `tail_challenges`, honestly**, from the sponge holding the state
`S`, its pointer value `a0`, the rounds' output runs at `ts`: the buffer allocated at `pT`, the
rounds, the unused entries zeroed. -/
theorem osTail_complete {c : OsCfg} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (pT : E) (S : KeccakState) (pairs : List (E × E))
    (a0 : E) (ts : List E) (hlen : pairs.length = c.yrLog)
    (hS : ∀ C rd, HM M H C rd → st.run = true → RunOf σ (osRun st.sp 13) S)
    (ha0 : ∀ C rd, HM M H C rd → if st.run then RunHeld rd a0 S else a0 = σ (.n st.sp))
    (hT : ∀ C rd, HM M H C rd → TailC C rd pT 0 pairs S a0
      (σ (.n st.claim)) (st.cur σ) ts)
    (hz : ∀ C rd, HM M H C rd → ∀ i < yrLogCap - c.yrLog, LoadHolds rd pT (c.yrLog + i) 0) :
    BlkA M H σ st.k (osTail c st).2.1.k (osTail c st).1 (fun σ' ↦
      OsStep c σ σ' st (osTail c st).2.1 ∧ (osTail c st).2.2 = st.k + 1 ∧
      σ' (.n st.k) = gw yrLogCap ∧ σ' (.n (st.k + 1)) = pT ∧
      σ' (.n (osTail c st).2.1.claim) = (tailRun pairs S (σ (.n st.claim))).2.1 ∧
      (osTail c st).2.1.cur σ' = st.cur σ * gen ^ (2 * c.yrLog) ∧
      cvOf (osTail c st).1 σ' = tailCV pairs S a0 (σ (.n st.claim)) (st.cur σ) ts) := by
  set k := st.k with hk
  set s0 : OsSt := { st with k := k + 2 } with hs0
  set f := osTailRounds (k + 1) 0 c.yrLog s0 with hf
  set j := f.2.k with hj
  set m := yrLogCap - c.yrLog with hm
  have kB := hsf.kB
  have hsf0 : s0.Sf c := ⟨⟨by have := hsf.below.sp; show st.sp < k + 2; omega,
    fun h ↦ by have := hsf.below.run h; show st.sp + 13 ≤ k + 2; omega,
    by have := hsf.below.cb; show st.cb < k + 2; omega, by have := hsf.below.claim; show st.claim < k + 2; omega,
    fun x hx ↦ by have := hsf.below.pad x hx; show x + 5 ≤ k + 2; omega,
    fun x hx ↦ by
      obtain ⟨a, b, d⟩ := hsf.below.mats x hx
      exact ⟨show x.out < k + 2 by omega, show x.src < k + 2 by omega, show x.base < k + 2 by omega⟩⟩,
    hsf.co, by have := hsf.k; show osHeadK c ≤ k + 2; omega⟩
  have kj : k + 2 ≤ j := osTailRounds_k (k + 1) c.yrLog 0 s0
  -- the buffer and the rounds
  have b1 := BlkA.seq (M := M) (H := H) (show k ≤ k + 2 by omega) kj (heap_blk σ yrLogCap k pT)
    (B := f.1) (OutB := fun σ' ↦ f.2.Ok c σ' ∧
      σ' (.n f.2.claim) = (tailRun pairs S (σ (.n st.claim))).2.1 ∧
      f.2.cur σ' = st.cur σ * gen ^ (2 * c.yrLog) ∧
      cvOf f.1 σ' = tailCV pairs S a0 (σ (.n st.claim)) (st.cur σ) ts)
    fun σ1 ha1 ho1 ↦ by
    obtain ⟨esp, ecl, ec⟩ := OsSt.agree hsf.below ha1
    have hok0 : ∀ C rd, HM M H C rd → s0.Ok c σ1 := fun C rd hH ↦ by
      have h := (hok C rd hH).agree ha1
      exact ⟨hsf0, h.mats, h.pad⟩
    have hT0 : ∀ C rd, HM M H C rd → TailC C rd (σ1 (.n (k + 1))) 0 pairs S
        a0 (σ1 (.n s0.claim)) (s0.cur σ1) ts := fun C rd hH ↦ by
      obtain ⟨-, e1⟩ := ho1 C rd hH
      rw [e1, show s0.cur σ1 = st.cur σ from ec,
        show σ1 (.n s0.claim) = σ (.n st.claim) from ecl]
      exact hT C rd hH
    have hS0 : ∀ C rd, HM M H C rd → s0.run = true → RunOf σ1 (osRun s0.sp 13) S := fun C rd hH h ↦ by
      have hr : st.sp + 13 ≤ k := hsf.below.run h
      have hsp0 : s0.sp = st.sp := rfl
      have h0 := hS C rd hH h
      intro i hi
      rw [osRun_getD hi, ha1 _ (by omega)]
      have e := h0 i hi
      rwa [osRun_getD hi] at e
    have ha00 : ∀ C rd, HM M H C rd → if s0.run then RunHeld rd a0 S else a0 = σ1 (.n s0.sp) :=
      fun C rd hH ↦ by
        show if st.run then RunHeld rd a0 S else a0 = σ1 (.n st.sp)
        rw [show σ1 (.n st.sp) = σ (.n st.sp) from esp]
        exact ha0 C rd hH
    have h := osTailRounds_completeA (M := M) (H := H) (tch := k + 1) pairs 0 s0 σ1 S a0 ts hsf0 hok0
      (show k + 1 < k + 2 by omega) hS0 ha00 hT0
    rw [hlen] at h
    refine h.monoH fun C rd hH σ' _ ⟨ho, ecl', ecur', ecv', _⟩ ↦ ?_
    rw [show σ1 (.n s0.claim) = σ (.n st.claim) from ecl] at ecl'
    rw [show σ1 (.n s0.claim) = σ (.n st.claim) from ecl,
      show s0.cur σ1 = st.cur σ from ec] at ecv'
    exact ⟨ho.ok, ecl', by rw [ecur', show s0.cur σ1 = st.cur σ from ec], ecv'⟩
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
  refine BlkA.congr (BlkA.monoH b2.agree fun C rd hH σ' ha ⟨⟨⟨⟨e0, e1⟩, hO, ecl, ecur, ecv⟩, _⟩, hag⟩ ↦ ?_)
    rfl
  refine ⟨⟨⟨⟨⟨by have := hsfj.below.sp; show f.2.sp < j + m; omega,
      fun h ↦ by have := hsfj.below.run h; show f.2.sp + 13 ≤ j + m; omega,
      by have := hsfj.below.cb; show f.2.cb < j + m; omega,
      by have := hsfj.below.claim; show f.2.claim < j + m; omega,
      fun x hx ↦ by have := hsfj.below.pad x hx; show x + 5 ≤ j + m; omega,
      fun m' hm' ↦ by obtain ⟨a, b, d⟩ := hsfj.below.mats m' hm'; exact ⟨by omega, by omega, by omega⟩⟩,
      hsfj.co, by have := hsfj.k; show osHeadK c ≤ j + m; omega⟩, hO.mats, hO.pad⟩, by omega, hag⟩,
    rfl, e0, e1, ecl, ecur, ?_⟩
  show cvOf (osHeap yrLogCap k ++ f.1 ++ _) σ' = _
  rw [cvOf_append, cvOf_append, cvOf_of_calls (osHeap_calls _ _), ecv, cvOf_of_calls (calls_flatten _ fun a ha ↦ by
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl)]
  simp

/-- The tail rounds yield one value list per pair. -/
theorem tailCV_length : ∀ (tw : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E),
    (tailCV tw S sp cl cur ts).length = tw.length
  | [], _, _, _, _, _ => rfl
  | _ :: rest, _, _, _, _, _ => by simp [tailCV, tailCV_length rest]

end
end LeanVM.Guest.B1.Whir
