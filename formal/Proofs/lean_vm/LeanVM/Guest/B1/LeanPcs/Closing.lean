/-
  LeanVM.Guest.B1.LeanPcs.Closing

  B1 for `lean_pcs_closing`: the closing sumcheck of leanPCS's final level, soundly and completely.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FoldRun
public import LeanVM.Guest.B1.Fs.PlainRound
public import LeanVM.Guest.B1.Eq.MeaningP
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Eq.FoldFinal
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `lean_pcs_closing`

`lean_pcs_closing(fs0, cursor, claim, tail, msg, yr)` (`LeanVM/Guest/Program/`) runs the closing
sumcheck over the final polynomial's `yr` variables: `yr` calls of `plain_round`, each on the
sponge, the cursor and the claim the one before returned, its challenge stored at `tail·g^j`; then
`fold_final_msg` evaluates the polynomial at `msg` at those challenges. It returns the last claim
and that value. One specialization a `yr`, `1 ≤ yr ≤ LEAN_PCS_YR_CAP`.

* `closingPre yr`, `closingBody yr`: its body, a template over `yr` (`closingTable_ok`, the
  kernel's check of the specializations).
* `ClosingOut yr rd S cur claim tail msg rets`: what a call establishes through a pointer naming
  `S`: the rounds' words at the cursor, a run of them at zero bits (`foldRun 0`, a run of
  `sumcheck _ 3`, `closing_runsTo`), its challenges at `tail`, the polynomial's `2^yr` words at
  `msg`, and the returned claim and value.
* **`lean_pcs_closing_sound`**: every specialization's relation gives `ClosingOut`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve)
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

/-! ## The body -/

/-- The value holding round `j`'s sponge: the first parameter, then the first of round `j - 1`'s
returns. The cursor and the claim are the two values after it. -/
def closingIn (j : ℕ) : ℕ := if j = 0 then 0 else 4 * j + 1

theorem closingIn_succ (j : ℕ) : closingIn (j + 1) = 4 * j + 5 := by
  rw [closingIn, ite_eq_right (Nat.succ_ne_zero j)]
  omega

theorem closingIn_pos {j : ℕ} (h : 0 < j) : closingIn j = 4 * j + 1 := by
  rw [closingIn, ite_eq_right (by omega)]

/-- Round `j` of `lean_pcs_closing`: `plain_round` on the sponge, the cursor and the claim at the values
from `closingIn j`, its returns at `4j + 5 .. 4j + 8`, the challenge stored at `tail·g^j`. -/
def closingRound (j : ℕ) : List Stmt :=
  [.call fn_idx% «plain_round» [.n (closingIn j), .n (closingIn j + 1), .n (closingIn j + 2)]
      [.n (4 * j + 5), .n (4 * j + 6), .n (4 * j + 7), .n (4 * j + 8)],
    .atom (.load (.n (4 * j + 8)) (.n 3) j)]

/-- `fold_final_msg__L{yr}`, the evaluation `lean_pcs_closing__L{yr}` calls. -/
def closingMsgFn (yr : ℕ) : FnId := (foldFinalMsgNames.map (·.1)).getD (yr - 1) 0

/-- `lean_pcs_closing`'s body before its return, at `yr` rounds: the rounds, the polynomial at their
challenges, then the copies of the last claim and of that value. -/
def closingPre (yr : ℕ) : List Stmt :=
  ((List.range yr).map closingRound).flatten ⧺
    [.call (closingMsgFn yr) [.n 4, .n 3] [.n (4 * yr + 5)],
      .atom (.copy (.n (4 * yr + 6)) (.n (closingIn yr + 2))),
      .atom (.copy (.n (4 * yr + 7)) (.n (4 * yr + 5)))]

/-- **`lean_pcs_closing`'s body** at `yr` rounds. -/
def closingBody (yr : ℕ) : List Stmt :=
  closingPre yr ⧺ [.ret [.n (4 * yr + 6), .n (4 * yr + 7)]]

/-- The specializations `lean_pcs_closing__L{yr}`, each with its `yr`. -/
def closingTable : List (ℕ × FnId) :=
  [(1, fn_idx% «lean_pcs_closing__L1»), (2, fn_idx% «lean_pcs_closing__L2»),
    (3, fn_idx% «lean_pcs_closing__L3»), (4, fn_idx% «lean_pcs_closing__L4»),
    (5, fn_idx% «lean_pcs_closing__L5»)]

/-- **Every specialization's core function is its template.** -/
theorem closingTable_ok : ∀ e ∈ closingTable, FnIs e.2 (osParams 5) (closingBody e.1) :=
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_closing__L1», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_closing__L2», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_closing__L3», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_closing__L4», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_closing__L5», rfl, by kernel_rfl⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩

/-- Every specialization has a round, and its evaluation is `fold_final_msg` at its variables. -/
theorem closingTable_msg :
    ∀ e ∈ closingTable, 0 < e.1 ∧ (closingMsgFn e.1, e.1) ∈ foldFinalMsgNames := by decide

/-! ## Soundness -/

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- What round `i` of the body asks of a valuation. -/
def ClosingRoundOk (C : CallRel) (rd : Reader) (σ : Val) (i : ℕ) : Prop :=
  C fn_idx% «plain_round»
      [σ (.n (closingIn i)), σ (.n (closingIn i + 1)), σ (.n (closingIn i + 2))]
      [σ (.n (4 * i + 5)), σ (.n (4 * i + 6)), σ (.n (4 * i + 7)), σ (.n (4 * i + 8))] ∧
    LoadHolds rd (σ (.n 3)) i (σ (.n (4 * i + 8)))

theorem holds_closingRound (i : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (closingRound i) next kret ↔ ClosingRoundOk C rd σ i ∧ next := by
  simp only [closingRound, ClosingRoundOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil, and_assoc]

/-- **The rounds `j ..< j + m`**, from the sponge the pointer at `closingIn j` names: their words
at the cursor, a run of them at zero bits from the claim, its challenges stored from `tail·g^j`,
and the claim's value after them holding the final claim. -/
theorem closingRounds_sound
    (hT : ∀ a r, C fn_idx% «plain_round» a r → MeaningPlainRound rd a r) :
    ∀ (m j : ℕ) (S : KeccakState), PtrOf rd (σ (.n (closingIn j))) S →
      (∀ i, j ≤ i → i < j + m → ClosingRoundOk C rd σ i) →
      ∃ rounds : List (E × E × E), rounds.length = m ∧
        ReadsAt rd (σ (.n (closingIn j + 1))) (foldWords 0 rounds) ∧
        ∃ out, foldRun 0 rounds S (σ (.n (closingIn j + 2))) = some out ∧
          (∀ i < m, LoadHolds rd (σ (.n 3)) (j + i) (out.1.getD i 0)) ∧
          σ (.n (closingIn (j + m) + 2)) = out.2.1
  | 0, j, S, _, _ =>
    ⟨[], rfl, readsAt_nil _ _, _, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), rfl⟩
  | m + 1, j, S, hp, hok => by
    obtain ⟨hcall, hload⟩ := hok j le_rfl (by omega)
    obtain ⟨c0, c2, hrd, p, hst, -, hret⟩ := (hT _ _ hcall).sound hp
    simp only [List.cons.injEq, and_true] at hret
    obtain ⟨e5, e6, e7, e8⟩ := hret
    obtain ⟨rounds, hlen, hreads, out, hrun, hloads, hclaim⟩ :=
      closingRounds_sound hT m (j + 1) _ (by rw [closingIn_succ, e5]; exact hst.ptrOf)
        (fun i h1 h2 ↦ hok i (by omega) (by omega))
    rw [closingIn_succ, show 4 * j + 5 + 1 = 4 * j + 6 by omega, e6] at hreads
    rw [closingIn_succ, show 4 * j + 5 + 2 = 4 * j + 7 by omega, e7] at hrun
    refine ⟨(c0, c2, 0) :: rounds, by rw [List.length_cons, hlen], ?_, _,
      foldRun_cons (foldStep_zero S (c0, c2, 0)) hrun, ?_, ?_⟩
    · exact readsAt_append.mpr ⟨hrd, hreads⟩
    · intro i hi
      rcases i with _ | i
      · rw [← e8]
        exact hload
      · have := hloads i (by omega)
        rwa [show j + 1 + i = j + (i + 1) by ring] at this
    · rw [show j + (m + 1) = j + 1 + m by ring]
      exact hclaim

/-- **What `lean_pcs_closing__L{yr}(fs0, cursor, claim, tail, msg)` establishes**, `fs0` naming the
sponge `S`: `yr` rounds' words at the cursor, their run at zero bits from `S` and the claim, the
challenges at `tail`, `2^yr` words at `msg`; it returns the final claim and the multilinear
polynomial of those words at the challenges. -/
def ClosingOut (yr : ℕ) (rd : Reader) (S : KeccakState) (cur claim tail msg : E)
    (rets : List E) : Prop :=
  ∃ rounds : List (E × E × E), rounds.length = yr ∧ ReadsAt rd cur (foldWords 0 rounds) ∧
    ∃ (as : List E) (claim' : E) (S' : KeccakState),
      foldRun 0 rounds S claim = some (as, claim', S') ∧ ReadsAt rd tail as ∧
        ∃ m : List E, m.length = 2 ^ yr ∧ ReadsAt rd msg m ∧
          rets = [claim', multilinearEval m as]

/-- A function whose body is the template, soundly. -/
theorem closing_sound_of {name : FnId} {yr : ℕ} (hf : FnIs name (osParams 5) (closingBody yr))
    (hm : (closingMsgFn yr, yr) ∈ foldFinalMsgNames) {fs0 cur claim tail msg : E}
    {rets : List E} {S : KeccakState} (hp : PtrOf rd fs0 S)
    (h : coreProgram.Rel rd name [fs0, cur, claim, tail, msg] rets) :
    ClosingOut yr rd S cur claim tail msg rets := by
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  obtain ⟨σ, hargs, hb⟩ := (rel_iff_fnSem hfind _ _).mp h
  rw [hbody, closingBody, closingPre, List.append_assoc, holdsList_append,
    holdsList_range_flatten _ _ (fun i ↦ rfl)] at hb
  obtain ⟨hrounds, htail⟩ := hb
  simp only [List.cons_append, List.nil_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
    List.map_cons, List.map_nil] at htail
  obtain ⟨hmsg, e1, e2, rfl⟩ := htail
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : σ (.n 0) = fs0 ∧ σ (.n 1) = cur ∧ σ (.n 2) = claim ∧
      σ (.n 3) = tail ∧ σ (.n 4) = msg := by
    simpa [hps, osParams, List.range_succ] using hargs
  obtain ⟨rounds, hlen, hreads, out, hrun, hloads, hclaim⟩ :=
    closingRounds_sound (fun a r hc ↦ (plain_round_holds rd a r).mp hc) yr 0 S hp
      (fun i _ hi ↦ ((holds_closingRound i True _).mp (hrounds i (by omega))).1)
  rw [Nat.zero_add] at hclaim
  have htl : ReadsAt rd (σ (.n 3)) out.1 := fun k hk ↦ by
    have := hloads k (by rw [← hlen, ← length_foldRun hrun]; exact hk)
    rwa [Nat.zero_add, List.getD_eq_getElem _ _ hk] at this
  obtain ⟨m, ps, hml, hpsl, hmR, hpsR, hret⟩ := (fold_final_msg_holds _ hm rd _ _).mp hmsg
  obtain rfl : ps = out.1 := readsAt_unique hpsR htl (by rw [hpsl, length_foldRun hrun, hlen])
  simp only [List.cons.injEq, and_true] at hret
  exact ⟨rounds, hlen, hreads, out.1, out.2.1, out.2.2, hrun, htl, m, hml, hmR,
    by rw [e1, e2, hclaim, hret]⟩

/-- **`lean_pcs_closing` is sound**, at every specialization: through a pointer naming `S`, its relation
gives `ClosingOut`. -/
theorem lean_pcs_closing_sound : ∀ e ∈ closingTable, ∀ (rd : Reader) {fs0 cur claim tail msg : E}
    {rets : List E} {S : KeccakState}, PtrOf rd fs0 S →
    coreProgram.Rel rd e.2 [fs0, cur, claim, tail, msg] rets →
      ClosingOut e.1 rd S cur claim tail msg rets :=
  fun e he _ _ _ _ _ _ _ _ hp h ↦
    closing_sound_of (closingTable_ok e he) (closingTable_msg e he).2 hp h

end
end LeanVM.Guest.B1.LeanPcs
