/-
  LeanVM.Guest.B1.Pcs.Closing

  B1 for `pcs_closing`: the closing sumcheck of leanPCS's final level, soundly and completely.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRun
public import LeanVM.Guest.B1.Fs.PlainRound
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `pcs_closing`

`pcs_closing(fs0, cursor, claim, tail, yr)` (`guests/lean_ethereum.py`) runs the closing sumcheck
over the final polynomial's `yr` variables: `yr` calls of `plain_round`, each on the sponge, the
cursor and the claim the one before returned, its challenge stored at `tail·g^j`; it returns the
last sponge and claim. One specialization a `yr`, `1 ≤ yr ≤ PCS_YR_CAP`.

* `closingBody yr`: its body, a template over `yr` (`closingTable_ok`, the kernel's check of the
  specializations).
* `ClosingOut yr rd S cur claim tail rets`: what a call establishes through a pointer naming `S`:
  the rounds' words at the cursor, a run of them at zero bits (`foldRun 0`, a run of
  `sumcheck _ 3`, `closing_runsTo`), its challenges at `tail`, the returned pointer naming the
  state left.
* **`pcs_closing_sound`**: every specialization's relation gives `ClosingOut`.
* `ClosingHeld`, the rounds' honest memory; **`pcs_closing_complete`**: on it, every
  specialization's relation holds.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve)
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

/-! ## The body -/

/-- Round `j` of `pcs_closing`: `plain_round` on the sponge, the cursor and the claim at the values
`4j`, `4j + 1`, `4j + 2`, its returns at `4j + 4 .. 4j + 7`, the challenge stored at
`tail·g^j`. -/
def closingRound (j : ℕ) : List Stmt :=
  [.call fn_idx% «plain_round» [.n (4 * j), .n (4 * j + 1), .n (4 * j + 2)]
      [.n (4 * j + 4), .n (4 * j + 5), .n (4 * j + 6), .n (4 * j + 7)],
    .atom (.load (.n (4 * j + 7)) (.n 3) j)]

/-- **`pcs_closing`'s body** at `yr` rounds: the rounds, then the last sponge and claim
returned. -/
def closingBody (yr : ℕ) : List Stmt :=
  ((List.range yr).map closingRound).flatten ⧺
    [.atom (.copy (.n (4 * yr + 4)) (.n (4 * yr))),
      .atom (.copy (.n (4 * yr + 5)) (.n (4 * yr + 2))),
      .ret [.n (4 * yr + 4), .n (4 * yr + 5)]]

/-- The specializations `pcs_closing__L{yr}`, each with its `yr`. -/
def closingTable : List (ℕ × FnId) :=
  [(1, fn_idx% «pcs_closing__L1»), (2, fn_idx% «pcs_closing__L2»),
    (3, fn_idx% «pcs_closing__L3»), (4, fn_idx% «pcs_closing__L4»),
    (5, fn_idx% «pcs_closing__L5»)]

/-- **Every specialization's core function is its template.** -/
theorem closingTable_ok : ∀ e ∈ closingTable, FnIs e.2 (osParams 4) (closingBody e.1) :=
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_closing__L1», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_closing__L2», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_closing__L3», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_closing__L4», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_closing__L5», rfl, by kernel_rfl⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩

/-! ## Soundness -/

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- What round `i` of the body asks of a valuation. -/
def ClosingRoundOk (C : CallRel) (rd : Reader) (σ : Val) (i : ℕ) : Prop :=
  C fn_idx% «plain_round» [σ (.n (4 * i)), σ (.n (4 * i + 1)), σ (.n (4 * i + 2))]
      [σ (.n (4 * i + 4)), σ (.n (4 * i + 5)), σ (.n (4 * i + 6)), σ (.n (4 * i + 7))] ∧
    LoadHolds rd (σ (.n 3)) i (σ (.n (4 * i + 7)))

theorem holds_closingRound (i : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (closingRound i) next kret ↔ ClosingRoundOk C rd σ i ∧ next := by
  simp only [closingRound, ClosingRoundOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil, and_assoc]

/-- **The rounds `j ..< j + m`**, from the sponge the pointer at `4j` names: their words at the
cursor, a run of them at zero bits from the claim, its challenges stored from `tail·g^j`, and the
values after them holding the state left and the final claim. -/
theorem closingRounds_sound
    (hT : ∀ a r, C fn_idx% «plain_round» a r → MeaningPlainRound rd a r) :
    ∀ (m j : ℕ) (S : KeccakState), PtrOf rd (σ (.n (4 * j))) S →
      (∀ i, j ≤ i → i < j + m → ClosingRoundOk C rd σ i) →
      ∃ rounds : List (E × E × E), rounds.length = m ∧
        ReadsAt rd (σ (.n (4 * j + 1))) (foldWords 0 rounds) ∧
        ∃ out, foldRun 0 rounds S (σ (.n (4 * j + 2))) = some out ∧
          (∀ i < m, LoadHolds rd (σ (.n 3)) (j + i) (out.1.getD i 0)) ∧
          PtrOf rd (σ (.n (4 * (j + m)))) out.2.2 ∧ σ (.n (4 * (j + m) + 2)) = out.2.1
  | 0, j, S, hp, _ =>
    ⟨[], rfl, readsAt_nil _ _, _, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), hp, rfl⟩
  | m + 1, j, S, hp, hok => by
    obtain ⟨hcall, hload⟩ := hok j le_rfl (by omega)
    obtain ⟨c0, c2, hrd, p, hst, -, hret⟩ := (hT _ _ hcall).sound hp
    simp only [List.cons.injEq, and_true] at hret
    obtain ⟨e4, e5, e6, e7⟩ := hret
    have hj : 4 * (j + 1) = 4 * j + 4 := by ring
    obtain ⟨rounds, hlen, hreads, out, hrun, hloads, hptr, hclaim⟩ :=
      closingRounds_sound hT m (j + 1) _ (by rw [hj, e4]; exact hst.ptrOf)
        (fun i h1 h2 ↦ hok i (by omega) (by omega))
    rw [show 4 * (j + 1) + 1 = 4 * j + 5 by ring, e5] at hreads
    rw [show 4 * (j + 1) + 2 = 4 * j + 6 by ring, e6] at hrun
    refine ⟨(c0, c2, 0) :: rounds, by rw [List.length_cons, hlen], ?_, _,
      foldRun_cons (foldStep_zero S (c0, c2, 0)) hrun, ?_, ?_, ?_⟩
    · exact readsAt_append.mpr ⟨hrd, hreads⟩
    · intro i hi
      rcases i with _ | i
      · rw [← e7]
        exact hload
      · have := hloads i (by omega)
        rwa [show j + 1 + i = j + (i + 1) by ring] at this
    · rw [show j + (m + 1) = j + 1 + m by ring]
      exact hptr
    · rw [show j + (m + 1) = j + 1 + m by ring]
      exact hclaim

/-- **What `pcs_closing__L{yr}(fs0, cursor, claim, tail)` establishes**, `fs0` naming the sponge
`S`: `yr` rounds' words at the cursor, their run at zero bits from `S` and the claim, the
challenges at `tail`; it returns a pointer naming the state left and the final claim. -/
def ClosingOut (yr : ℕ) (rd : Reader) (S : KeccakState) (cur claim tail : E) (rets : List E) :
    Prop :=
  ∃ rounds : List (E × E × E), rounds.length = yr ∧ ReadsAt rd cur (foldWords 0 rounds) ∧
    ∃ (as : List E) (claim' : E) (S' : KeccakState),
      foldRun 0 rounds S claim = some (as, claim', S') ∧ ReadsAt rd tail as ∧
        ∃ p, PtrOf rd p S' ∧ rets = [p, claim']

/-- A function whose body is the template, soundly. -/
theorem closing_sound_of {name : FnId} {yr : ℕ} (hf : FnIs name (osParams 4) (closingBody yr))
    {fs0 cur claim tail : E} {rets : List E} {S : KeccakState} (hp : PtrOf rd fs0 S)
    (h : coreProgram.Rel rd name [fs0, cur, claim, tail] rets) :
    ClosingOut yr rd S cur claim tail rets := by
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  obtain ⟨σ, hargs, hb⟩ := (rel_iff_fnSem hfind _ _).mp h
  rw [hbody, closingBody, holdsList_append, holdsList_range_flatten _ _ (fun i ↦ rfl)] at hb
  obtain ⟨hrounds, htail⟩ := hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at htail
  obtain ⟨e1, e2, rfl⟩ := htail
  obtain ⟨rfl, rfl, rfl, rfl⟩ : σ (.n 0) = fs0 ∧ σ (.n 1) = cur ∧ σ (.n 2) = claim ∧
      σ (.n 3) = tail := by
    simpa [hps, osParams, List.range_succ] using hargs
  obtain ⟨rounds, hlen, hreads, out, hrun, hloads, hptr, hclaim⟩ :=
    closingRounds_sound (fun a r hc ↦ (plain_round_holds rd a r).mp hc) yr 0 S hp
      (fun i _ hi ↦ ((holds_closingRound i True _).mp (hrounds i (by omega))).1)
  rw [Nat.zero_add] at hptr hclaim
  refine ⟨rounds, hlen, hreads, out.1, out.2.1, out.2.2, hrun, fun k hk ↦ ?_, _, hptr, ?_⟩
  · have := hloads k (by rw [← hlen, ← length_foldRun hrun]; exact hk)
    rwa [Nat.zero_add, List.getD_eq_getElem _ _ hk] at this
  · rw [e1, e2, hclaim]

/-- **`pcs_closing` is sound**, at every specialization: through a pointer naming `S`, its relation
gives `ClosingOut`. -/
theorem pcs_closing_sound : ∀ e ∈ closingTable, ∀ (rd : Reader) {fs0 cur claim tail : E}
    {rets : List E} {S : KeccakState}, PtrOf rd fs0 S →
    coreProgram.Rel rd e.2 [fs0, cur, claim, tail] rets →
      ClosingOut e.1 rd S cur claim tail rets :=
  fun e he _ _ _ _ _ _ _ hp h ↦ closing_sound_of (closingTable_ok e he) hp h

/-! ## Completeness -/

/-- **The honest memory of the closing rounds from round `j`**, the sponge's pointer `fs` holding
the capacity of `S`: each round's two words at the cursor, its challenge at `tail·g^j`, and a
pointer to a run of the state it leaves, which the next round reads; `p` and `claim'` are the last
pointer and claim. -/
def ClosingHeld (rd : Reader) (tail : E) :
    ℕ → List (E × E × E) → E → E → E → KeccakState → E → E → Prop
  | _, [], fs, _, claim, _, p, claim' => p = fs ∧ claim' = claim
  | j, r :: rest, fs, cur, claim, S, p, claim' =>
    PtrAt rd fs S ∧ ReadsAt rd cur [r.1, r.2.1] ∧
      LoadHolds rd tail j ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1 ∧
      ∃ fs', StateAt rd fs' ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.2.state ∧
        ClosingHeld rd tail (j + 1) rest fs' (cur * gen ^ 2)
          (r.1 + ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1 *
            (claim + (1 + ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1) * r.2.1))
          ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.2.state p claim'

/-- An honest memory's last claim is the one the rounds' run returns. -/
theorem ClosingHeld.run {tail : E} :
    ∀ {rounds : List (E × E × E)} {j : ℕ} {fs cur claim : E} {S : KeccakState} {p claim' : E},
      ClosingHeld rd tail j rounds fs cur claim S p claim' →
      ∃ out, foldRun 0 rounds S claim = some out ∧ claim' = out.2.1
  | [], _, _, _, claim, S, _, _, h => ⟨([], claim, S), rfl, h.2⟩
  | r :: _, _, _, _, _, S, _, _, ⟨_, _, _, _, _, h⟩ => by
    obtain ⟨out, hrun, hc⟩ := ClosingHeld.run h
    exact ⟨_, foldRun_cons (foldStep_zero S r) hrun, hc⟩

/-- **The rounds from round `j` hold on an honest memory**, of a valuation extending `σ`, whose
values `4j`, `4j + 1`, `4j + 2` hold the sponge, the cursor and the claim. -/
theorem closingRounds_complete
    (hT : ∀ a r, MeaningPlainRound rd a r → C fn_idx% «plain_round» a r) {tail : E} :
    ∀ (rounds : List (E × E × E)) (j : ℕ) (σ : Val) {fs cur claim : E} {S : KeccakState}
      {p claim' : E}, σ (.n (4 * j)) = fs → σ (.n (4 * j + 1)) = cur →
      σ (.n (4 * j + 2)) = claim → σ (.n 3) = tail →
      ClosingHeld rd tail j rounds fs cur claim S p claim' →
      ∃ σ' : Val, (∀ k < 4 * j + 4, σ' (.n k) = σ (.n k)) ∧
        (∀ i, j ≤ i → i < j + rounds.length → ClosingRoundOk C rd σ' i) ∧
        σ' (.n (4 * (j + rounds.length))) = p ∧ σ' (.n (4 * (j + rounds.length) + 2)) = claim'
  | [], j, σ, _, _, _, _, _, _, h0, _, h2, _, h =>
    ⟨σ, fun _ _ ↦ rfl, fun i h1 h2 ↦ absurd h2 (by simp; omega), by rw [h.1]; exact h0,
      by rw [h.2]; exact h2⟩
  | r :: rest, j, σ, fs, cur, claim, S, p, claim', h0, h1, h2, h3,
      ⟨hptr, hreads, hload, fs', hst, h⟩ => by
    set c := ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1 with hc
    set σ1 := setl σ (4 * j + 4) [fs', cur * gen ^ 2, r.1 + c * (claim + (1 + c) * r.2.1), c]
      with hσ1
    have low : ∀ k < 4 * j + 4, σ1 (.n k) = σ (.n k) := fun k hk ↦ set_n_lt hk
    have hi : ∀ i < 4, σ1 (.n (4 * j + 4 + i)) =
        [fs', cur * gen ^ 2, r.1 + c * (claim + (1 + c) * r.2.1), c].getD i 0 := fun i hi ↦ by
      rw [hσ1, setl, set_n_in (Nat.le_add_right _ _) (by simp; omega), Nat.add_sub_cancel_left]
    obtain ⟨σ', hlow, hok, hp, hcl⟩ := closingRounds_complete hT rest (j + 1) σ1
      (show σ1 (.n (4 * (j + 1))) = fs' from hi 0 (by omega))
      (show σ1 (.n (4 * (j + 1) + 1)) = cur * gen ^ 2 from hi 1 (by omega))
      (show σ1 (.n (4 * (j + 1) + 2)) = _ from hi 2 (by omega))
      (by rw [low 3 (by omega)]; exact h3) h
    refine ⟨σ', fun k hk ↦ by rw [hlow k (by omega), low k hk], fun i hji hi' ↦ ?_,
      by rw [List.length_cons, show j + (rest.length + 1) = j + 1 + rest.length by ring]; exact hp,
      by rw [List.length_cons, show j + (rest.length + 1) = j + 1 + rest.length by ring]
         exact hcl⟩
    rcases Nat.eq_or_lt_of_le hji with rfl | hlt
    · refine ⟨?_, ?_⟩
      · rw [hlow (4 * j) (by omega), hlow (4 * j + 1) (by omega), hlow (4 * j + 2) (by omega),
          hlow (4 * j + 4) (by omega), hlow (4 * j + 5) (by omega), hlow (4 * j + 6) (by omega),
          hlow (4 * j + 7) (by omega), low (4 * j) (by omega), low (4 * j + 1) (by omega),
          low (4 * j + 2) (by omega), h0, h1, h2, hi 0 (by omega),
          show σ1 (.n (4 * j + 5)) = _ from hi 1 (by omega),
          show σ1 (.n (4 * j + 6)) = _ from hi 2 (by omega),
          show σ1 (.n (4 * j + 7)) = _ from hi 3 (by omega)]
        exact hT _ _ (meaningPlainRound_of hreads hptr hst)
      · rw [hlow 3 (by omega), hlow (4 * j + 7) (by omega), low 3 (by omega), h3,
          show σ1 (.n (4 * j + 7)) = _ from hi 3 (by omega)]
        exact hload
    · exact hok i (by omega) (by rw [List.length_cons] at hi'; omega)

/-- A function whose body is the template, completely. -/
theorem closing_complete_of {name : FnId} {yr : ℕ} (hf : FnIs name (osParams 4) (closingBody yr))
    {fs0 cur claim tail p claim' : E} {S : KeccakState} {rounds : List (E × E × E)}
    (hl : rounds.length = yr) (h : ClosingHeld rd tail 0 rounds fs0 cur claim S p claim') :
    coreProgram.Rel rd name [fs0, cur, claim, tail] [p, claim'] := by
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  obtain ⟨σ', hlow, hok, hp, hcl⟩ := closingRounds_complete
    (fun a r hm ↦ (plain_round_holds rd a r).mpr hm) rounds 0
    (Val.ofArgs [fs0, cur, claim, tail]) rfl rfl rfl rfl h
  rw [Nat.zero_add, hl] at hp hcl
  rw [rel_iff_fnSem hfind]
  unfold Fn.Sem
  rw [hps, hbody, closingBody]
  have up : ∀ k < 4 * yr + 4, setl σ' (4 * yr + 4) [p, claim'] (.n k) = σ' (.n k) :=
    fun k hk ↦ set_n_lt hk
  have e4 : setl σ' (4 * yr + 4) [p, claim'] (.n (4 * yr + 4)) = p := by
    rw [setl, set_n_in le_rfl (by simp), Nat.sub_self]
    rfl
  have e5 : setl σ' (4 * yr + 4) [p, claim'] (.n (4 * yr + 5)) = claim' := by
    rw [setl, set_n_in (by omega) (by simp), show 4 * yr + 5 - (4 * yr + 4) = 1 by omega]
    rfl
  refine ⟨setl σ' (4 * yr + 4) [p, claim'], ?_, ?_⟩
  · show [_, _, _, _] = _
    rw [up 0 (by omega), up 1 (by omega), up 2 (by omega), up 3 (by omega), hlow 0 (by omega),
      hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega)]
    rfl
  · rw [holdsList_append, holdsList_range_flatten _ _ (fun i ↦ rfl)]
    refine ⟨fun i hi ↦ (holds_closingRound i True _).mpr ⟨?_, trivial⟩, ?_⟩
    · have hr := hok i (Nat.zero_le i) (by omega)
      unfold ClosingRoundOk at hr ⊢
      rw [up (4 * i) (by omega), up (4 * i + 1) (by omega), up (4 * i + 2) (by omega),
        up (4 * i + 4) (by omega), up (4 * i + 5) (by omega), up (4 * i + 6) (by omega),
        up (4 * i + 7) (by omega), up 3 (by omega)]
      exact hr
    · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
      exact ⟨by rw [e4, up (4 * yr) (by omega), hp],
        by rw [e5, up (4 * yr + 2) (by omega), hcl], by rw [e4, e5]⟩

/-- **`pcs_closing` is complete**, at every specialization: on a memory holding the rounds' honest
words, challenges and states (`ClosingHeld`), its relation returns the last pointer and the last
claim, the one `foldRun 0` returns (`ClosingHeld.run`). -/
theorem pcs_closing_complete : ∀ e ∈ closingTable, ∀ (rd : Reader) {fs0 cur claim tail p claim' : E}
    {S : KeccakState} {rounds : List (E × E × E)}, rounds.length = e.1 →
    ClosingHeld rd tail 0 rounds fs0 cur claim S p claim' →
      coreProgram.Rel rd e.2 [fs0, cur, claim, tail] [p, claim'] :=
  fun e he _ _ _ _ _ _ _ _ _ hl h ↦ closing_complete_of (closingTable_ok e he) hl h

end
end LeanVM.Guest.B1.Pcs
