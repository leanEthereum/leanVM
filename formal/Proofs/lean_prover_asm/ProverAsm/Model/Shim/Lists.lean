module

public import ProverAsm.Model.Shim.Hints
public import Mathlib.Data.List.Forall2

/-!
# The shim decodes the statement's hint lists and streams

The loops of `decode` on the records the statement's encoding writes: the `pc` check
(`checkPcs_ok`), each `pc`'s run of hint records as one list (`groupHints_okOr`, through
`decodeHints_okOr`), the names, and the streams with their entries and values
(`decodeStreams_okOr`).
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Arithmetization
open ProverAsm.Model.Execute ProverAsm.Statement

@[expose] public section

/-! ## `AllPairs` -/

theorem allPairs_iff_forall₂ {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β} :
    AllPairs r as bs ↔ List.Forall₂ r as bs := by
  rw [List.forall₂_iff_get]
  unfold AllPairs
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi hi' ↦ h2 i hi hi'⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi hi' ↦ h2 i hi hi'⟩⟩

/-! ## A list's hints -/

/-- The hints of one `pc` and their records. -/
def HintRecs (names : List String) (pc : Nat) (recs : List (List Nat)) (hs : List Exec.Hint) :
    Prop :=
  List.Forall₂ (fun rec h ↦ HintRec names rec pc h) recs hs

/-- A record's `pc` is its first word. -/
theorem HintRec.pc {names : List String} {rec : List Nat} {pc : Nat} {h : Exec.Hint}
    (hr : HintRec names rec pc h) : rec.getD 0 0 = pc := by
  obtain ⟨p, -, -, -, rfl⟩ := hr; rfl

/-- **A list's records decode** to its hints, their sizes consumed. -/
theorem decodeHints_okOr {names : List String} {pc : Nat} :
    ∀ {recs : List (List Nat)} {hs : List Exec.Hint}, HintRecs names pc recs hs →
      (∀ h ∈ hs, ProverAsm.Statement.Hint.Shaped h) → (∀ s ∈ hs.flatMap hintArmSizes, s < 2 ^ 32) →
      ∀ rest, OkOr (decodeHints names recs (hs.flatMap hintArmSizes ++ rest))
        (hs.map RHint.ofExec, rest)
  | [], [], .nil, _, _, rest => OkOr.pure _
  | rec :: recs, h :: hs, .cons hr hrs, hsh, harm, rest => by
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons]
    refine (decodeHint_rec hr (hsh h (by simp)) (fun s hs' ↦ harm s (by simp [hs'])) _).bind ?_
    refine (decodeHints_okOr hrs (fun h' hh ↦ hsh h' (by simp [hh]))
      (fun s hs' ↦ harm s (by simp [hs'])) rest).bind ?_
    exact OkOr.pure _

/-! ## The hints, `pc` by `pc` -/

/-- The records of the hints `hl`, a `pc` and a hint each. -/
def AllHintRecs (names : List String) (recs : List (List Nat)) (hl : List (Nat × Exec.Hint)) : Prop :=
  List.Forall₂ (fun rec e ↦ HintRec names rec e.1 e.2) recs hl

/-- `hintList` of one list: its hints at its `pc`. -/
theorem hintList_cons (e : Nat × List Exec.Hint) (hs : List (Nat × List Exec.Hint)) :
    hintList (e :: hs) = e.2.map (e.1, ·) ++ hintList hs := rfl

/-- The records of a run at one `pc`, taken while their `pc` is it. -/
private theorem takeWhile_runs {pc : Nat} :
    ∀ (a b : List (List Nat)), (∀ r ∈ a, r.getD 0 0 = pc) →
      (∀ r, b.head? = some r → r.getD 0 0 ≠ pc) →
      (a ++ b).takeWhile (·.getD 0 0 == pc) = a
  | [], [], _, _ => rfl
  | [], r :: b, _, hb => by
    rw [List.nil_append, List.takeWhile_cons, ite_eq_right (by rw [beq_iff_eq]; exact hb r rfl)]
  | r :: a, b, ha, hb => by
    rw [List.cons_append, List.takeWhile_cons, ite_eq_left (by rw [beq_iff_eq]; exact ha r (by simp)),
      takeWhile_runs a b (fun r' hr' ↦ ha r' (by simp [hr'])) hb]

/-- A list's records are at its `pc`. -/
theorem HintRecs.pc {names : List String} {pc : Nat} :
    ∀ {recs : List (List Nat)} {hs : List Exec.Hint}, HintRecs names pc recs hs →
      ∀ r ∈ recs, r.getD 0 0 = pc
  | [], [], .nil, _, h => by simp at h
  | _ :: _, _ :: _, .cons hr hrs, r, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact HintRec.pc hr
    · exact HintRecs.pc hrs r h

/-- The first of the records is at a `pc` of the hints. -/
theorem AllHintRecs.head {names : List String} {recs : List (List Nat)}
    {hl : List (Nat × Exec.Hint)} (h : AllHintRecs names recs hl) :
    ∀ r, recs.head? = some r → ∃ q ∈ hl, r.getD 0 0 = q.1 := by
  intro r hr
  cases h with
  | nil => cases hr
  | cons hrh _ => cases hr; exact ⟨_, List.mem_cons_self, HintRec.pc hrh⟩

/-- A hint of the lists is at a list's `pc`. -/
theorem mem_hintList {hs : List (Nat × List Exec.Hint)} {q : Nat × Exec.Hint}
    (h : q ∈ hintList hs) : ∃ e ∈ hs, q.1 = e.1 := by
  unfold hintList at h
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp h
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
  exact ⟨e, he, rfl⟩

/-- A list's sizes come first among the sizes of the lists. -/
theorem arms_cons (e : Nat × List Exec.Hint) (hs : List (Nat × List Exec.Hint)) :
    (hintList (e :: hs)).flatMap (hintArmSizes ·.2) =
      e.2.flatMap hintArmSizes ++ (hintList hs).flatMap (hintArmSizes ·.2) := by
  rw [hintList_cons, List.flatMap_append, List.flatMap_map]

/-- **The hints group into their lists**: each `pc`'s run of records, decoded, inserted into the
map after the lists before it. -/
theorem groupHints_okOr {names : List String} :
    ∀ (hs : List (Nat × List Exec.Hint)) (m : List (Nat × List RHint)) (recs : List (List Nat))
      (fuel : Nat) (rest : List Nat),
      (hs.map (·.1)).Pairwise (· < ·) → (∀ e ∈ hs, e.2 ≠ []) →
      (∀ k ∈ m, ∀ e ∈ hs, k.1 < e.1) → AllHintRecs names recs (hintList hs) →
      recs.length ≤ fuel → (∀ e ∈ hintList hs, ProverAsm.Statement.Hint.Shaped e.2) →
      (∀ s ∈ (hintList hs).flatMap (hintArmSizes ·.2), s < 2 ^ 32) →
      OkOr (groupHints names m recs ((hintList hs).flatMap (hintArmSizes ·.2) ++ rest) fuel)
        (m ++ hs.map fun e ↦ (e.1, e.2.map RHint.ofExec), rest)
  | [], m, recs, fuel, rest, _, _, _, hr, _, _, _ => by
    have : recs = [] := by unfold AllHintRecs hintList at hr; simpa using hr
    subst this
    cases fuel <;>
      (simp only [groupHints, hintList, List.flatMap_nil, List.nil_append, List.map_nil,
        List.append_nil]; exact OkOr.pure _)
  | e :: hs, m, recs, fuel, rest, hpw, hne, hm, hr, hfuel, hsh, harm => by
    obtain ⟨pc, hl⟩ := e
    have hne' : hl ≠ [] := hne (pc, hl) (by simp)
    rw [List.map_cons, List.pairwise_cons] at hpw
    unfold AllHintRecs at hr
    rw [hintList_cons] at hr
    -- The records split at the list's end: its own, then the later lists'.
    have hA := List.forall₂_take_append _ _ _ hr
    have hB := List.forall₂_drop_append _ _ _ hr
    rw [List.length_map] at hA hB
    dsimp only at hA hB
    have hAl : HintRecs names pc (recs.take hl.length) hl :=
      (List.forall₂_map_right_iff (f := fun x ↦ (pc, x))).mp hA
    have hApc : ∀ r ∈ recs.take hl.length, r.getD 0 0 = pc := HintRecs.pc hAl
    have hBpc : ∀ r, (recs.drop hl.length).head? = some r → r.getD 0 0 ≠ pc := by
      intro r hr'
      obtain ⟨q, hq, hrq⟩ := AllHintRecs.head hB r hr'
      obtain ⟨e', he', heq⟩ := mem_hintList hq
      have := hpw.1 _ (List.mem_map_of_mem he')
      dsimp only at this
      rw [hrq, heq]; omega
    -- The run is the list's records, at least one.
    have hlen : hl.length ≤ recs.length := by
      have := hr.length_eq; simp at this; omega
    have hrun : recs.takeWhile (·.getD 0 0 == pc) = recs.take hl.length := by
      conv_lhs => rw [← List.take_append_drop hl.length recs]
      exact takeWhile_runs _ _ hApc hBpc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
      have := List.length_pos_of_ne_nil hne'; omega⟩
    cases recs with
    | nil => exact absurd (List.length_eq_zero_iff.mp (by simpa using hlen)) hne'
    | cons first tl =>
      have hfirst : first.getD 0 0 = pc :=
        hApc first (List.mem_of_mem_head? (by
          cases hl with
          | nil => exact absurd rfl hne'
          | cons _ _ => rfl))
      simp only [groupHints]
      rw [hfirst, hrun, List.length_take, Nat.min_eq_left hlen]
      have hrest : (hintList ((pc, hl) :: hs)).flatMap (hintArmSizes ·.2) ++ rest =
          hl.flatMap hintArmSizes ++ ((hintList hs).flatMap (hintArmSizes ·.2) ++ rest) := by
        rw [arms_cons, List.append_assoc]
      rw [hrest]
      refine OkOr.reserve.bind ?_
      refine (decodeHints_okOr hAl (fun h hh ↦ hsh (pc, h)
          (by rw [hintList_cons]; exact List.mem_append_left _ (List.mem_map_of_mem hh)))
        (fun s hs' ↦ harm s (by rw [arms_cons]; exact List.mem_append_left _ hs'))
        _).bind ?_
      have hins : insertList m pc (hl.map RHint.ofExec) = m ++ [(pc, hl.map RHint.ofExec)] := by
        unfold insertList
        rw [List.filter_eq_self.mpr fun k hk ↦ by
          have := hm k hk (pc, hl) (by simp); simp; omega]
      rw [hins]
      have := groupHints_okOr hs (m ++ [(pc, hl.map RHint.ofExec)]) _ f rest hpw.2
        (fun e he ↦ hne e (by simp [he]))
        (fun k hk e he ↦ by
          rcases List.mem_append.mp hk with hk | hk
          · exact hm k hk e (by simp [he])
          · simp at hk; subst hk; exact hpw.1 _ (List.mem_map_of_mem he))
        hB (by simp at hfuel ⊢; have := List.length_pos_of_ne_nil hne'; omega)
        (fun e he ↦ hsh e (by rw [hintList_cons]; exact List.mem_append_right _ he))
        (fun s hs' ↦ harm s (by rw [arms_cons]; exact List.mem_append_right _ hs'))
      simpa using this

/-! ## The `pc` check -/

/-- **The `pc` check passes** on records whose `pc`s lie inside the program and do not descend. -/
theorem checkPcs_ok (len : Nat) : ∀ (recs : List (List Nat)) (last : Option Nat) (cnt : Nat),
    (∀ r ∈ recs, r.getD 0 0 < len) → (recs.map (·.getD 0 0)).Pairwise (· ≤ ·) →
    (∀ l, last = some l → ∀ r ∈ recs, l ≤ r.getD 0 0) →
    ∃ n, checkPcs len recs last cnt = Pure.pure n
  | [], _, cnt, _, _, _ => ⟨cnt, rfl⟩
  | r :: recs, last, cnt, hlt, hpw, hlast => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    obtain ⟨n, hn⟩ := checkPcs_ok len recs (some (r.getD 0 0))
      (cnt + if last = some (r.getD 0 0) then 0 else 1) (fun r' hr' ↦ hlt r' (by simp [hr']))
      hpw.2 (fun l hl r' hr' ↦ by cases hl; exact hpw.1 _ (List.mem_map_of_mem hr'))
    refine ⟨n, ?_⟩
    have h1 : ¬ len ≤ r.getD 0 0 := by have := hlt r (by simp); omega
    rw [checkPcs]
    cases last with
    | none =>
      generalize r.getD 0 0 = pc at h1 hn
      simp [h1]
      simpa using hn
    | some l =>
      have h2 : ¬ r.getD 0 0 < l := by have := hlast l rfl r (by simp); omega
      generalize r.getD 0 0 = pc at h1 h2 hn
      simp [h1, h2]
      simpa using hn

/-! ## Streams -/

/-- **A stream's entries decode** from their value counts and values. -/
theorem decodeEntries_okOr : ∀ (es : List (List E)) (rest : List (List Nat)),
    OkOr (decodeEntries (es.map List.length) (es.flatten.map limbWords ++ rest)) (es, rest)
  | [], rest => OkOr.pure _
  | e :: es, rest => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.append_assoc]
    have hl : (e.map limbWords).length = e.length := List.length_map _
    unfold decodeEntries
    rw [ite_eq_right (by rw [List.length_append, hl]; omega)]
    beta_reduce
    refine OkOr.reserve.bind ?_
    rw [List.take_left' hl, List.drop_left' hl, List.map_map]
    have he : List.map (eOf ∘ limbWords) e = e := by
      conv_rhs => rw [← List.map_id e]
      exact List.map_congr_left fun x _ ↦ eOf_limbWords x
    rw [he]
    exact (decodeEntries_okOr es rest).bind (OkOr.pure _)

/-- **The streams decode** from their records, entries' value counts and values. -/
theorem decodeStreams_okOr (names : List String) :
    ∀ (recs : List (Nat × Nat)) (ss : List (String × List (List E))) (eRest : List Nat)
      (vRest : List (List Nat)),
      List.Forall₂ (fun r s ↦ names[r.1]? = some s.1 ∧ r.2 = s.2.length) recs ss →
      OkOr (decodeStreams names recs (ss.flatMap (·.2.map List.length) ++ eRest)
          ((ss.flatMap (·.2.flatten)).map limbWords ++ vRest)) (ss, eRest, vRest)
  | [], [], eRest, vRest, .nil => OkOr.pure _
  | (i, n) :: recs, (name, es) :: ss, eRest, vRest, .cons ⟨hname, hn⟩ hrs => by
    dsimp only at hname hn
    subst hn
    simp only [List.flatMap_cons, List.map_append, List.append_assoc]
    unfold decodeStreams
    have hl : (es.map List.length).length = es.length := List.length_map _
    rw [nameAt_eq hname]
    refine (OkOr.reserve_pure _).bind ?_
    rw [ite_eq_right (by rw [List.length_append, hl]; omega)]
    beta_reduce
    refine OkOr.reserve.bind ?_
    rw [List.take_left' hl, List.drop_left' hl]
    refine (decodeEntries_okOr es _).bind ?_
    exact (decodeStreams_okOr names recs ss eRest vRest hrs).bind (OkOr.pure _)

end

end ProverAsm.Model.Shim
