/-
  LeanVM.Guest.WalkKnown

  The cut obligations (`CutsKnown`) of the functions that assume the records' windows
  (`opening_queries`' specializations and loops, `opening_first`, `level_queries`), from their
  certificates' decided check (`qwOk`), and of the functions that pass the window table on
  (`passOk`).
-/

module

public import LeanVM.Guest.Sound
public import LeanVM.Guest.WalkKnownDefs
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The walks' obligations

A walk opens the query a hinted slot names: `query = queries·slot`, `slot` range checked against
`n_last`, and dispatches on the path windows it reads through the record's pointer
`wins = query[g^qWins]`. The certificates' generator hands each such window's bound on at a cut
(`knownIf`: the word at `fp[wins]·g^i`, if read, is `g^e`, `e < 64`), and the records' windows
(`QWins`, `WalkWindows.lean`) at the calls on the way from `open_stacked` (`sems`: `qwTag pd` on
`[queries, n_last]`; `lqTag n pd` on `level_queries`' `queries`, its `n_last` the constant `g^n`).

`qw_cutsKnown`: `CutsKnown j` from the decided check `qwOk j pd` (`WalkKnownDefs.lean`), which
reads the certificate and the core IR and names no template:

* `holdsList_flatD`: a block of atoms, calls, dispatches and matches of atoms that holds holds
  statement by statement (`StmtOkD`);
* `qwTrip_sound`: a window bound follows from the record's product, the slot's range check and
  the pointer's load before the cut, by the records' windows the function assumes;
* `lqTup_sound`: `level_queries`' tuple at its call of `opening_queries`.

`pass_cutsKnown`: `CutsKnown j` from `passOk j`, for a function whose cuts hand on only tuples it
assumes itself: the leanPCS opening's functions, which pass the window table (`tagTabs`) from
`main`'s raw loop down to `level_positions`.

The instances are in `WalkOqAll.lean`, `WalkLqAll.lean` and `WalkPcsAll.lean`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.B1 LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The tags -/

theorem semRel_lt {t : ℕ} (ht : t < 2 ^ 31) (rd : Reader) (ws : List E) :
    SemRel glob t rd ws ↔ SemRel0 glob t rd ws := by
  unfold SemRel
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- A tag `2 ≤ t < 2^21` is a walk tag. -/
theorem semRel0_walk {t : ℕ} (ht : 2 ≤ t) (hl : t < 2 ^ 21)
    (rd : Reader) (ws : List E) : SemRel0 glob t rd ws ↔ walkSem t rd ws := by
  have hT : t ≠ tagTabs := by rw [show tagTabs = 2 ^ 21 from rfl]; omega
  unfold SemRel0
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold tagNe; omega))]
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  change (if n + 2 = tagTabs then B1.WinTabs rd (ws.getD 0 0)
    else if 2 ^ 21 ≤ n + 2 then lqSem (n + 2) rd ws else walkSem (n + 2) rd ws) ↔ _
  rw [ite_eq_right_of_eq_false _ _ (eq_false hT),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- **The records' tag**: `QWins` on `[queries, n_last]`. -/
theorem semRel0_qw {pd : ℕ} (hpd : pd < 64) (rd : Reader) (ws : List E) :
    SemRel0 glob (qwTag pd) rd ws ↔ QWins rd pd (ws.getD 0 0) (ws.getD 1 0) := by
  rw [semRel0_walk (t := qwTag pd) (by unfold qwTag; omega) (by unfold qwTag; omega)]
  unfold walkSem qwTag
  rw [Nat.add_sub_cancel_left]

theorem semRel_qw {pd : ℕ} (hpd : pd < 64) (rd : Reader) (ws : List E) :
    SemRel glob (qwTag pd) rd ws ↔ QWins rd pd (ws.getD 0 0) (ws.getD 1 0) := by
  rw [semRel_lt (t := qwTag pd) (by unfold qwTag; omega), semRel0_qw hpd]

/-- **`level_queries`' tag**: `QWins` on its `queries`, at `n_last = g^n`. -/
theorem semRel_lq {n pd : ℕ} (hpd : pd < 64) (hn : n < 992) (rd : Reader) (ws : List E) :
    SemRel glob (lqTag n pd) rd ws ↔ QWins rd pd (ws.getD 0 0) (gen ^ n) := by
  have hlt : lqTag n pd < 2 ^ 26 := by unfold lqTag qwTag; omega
  have hge : 2 ^ 21 < lqTag n pd := by unfold lqTag qwTag; omega
  unfold SemRel SemRel0
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold tagNe; omega))]
  obtain ⟨m, hm⟩ : ∃ m, lqTag n pd = m + 2 := ⟨lqTag n pd - 2, by omega⟩
  change globSem (lqTag n pd) rd ws ↔ _
  rw [hm]
  change (if m + 2 = tagTabs then B1.WinTabs rd (ws.getD 0 0)
    else if 2 ^ 21 ≤ m + 2 then lqSem (m + 2) rd ws else walkSem (m + 2) rd ws) ↔ _
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold tagTabs; omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ← hm]
  obtain ⟨e1, e2⟩ := lqTag_decode (n := n) hpd
  unfold lqSem
  rw [e1, e2]
  unfold qwTag
  rw [Nat.add_sub_cancel_left]

/-! ## The certificates' cells -/

theorem valG_n {κ : ℕ} (L : MemoryImage κ) (fp : K) (C : Cert) (v : ℕ) :
    valG L fp C (.n v) = wd L fp (C.locs.getD v 0) := rfl

theorem getD_map_lt {f : ℕ → E} {l : List ℕ} {i : ℕ} (h : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem cutAt_mem {C : Cert} {i : ℕ} (hi : i ≤ C.cuts.length) (h0 : 0 < i) : C.cutAt i ∈ C.cuts := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hc : C.cutAt (i + 1) = C.cuts[i]'(by omega) := by
    simp only [Cert.cutAt]
    exact nth_eq _
  rw [hc]
  exact List.getElem_mem _


/-- A conditional tag on the immediate `l` at position `k < 8`: the relation holds if the `k`-th
word is `l`'s. -/
theorem semRel_impK {t : ℕ} (ht : t < 2 ^ 32) {k : ℕ} (hk : k < 8) (l : ℕ) (rd : Reader) (ws : List E) :
    SemRel glob (impTag t k l) rd ws ↔
      (ws.getD k 0 = OffsetInstruction.immediateWord l 0 0 → SemRel0 glob t rd ws) := by
  have e0 : impTag t k l / 2 ^ 32 = 1 + k + 8 * l := by
    unfold impTag
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ht, Nat.zero_add]
  have e1 : impPos (impTag t k l) = k := by unfold impPos; rw [e0]; omega
  have e2 : impImm (impTag t k l) = l := by unfold impImm; rw [e0]; omega
  have e3 : impBase (impTag t k l) = t := by
    unfold impBase impTag
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  unfold SemRel
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by unfold impTag; omega)), e1, e2, e3]

/-- The immediate of the word `g^e`. -/
theorem imm_gpow {l e : ℕ} (h : isGPow l e = true) : OffsetInstruction.immediateWord l 0 0 = gen ^ e := by
  have he : e < 1048576 := by
    simp only [isGPow, Bool.and_eq_true, Nat.blt_eq] at h
    exact h.1
  rw [imm_of_ofBits (isGPow_sound h), gpowK_eq (lt_trans he (by unfold u128Bound; norm_num)),
    ← gen_pow_eq_ofK]

/-- Bounds read once, each of which holds. -/
theorem memIf_once {κ : ℕ} {L : MemoryImage κ} {fp : K} {knownIf : List (ℕ × ℕ × ℕ)}
    (h : ∀ m ∈ knownIf, m.2.1 < 2 ^ 32 ∧ ∀ v, LoadHolds L.read (wd L fp m.1) m.2.1 v →
      ∃ e < m.2.2, v = ofK (addressOfIndex e)) : MemIf L fp knownIf := by
  intro m hm q v hq hv
  obtain ⟨hs, hw⟩ := h m hm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hq hv
  subst hq
  exact hw v hv

/-! ## Flat blocks with dispatches -/

section Flat

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- A statement's relation, a dispatch's or a match's at its selector's arm. -/
def StmtOkD (C : CallRel) (rd : Reader) (σ : Val) : Stmt → Prop
  | .atom a => a.Holds rd σ
  | .call f args rets => C f (args.map σ) (rets.map σ)
  | .callIf c f args => IsInK (σ c) ∧ (σ c ≠ 0 → C f (args.map σ) [])
  | .dispatch x fs args rets => ∃ (j : ℕ) (h : j < fs.length), σ x = ofK (addressOfIndex j) ∧
      C fs[j] (args.map σ) (rets.map σ)
  | .match_ x arms => ∃ (j : ℕ) (h : j < arms.length), σ x = ofK (addressOfIndex j) ∧
      ∀ a, .atom a ∈ arms[j] → a.Holds rd σ
  | _ => True

/-- A block of atoms that holds: its atoms, then `next`. -/
theorem holdsList_atomsD : ∀ (ss : List Stmt), (ss.all fun | .atom _ => true | _ => false) = true →
    ∀ (next : Prop) (kret : List E → Prop), Stmt.HoldsList C rd σ ss next kret →
      (∀ a, .atom a ∈ ss → a.Holds rd σ) ∧ next
  | [], _, _, _, h => ⟨fun _ ha ↦ absurd ha (by simp), h⟩
  | s :: ss, hf, next, kret, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    obtain ⟨hs, hf⟩ := hf
    match s, hs with
    | .atom b, _ =>
      obtain ⟨hb, ht⟩ := h
      obtain ⟨hall, hn⟩ := holdsList_atomsD ss hf next kret ht
      refine ⟨fun a ha ↦ ?_, hn⟩
      rcases List.mem_cons.mp ha with h' | h'
      · cases h'; exact hb
      · exact hall a h'

/-- Arms of atoms that hold from arm `j`: some arm `j + i` at `x = g^(j + i)`, its atoms, then
`next`. -/
theorem holdsArms_atomsD {x : V} : ∀ (j : ℕ) (arms : List (List Stmt)),
    (arms.all fun a ↦ a.all fun | .atom _ => true | _ => false) = true → ∀ (next : Prop)
    (kret : List E → Prop), Stmt.HoldsArms C rd σ x j arms next kret →
      (∃ (i : ℕ) (h : i < arms.length), σ x = ofK (addressOfIndex (j + i)) ∧
        ∀ a, .atom a ∈ arms[i] → a.Holds rd σ) ∧ next
  | _, [], _, _, _, h => absurd h (by simp [Stmt.HoldsArms])
  | j, a :: as, hf, next, kret, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    rcases h with ⟨hx, ha⟩ | h
    · obtain ⟨hall, hn⟩ := holdsList_atomsD a hf.1 next kret ha
      exact ⟨⟨0, by simp, by simpa using hx, hall⟩, hn⟩
    · obtain ⟨⟨i, hi, hx, hall⟩, hn⟩ := holdsArms_atomsD (j + 1) as hf.2 next kret h
      exact ⟨⟨i + 1, by simpa using hi, by rw [hx]; congr 2; omega, hall⟩, hn⟩

/-- **A block of atoms, calls and dispatches holds** statement by statement. -/
theorem holdsList_flatD : ∀ (ss : List Stmt), ss.all flatD = true → ∀ (next : Prop)
    (kret : List E → Prop), Stmt.HoldsList C rd σ ss next kret → (∀ s ∈ ss, StmtOkD C rd σ s) ∧ next
  | [], _, _, _, h => ⟨fun _ hs ↦ absurd hs (by simp), h⟩
  | s :: ss, hf, next, kret, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    obtain ⟨hs, hf⟩ := hf
    have key : StmtOkD C rd σ s ∧ Stmt.HoldsList C rd σ ss next kret := by
      match s, hs with
      | .atom a, _ => exact h
      | .call f args rets, _ => exact h
      | .callIf c f args, _ => exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      | .dispatch x fs args rets, _ => exact h
      | .match_ x arms, hs' =>
        obtain ⟨⟨i, hi, hx, hall⟩, hn⟩ := holdsArms_atomsD 0 arms hs' _ kret h
        exact ⟨⟨i, hi, by simpa using hx, hall⟩, hn⟩
    obtain ⟨hk, ht⟩ := key
    obtain ⟨hall, hn⟩ := holdsList_flatD ss hf next kret ht
    refine ⟨fun t ht' ↦ ?_, hn⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact hk
    · exact hall t ht'

/-- Every statement before `start` holds (one past the body a `ret`, which says nothing). -/
theorem okAt {body : List Stmt} {start i : ℕ} (h : ∀ s ∈ body.take start, StmtOkD C rd σ s)
    (hi : i < start) : StmtOkD C rd σ (stmtAt body i) := by
  unfold stmtAt
  by_cases hl : i < body.length
  · rw [List.getD_eq_getElem _ _ hl]
    exact h _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
  · rw [List.getD_eq_default _ _ (by omega)]
    trivial

end Flat

/-! ## The window bounds -/

section Bounds

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {C : Cert} {pre : List Stmt} {pd : ℕ}

theorem valG_idx {a b : V} (h : a.idx = b.idx) : valG L fp C a = valG L fp C b := by
  unfold valG
  rw [h]

/-- A slot `rcIn` accepts is `g^e`, the word it is checked against `g^(e + e')`. -/
theorem rcIn_sound (h1 : 1 ≤ κ) (hκ : κ ≤ 32)
    (hall : ∀ s ∈ pre, StmtOkD (coreProgram.Rel L.read) L.read (valG L fp C) s) {s : V} {nc : ℕ}
    (h : rcIn C pre s nc = true) :
    ∃ e e', e < 2 ^ 32 ∧ e' < 2 ^ 32 ∧ valG L fp C s = gen ^ e ∧ wd L fp nc = gen ^ (e + e') := by
  obtain ⟨s1, hs1, h1'⟩ := List.any_eq_true.mp h
  match s1, h1' with
  | .atom (.rangeCheck x y t1 t2 k), h1' =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1'
    obtain ⟨hx, hk⟩ := h1'
    obtain ⟨e, e', he, he', hxe, hke⟩ := Digest.rc_sound ⟨κ, h1, hκ, L, rfl⟩ (hall _ hs1)
    exact ⟨e, e', he, he', (valG_idx hx).symm.trans hxe, by rw [← hk]; exact hke⟩

/-- **A record `recIn` accepts** is `t·g^e`, the records below `g^(e + e')` at `t` holding
pointers to path windows. -/
theorem recIn_sound (h1 : 1 ≤ κ) (hκ : κ ≤ 32) (hpd : pd < 64)
    (hall : ∀ s ∈ pre, StmtOkD (coreProgram.Rel L.read) L.read (valG L fp C) s)
    (hsem : SemHolds glob L fp C.sem) {q : V} (h : recIn C pre pd q = true) :
    ∃ (t : E) (e e' : ℕ), e < 2 ^ 32 ∧ e' < 2 ^ 32 ∧ valG L fp C q = t * gen ^ e ∧
      QWins L.read pd t (gen ^ (e + e')) := by
  obtain ⟨s1, hs1, h1'⟩ := List.any_eq_true.mp h
  match s1, h1' with
  | .atom (.mul d a b), h1' =>
    simp only [Bool.and_eq_true, Nat.beq_eq, List.any_eq_true, Bool.or_eq_true] at h1'
    obtain ⟨hd, u, hu, ⟨htag, hlen⟩, hab⟩ := h1'
    have hm : valG L fp C d = valG L fp C a * valG L fp C b := hall _ hs1
    have hQ := hsem u hu
    rw [htag, semRel_qw hpd, getD_map_lt (by omega), getD_map_lt (by omega)] at hQ
    rcases hab with ⟨ha, hr⟩ | ⟨hb, hr⟩
    · obtain ⟨e, e', he, he', hs, hk⟩ := rcIn_sound h1 hκ hall hr
      rw [← ha, hk] at hQ
      exact ⟨valG L fp C a, e, e', he, he', by rw [← valG_idx hd, hm, hs], hQ⟩
    · obtain ⟨e, e', he, he', hs, hk⟩ := rcIn_sound h1 hκ hall hr
      rw [← hb, hk] at hQ
      exact ⟨valG L fp C b, e, e', he, he', by rw [← valG_idx hd, hm, hs, mul_comm], hQ⟩

/-- **A window bound `qwTripOk` accepts holds**: the pointer in its cell is the window pointer
of a record below `n_last`, whose path windows are below `64`. -/
theorem qwTrip_sound (h1 : 1 ≤ κ) (hκ : κ ≤ 32) (hpd : pd < 64)
    (hall : ∀ s ∈ pre, StmtOkD (coreProgram.Rel L.read) L.read (valG L fp C) s)
    (hsem : SemHolds glob L fp C.sem) {m : ℕ × ℕ × ℕ} (h : qwTripOk C pre pd m = true) :
    m.2.1 < 2 ^ 32 ∧ ∀ v, LoadHolds L.read (wd L fp m.1) m.2.1 v →
      ∃ e < m.2.2, v = ofK (addressOfIndex e) := by
  simp only [qwTripOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨hi, hn⟩, h⟩ := h
  obtain ⟨s1, hs1, h1'⟩ := List.any_eq_true.mp h
  match s1, h1' with
  | .atom (.load w q off), h1' =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1'
    obtain ⟨⟨hoff, hw⟩, hrec⟩ := h1'
    subst hoff
    have hld : LoadHolds L.read (valG L fp C q) qWins (valG L fp C w) := hall _ hs1
    obtain ⟨t, e, e', he, he', hq, hQ⟩ := recIn_sound h1 hκ hpd hall hsem hrec
    rw [hq, loadHolds_mul_gen_pow, Nat.add_comm] at hld
    have hW : WinsP L.read pd (wd L fp m.1) := by
      rw [← hw]
      exact hQ (e + e') e rfl (by omega) (by omega) _ hld
    refine ⟨by unfold pwN at hi; omega, fun v hv ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := hW _ hi v hv
    exact ⟨k, by omega, rfl⟩

/-- **A tuple `lqTupOk` accepts holds**: the records' windows at `n_last`, if `n_last` is the
`g^n` the function assumes them at. -/
theorem lqTup_sound (hpd : pd < 64) (hsem : SemHolds glob L fp C.sem) {t : ℕ × List ℕ}
    (h : lqTupOk C pd t = true) : SemRel glob t.1 L.read (t.2.map (wd L fp)) := by
  simp only [lqTupOk, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ht, hlen⟩, u, hu, ⟨⟨hu1, hn⟩, hg⟩, hu2⟩ := h
  generalize lqN u.1 = n at hu1 hn hg
  generalize impImm t.1 = l at ht hg
  have hQ := hsem u hu
  rw [hu1, semRel_lq hpd hn, hu2] at hQ
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at hQ
  rw [ht, semRel_impK (t := qwTag pd) (k := 1) (by unfold qwTag; omega) (by decide), semRel0_qw hpd,
    getD_map_lt (by omega), getD_map_lt (by omega)]
  intro hx
  rw [hx, imm_gpow hg]
  exact hQ

end Bounds

/-! ## The obligations -/

/-- **The cut obligations of a function assuming the records' windows**, from its certificate's
check against the core IR. -/
theorem qw_cutsKnown {j pd : ℕ} (hpd : pd < 64) (hok : qwOk j pd = true) : CutsKnown j := by
  intro κ L h16 h32 fp _ hsem i hi h0 hl
  have h1 : 1 ≤ κ := by unfold minLogMem at h16; omega
  have hκ : κ ≤ 32 := by unfold maxLogMem at h32; omega
  unfold qwOk at hok
  have hc := List.all_eq_true.mp hok _ (cutAt_mem hi h0)
  simp only [qwCutOk, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at hc
  obtain ⟨⟨hkn, hsm⟩, hki⟩ := hc
  refine ⟨by rw [hkn]; intro _ h; simp at h, ?_, fun t ht ↦ ?_⟩
  · rcases hki with hki | ⟨hflat, htr⟩
    · rw [hki]
      intro _ h
      simp at h
    · have hall := (holdsList_flatD _ (List.all_eq_true.mpr hflat) _ _ hl).1
      exact memIf_once fun m hm ↦ qwTrip_sound h1 hκ hpd hall hsem (htr m hm)
  · rcases hsm t ht with h | h
    · exact hsem t (List.contains_iff_mem.mp h)
    · exact lqTup_sound hpd hsem h

/-- **The cut obligations of a function that passes its tuples on**, from its certificate's check:
each tuple a cut hands on is one the function assumes, on the same cells. -/
theorem pass_cutsKnown {j : ℕ} (hok : passOk j = true) : CutsKnown j := by
  intro κ L _ _ fp _ hsem i hi h0 _
  unfold passOk at hok
  have hc := List.all_eq_true.mp hok _ (cutAt_mem hi h0)
  simp only [passCutOk, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hc
  obtain ⟨⟨hkn, hki⟩, hsm⟩ := hc
  refine ⟨by rw [hkn]; intro _ h; simp at h, by rw [hki]; intro _ h; simp at h, fun t ht ↦ ?_⟩
  have hin := hsm t ht
  unfold semHas at hin
  obtain ⟨u, hu, he⟩ := List.any_eq_true.mp hin
  simp only [Bool.and_eq_true, Nat.beq_eq] at he
  obtain rfl : u = t := Prod.ext he.1 (cellsEqb_eq he.2)
  exact hsem u hu

end
end LeanVM.Guest.End
