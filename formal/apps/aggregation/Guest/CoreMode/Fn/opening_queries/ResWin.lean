/-
  Guest.CoreMode.Fn.opening_queries.ResWin

  The opening functions' own families, sound on a returning path whose events hold (`winFam_holds`, `oddFam_holds`).
-/

module

public import Guest.CoreMode.Fn.opening_queries.FamDefs
import Guest.CoreMode.Fam.ResExp
import Guest.Functions.Opening.WalkPath
import Guest.CoreMode.HeapCRun
import Guest.Memory.StaticSound
import Guest.Value.FieldBits
import Clean.Circuit.Basic
import Mathlib.Data.List.GetD

/-!
# The opening families on a path

A returning path passes the top-level atoms and calls of its block (`topEvs_on`), those of the arm its selector names
in a top-level `match` (`topArms_on`) and those of the nonzero branch of a top-level `ite` whose guard is not `0`
(`topElse_on`).

* `ownWin_sound`: a run's cell that is a record's window holds `g^e`, `e < 64`, where the records hold pointers to path
  windows (`Functions.QWins`).
* `winFam_holds`: `winFam`'s residual, the run at `prev` holding path windows (`RunWins`).
* `oddFam_holds`: `oddFam`'s residual, from the path alone.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open Common.Parameters (gen)

public section

/-- **The run at `p` holds path windows**, of a path of depth `pd`: window `i`, if read, is `g^e`, `e < 64`. Holds of
`0`, where nothing is read. -/
@[expose] def RunWins (rd : Reader) (pd : ℕ) (p : E) : Prop :=
  ∀ i < Functions.pwN pd, ∀ v, LoadHolds rd p (4 * pd + 2 + i) v → ∃ e < 64, v = gen ^ e

theorem veq_eq {a b : V} (h : veq a b = true) : a = b := by
  unfold veq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- **The events of an outcome** that is not stuck. -/
@[expose] def OutEvs (o : Out) (es : List Ev) : Prop := o = .fall es ∨ ∃ vs, o = .ret es vs

section Walk

variable {σ : Val}

/-! ## The paths of a block -/

/-- A block's first statement falls through to the rest, or returns. -/
theorem walk_cons_evs {s : Stmt} {ss : List Stmt} {es : List Ev} (h : OutEvs (walk σ (s :: ss)) es) :
    (∃ es1 es2, walk1 σ s = .fall es1 ∧ OutEvs (walk σ ss) es2 ∧ es = es1 ++ es2) ∨
      ∃ vs, walk1 σ s = .ret es vs := by
  rw [walk] at h
  cases h1 : walk1 σ s with
  | fall es1 =>
    left
    rw [h1] at h
    cases h2 : walk σ ss with
    | fall es2 =>
      rw [h2] at h
      rcases h with h | ⟨vs, h⟩
      · exact ⟨es1, es2, rfl, Or.inl rfl, (Out.fall.inj h).symm⟩
      · cases h
    | ret es2 vs2 =>
      rw [h2] at h
      rcases h with h | ⟨vs, h⟩
      · cases h
      · exact ⟨es1, es2, rfl, Or.inr ⟨vs2, rfl⟩, (Out.ret.inj h).1.symm⟩
    | stuck =>
      rw [h2] at h
      rcases h with h | ⟨vs, h⟩ <;> cases h
  | ret es' vs' =>
    right
    rw [h1] at h
    rcases h with h | ⟨vs, h⟩
    · cases h
    · obtain ⟨rfl, rfl⟩ := Out.ret.inj h
      exact ⟨_, rfl⟩
  | stuck =>
    rw [h1] at h
    rcases h with h | ⟨vs, h⟩ <;> cases h

/-- A first statement that cannot return falls through to the rest. -/
theorem walk_cons_rest {s : Stmt} {ss : List Stmt} {es : List Ev} (hn : Memory.noRetR s = true)
    (h : OutEvs (walk σ (s :: ss)) es) :
    ∃ es1 es2, walk1 σ s = .fall es1 ∧ OutEvs (walk σ ss) es2 ∧ es = es1 ++ es2 := by
  rcases walk_cons_evs h with h | ⟨vs, h1⟩
  · exact h
  · rcases Memory.walk1_noRet (σ := σ) s (by rw [← Memory.noRetR_eq]; exact hn) with ⟨es1, h1'⟩ | h1' <;>
      rw [h1'] at h1 <;> cases h1

/-- **A path passes its block's top-level atoms and calls.** -/
theorem topEvs_on : ∀ {ss : List Stmt} {es : List Ev}, OutEvs (walk σ ss) es → ∀ e ∈ topEvs ss, e ∈ es
  | [], _, _, e, he => by simp [topEvs] at he
  | s :: ss, es, h, e, he => by
    cases s with
    | atom a =>
      obtain ⟨es1, es2, h1, h2, rfl⟩ := walk_cons_rest (s := .atom a) rfl h
      obtain rfl := Out.fall.inj (h1.symm.trans (by rw [walk1]))
      simp only [topEvs, List.mem_cons] at he
      rcases he with rfl | he
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ (topEvs_on h2 e he)
    | call f args rets =>
      obtain ⟨es1, es2, h1, h2, rfl⟩ := walk_cons_rest (s := .call f args rets) rfl h
      obtain rfl := Out.fall.inj (h1.symm.trans (by rw [walk1]))
      simp only [topEvs, List.mem_cons] at he
      rcases he with rfl | he
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ (topEvs_on h2 e he)
    | _ =>
      simp only [topEvs] at he
      split_ifs at he with hn
      · obtain ⟨es1, es2, -, h2, rfl⟩ := walk_cons_rest hn h
        exact List.mem_append_right _ (topEvs_on h2 e he)
      · cases he

/-- The arm a selector's word `g^(j + c)` names, `j + c < 2^63`, is the one a `match` walks. -/
theorem walkArms_first {x : V} : ∀ (arms : List (List Stmt)) (j c : ℕ), c < arms.length →
    σ x = ofK (addressOfIndex (j + c)) → j + c < 2 ^ 63 → walkArms σ x j arms = walk σ (arms.getD c [])
  | [], _, _, h, _, _ => by simp at h
  | a :: as, j, c, hc, hx, hb => by
    rw [walkArms]
    split_ifs with h
    · have hj : j = j + c := gpow_inj_lt (by omega) hb (h.symm.trans hx)
      obtain rfl : c = 0 := by omega
      rfl
    · rcases Nat.eq_zero_or_pos c with rfl | hpos
      · exact absurd hx h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
        rw [walkArms_first as (j + 1) k (by simpa using hc) (by rw [hx]; congr 2; omega) (by omega)]
        rfl

/-- **A path passes the arm its selector names** in a top-level `match`: the arm's path, its events the path's. -/
theorem topArms_on {x : V} {c : ℕ} (hx : σ x = ofK (addressOfIndex c)) (hc : c < 2 ^ 63) :
    ∀ {ss : List Stmt} {es : List Ev}, OutEvs (walk σ ss) es → ∀ arms ∈ topArms x ss, c < arms.length →
      ∃ es1, OutEvs (walk σ (arms.getD c [])) es1 ∧ ∀ e ∈ es1, e ∈ es
  | [], _, _, arms, ha, _ => by simp [topArms] at ha
  | s :: ss, es, h, arms, ha, hlen => by
    simp only [topArms, List.mem_append] at ha
    rcases ha with ha | ha
    · cases s with
      | match_ y arms' =>
        simp only at ha
        split_ifs at ha with hy
        · obtain rfl := List.mem_singleton.mp ha
          obtain rfl := veq_eq hy
          have hwalk : walk1 σ (.match_ y arms) = walk σ (arms.getD c []) := by
            rw [walk1]
            exact walkArms_first arms 0 c hlen (by rwa [Nat.zero_add]) (by omega)
          rcases walk_cons_evs h with ⟨es1, es2, h1, -, rfl⟩ | ⟨vs, h1⟩
          · exact ⟨es1, Or.inl (hwalk ▸ h1), fun e he ↦ List.mem_append_left _ he⟩
          · exact ⟨es, Or.inr ⟨vs, hwalk ▸ h1⟩, fun e he ↦ he⟩
        · cases ha
      | _ => cases ha
    · split_ifs at ha with hn
      · obtain ⟨es1, es2, -, h2, rfl⟩ := walk_cons_rest hn h
        obtain ⟨es', h', hsub⟩ := topArms_on hx hc h2 arms ha hlen
        exact ⟨es', h', fun e he ↦ List.mem_append_right _ (hsub e he)⟩
      · cases ha

/-- **A path whose guard is not `0` passes the nonzero branch** of a top-level `ite` on it. -/
theorem topElse_on {c : V} (hc : σ c ≠ 0) :
    ∀ {ss : List Stmt} {es : List Ev}, OutEvs (walk σ ss) es → ∀ n ∈ topElse c ss,
      ∃ es1, OutEvs (walk σ n) es1 ∧ ∀ e ∈ es1, e ∈ es
  | [], _, _, n, hn => by simp [topElse] at hn
  | s :: ss, es, h, n, ha => by
    simp only [topElse, List.mem_append] at ha
    rcases ha with ha | ha
    · cases s with
      | ite y z n' =>
        simp only at ha
        split_ifs at ha with hy
        · obtain rfl := List.mem_singleton.mp ha
          obtain rfl := veq_eq hy
          have hwalk : walk1 σ (.ite y z n) = (walk σ n).pre [.inK y] := by rw [walk1]; simp [hc]
          rcases walk_cons_evs h with ⟨es1, es2, h1, -, rfl⟩ | ⟨vs, h1⟩
          · rw [hwalk] at h1
            cases hn : walk σ n with
            | fall e' =>
              rw [hn] at h1
              obtain rfl := Out.fall.inj h1
              exact ⟨e', Or.inl rfl, fun e he ↦ List.mem_append_left _ (List.mem_append_right _ he)⟩
            | ret e' vs' => rw [hn] at h1; cases h1
            | stuck => rw [hn] at h1; cases h1
          · rw [hwalk] at h1
            cases hn : walk σ n with
            | fall e' => rw [hn] at h1; cases h1
            | ret e' vs' =>
              rw [hn] at h1
              obtain ⟨rfl, rfl⟩ := Out.ret.inj h1
              exact ⟨e', Or.inr ⟨_, rfl⟩, fun e he ↦ List.mem_append_right _ he⟩
            | stuck => rw [hn] at h1; cases h1
        · cases ha
      | _ => cases ha
    · split_ifs at ha with hn
      · obtain ⟨es1, es2, -, h2, rfl⟩ := walk_cons_rest hn h
        obtain ⟨es', h', hsub⟩ := topElse_on hc h2 n ha
        exact ⟨es', h', fun e he ↦ List.mem_append_right _ (hsub e he)⟩
      · cases ha

/-! ## A record's windows -/

variable {κ : ℕ} {rd : Reader}

/-- **A record's windows' pointer** (`recPtr`) is the word at `queries·g^(qWins + s)`, `s` at most the last query's
exponent. -/
theorem recPtr_sound (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read) {evs : List Ev}
    (hh : ∀ e ∈ evs, e.Holds rd σ) {queries nLast wp : V} {m : ℕ} (hnl : σ nLast = gen ^ m) (hm : m < 2 ^ 32)
    (h : recPtr evs queries nLast wp = true) :
    ∃ s ≤ m, LoadHolds rd (σ queries) (Functions.qWins + s) (σ wp) := by
  obtain ⟨e1, he1, h1⟩ := List.any_eq_true.mp h
  cases e1 with
  | atom a1 =>
    cases a1 with
    | load d query k =>
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨hd, hk⟩, h2⟩ := h1
      obtain ⟨e2, he2, h3⟩ := List.any_eq_true.mp h2
      cases e2 with
      | atom a2 =>
        cases a2 with
        | mul d' a b =>
          simp only [Bool.and_eq_true] at h3
          obtain ⟨⟨hd', ha⟩, h4⟩ := h3
          obtain ⟨e3, he3, h5⟩ := List.any_eq_true.mp h4
          cases e3 with
          | atom a3 =>
            cases a3 with
            | rangeCheck x y t1 t2 k' =>
              simp only [Bool.and_eq_true] at h5
              have hl : LoadHolds rd (σ query) k (σ d) := hh _ he1
              have hmul : σ d' = σ a * σ b := hh _ he2
              have hrc : LoadHolds rd (σ x) 0 (σ t1) ∧ σ k' = σ x * σ y ∧
                  LoadHolds rd (σ y) 0 (σ t2) := hh _ he3
              rw [veq_eq hd', veq_eq ha] at hmul
              rw [veq_eq h5.1, veq_eq h5.2] at hrc
              rw [veq_eq hd, Nat.eq_of_beq_eq_true hk] at hl
              obtain ⟨s, hs, hxs⟩ := Functions.rangeCheck_lt hκ hrd (c := m + 1) (by omega) hrc (by rw [hnl, ← pow_succ])
              rw [hmul, hxs, Functions.loadHolds_mul_gen_pow, Nat.add_comm] at hl
              exact ⟨s, by omega, hl⟩
            | _ => simp at h5
          | _ => simp at h5
        | _ => simp at h3
      | _ => simp at h3
    | _ => simp at h1
  | _ => simp at h1

/-- **A run's cell that is a record's window** (`ownWin`) holds `g^e`, `e < 64`, where the records below the last
query hold pointers to path windows. -/
theorem ownWin_sound (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read) {evs : List Ev}
    (hh : ∀ e ∈ evs, e.Holds rd σ) {queries nLast p : V} {m pd off i : ℕ} (hnl : σ nLast = gen ^ m) (hm : m < 2 ^ 32)
    (hq : Functions.QWins rd pd (σ queries) (σ nLast)) (hi : i < Functions.pwN pd)
    (h : ownWin evs queries nLast p off i = true) :
    ∀ v, LoadHolds rd (σ p) off v → ∃ e < 64, v = gen ^ e := by
  obtain ⟨e1, he1, h1⟩ := List.any_eq_true.mp h
  cases e1 with
  | atom a1 =>
    cases a1 with
    | frameAddr p' run =>
      simp only [Bool.and_eq_true] at h1
      obtain ⟨hp, h2⟩ := h1
      have hfa : (Atom.frameAddr p' run).Holds rd σ := hh _ he1
      rw [veq_eq hp] at hfa
      cases hrun : run[off]? with
      | none => simp [hrun] at h2
      | some wv =>
        simp only [hrun] at h2
        obtain ⟨e2, he2, h3⟩ := List.any_eq_true.mp h2
        cases e2 with
        | atom a2 =>
          cases a2 with
          | load d wp k =>
            simp only [Bool.and_eq_true] at h3
            obtain ⟨⟨hd, hk⟩, hrec⟩ := h3
            obtain ⟨s, hs, hptr⟩ := recPtr_sound hκ L hrd hh hnl hm hrec
            have hW : Functions.WinsP rd pd (σ wp) := hq m s hnl (by omega) hs _ hptr
            have hld : LoadHolds rd (σ wp) k (σ d) := hh _ he2
            rw [Nat.eq_of_beq_eq_true hk, veq_eq hd] at hld
            intro v hv
            obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hrun
            obtain ⟨e, he, hve⟩ := hW i hi _ hld
            exact ⟨e, he, by rw [hfa.2 off hlt v hv.2, hget, hve, Value.gen_pow_eq_ofK]⟩
          | _ => simp at h3
        | _ => simp at h3
    | _ => simp at h1
  | _ => simp at h1

/-! ## The window family -/

/-- `e(x) < n` for an index `x` that is `w` or `w·g^j`, `w = g^e`. -/
theorem lt_num_of {w j n e : ℕ} (hσ : σ (.n w) = gen ^ e) (h : e + j < n) (hn : n < capE) {x : CIdx}
    (hx : winOf x = some (w, j)) : (CRes.lt x (.num n)).Holds σ := by
  match x, hx with
  | .val w', hx =>
    have hwj : w' = w ∧ 0 = j := by simpa [winOf] using hx
    rw [hwj.1]
    refine ⟨e, n, ?_, rep_const hn, by omega⟩
    simp only [idxC, valW_baseC, vw, hσ, Value.gen_pow_eq_ofK]
    exact rep_of (lt_trans (by omega) hn)
  | .mono ⟨[(w', 1)], j'⟩, hx =>
    have hwj : w' = w ∧ j' = j := by simpa [winOf] using hx
    rw [hwj.1, hwj.2]
    refine ⟨e + j, n, ?_, rep_const hn, h⟩
    simp only [idxC, CCell.valW, prodW, vw, pow_one, mul_one, hσ, Value.gen_pow_eq_ofK]
    rw [Exec.ofK_gpow_mul]
    exact rep_of (lt_trans h hn)

/-- **A window read through `prev` or a frame run** under an arm `c` of a top-level `match` whose selector is
`g^c` is `g^e`, `e < 64`: the arm's load at a path window's offset, which the path passes. -/
theorem winLoad_holds (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read) {fn : Fn} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) {pd q nl prev m w t c : ℕ}
    (hnl : σ (.n nl) = gen ^ m) (hm : m < 2 ^ 32) (hq : Functions.QWins rd pd (σ (.n q)) (σ (.n nl)))
    (hprev : RunWins rd pd (σ (.n prev))) (hσt : σ (.n t) = ofK (addressOfIndex c)) (hc : c < capE)
    {arms : List (List Stmt)} (harms : arms ∈ topArms (.n t) fn.body) {ev : Ev}
    (h : (match ev with
      | .atom (.load d p off) => veq d (.n w) && Nat.ble (winAt pd) off &&
          Nat.blt off (winAt pd + pd / 6) &&
          (veq p (.n prev) || ownWin (topEvs fn.body) (.n q) (.n nl) p off (off - winAt pd))
      | _ => false) = true) (hev : ev ∈ topEvs (arms.getD c [])) :
    ∃ e < 64, σ (.n w) = gen ^ e := by
  have hlen : c < arms.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at hev
    simp [topEvs] at hev
  have hbody : OutEvs (walk σ fn.body) es := Or.inr ⟨vs, hw⟩
  obtain ⟨es1, harm, hsub⟩ := topArms_on hσt (lt_trans hc (by unfold capE; norm_num)) hbody arms harms hlen
  have hevh := hh _ (hsub _ (topEvs_on harm _ hev))
  cases ev with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      obtain ⟨⟨⟨hd, hlo⟩, hhi⟩, hp⟩ := h
      obtain rfl := veq_eq hd
      have hld : LoadHolds rd (σ p) off (σ (.n w)) := hevh
      have hi : off - winAt pd < Functions.pwN pd := by unfold Functions.pwN; omega
      rcases hp with hp | hp
      · obtain rfl := veq_eq hp
        have hoff : 4 * pd + 2 + (off - winAt pd) = off := by unfold winAt at hlo ⊢; omega
        exact hprev _ hi _ (by rw [hoff]; exact hld)
      · exact ownWin_sound hκ L hrd (fun e he ↦ hh e (topEvs_on hbody e he)) hnl hm hq hi hp _ hld
    | _ => simp at h
  | _ => simp at h

/-- **`winFam`'s residual holds** on a returning path whose events hold, over records holding pointers to path
windows below the last query `g^m`, the run at `prev` holding path windows. -/
theorem winFam_holds (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read) {fn : Fn} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) {pd q nl prev m : ℕ}
    (hnl : σ (.n nl) = gen ^ m) (hm : m < 2 ^ 32) (hq : Functions.QWins rd pd (σ (.n q)) (σ (.n nl)))
    (hprev : RunWins rd pd (σ (.n prev))) {r : CRes} (h : winFam pd q nl prev fn r = true) : r.Holds σ := by
  match r, h with
  | .under g (.lt x (.num n)), h =>
    cases hx : winOf x with
    | none => simp [winFam, hx] at h
    | some wj =>
      obtain ⟨w, j⟩ := wj
      simp only [winFam, hx, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      obtain ⟨⟨hjn, hn⟩, hany⟩ := h
      show (∀ c ∈ g, c.Holds σ) → (CRes.lt x (.num n)).Holds σ
      intro hg
      obtain ⟨cnd, hcnd, hany⟩ := List.any_eq_true.mp hany
      cases cnd with
      | arm t c =>
        simp only [Bool.and_eq_true, Nat.blt_eq] at hany
        obtain ⟨hc, hany⟩ := hany
        obtain ⟨arms, harms, hany⟩ := List.any_eq_true.mp hany
        obtain ⟨ev, hev, hany⟩ := List.any_eq_true.mp hany
        obtain ⟨e, he, hσw⟩ := winLoad_holds hκ L hrd hw hh hnl hm hq hprev (hg _ hcnd) hc harms hany hev
        exact lt_num_of hσw (by omega) hn hx
      | _ => simp at hany
  | .under _ (.lt _ (.val _)), h => simp [winFam] at h
  | .under _ (.lt _ (.mono _)), h => simp [winFam] at h
  | .under _ (.nz _), h => simp [winFam] at h
  | .under _ (.sub _ _), h => simp [winFam] at h
  | .under _ (.subR _ _), h => simp [winFam] at h
  | .under _ (.under _ _), h => simp [winFam] at h
  | .under _ (.subP _ _), h => simp [winFam] at h
  | .lt _ _, h => simp [winFam] at h
  | .nz _, h => simp [winFam] at h
  | .sub _ _, h => simp [winFam] at h
  | .subR _ _, h => simp [winFam] at h
  | .subP _ _, h => simp [winFam] at h

/-! ## The parity -/

theorem constPow_sound {evs : List Ev} (hh : ∀ e ∈ evs, e.Holds rd σ) {k : V} {e : ℕ}
    (h : constPow evs k e = true) : σ k = ofK (addressOfIndex e) := by
  unfold constPow at h
  obtain ⟨e1, he1, h⟩ := List.any_eq_true.mp h
  split at h
  · rename_i d w
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain rfl := veq_eq h.1
    have hc : σ d = w := hh _ he1
    rw [hc, EndExec.powOf1_sound h.2]
  · cases h

/-- **The parity's bound** (`oddBound`) on a returning path whose events hold, where the conditions do. -/
theorem oddBound_sound {body : List Stmt} {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) {odd m : ℕ} {g : List CCond} (h : oddBound odd body g = some m)
    (hg : ∀ c ∈ g, c.Holds σ) : ∃ e < m, σ (.n odd) = ofK (addressOfIndex e) := by
  unfold oddBound at h
  obtain ⟨cnd, hcnd, h⟩ := List.exists_of_findSome?_eq_some h
  have hbody : OutEvs (walk σ body) es := Or.inr ⟨vs, hw⟩
  have htop : ∀ e ∈ topEvs body, e.Holds rd σ := fun e he ↦ hh e (topEvs_on hbody e he)
  split at h
  · rename_i c
    split_ifs at h with hgd
    obtain rfl := Option.some.inj h
    have hc0 : σ (.n c) = 0 := hg _ hcnd
    unfold isGuard at hgd
    obtain ⟨e1, he1, hgd⟩ := List.any_eq_true.mp hgd
    split at hgd
    · rename_i d a b
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hgd
      obtain ⟨hd, hab⟩ := hgd
      obtain rfl := veq_eq hd
      have hadd : σ (.n c) = σ a + σ b := htop _ he1
      rw [hc0] at hadd
      refine ⟨0, by norm_num, ?_⟩
      rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · obtain rfl := veq_eq ha
        exact (Value.e_add_eq_zero_iff.mp hadd.symm).trans (constPow_sound htop hb)
      · obtain rfl := veq_eq hb
        exact (Value.e_add_eq_zero_iff.mp hadd.symm).symm.trans (constPow_sound htop ha)
    · cases hgd
  · rename_i c
    split_ifs at h with hgd
    obtain rfl := Option.some.inj h
    have hc0 : σ (.n c) ≠ 0 := hg _ hcnd
    obtain ⟨n, hn, hp⟩ := List.any_eq_true.mp hgd
    obtain ⟨es1, hes1, hsub⟩ := topElse_on hc0 hbody n hn
    have htopn : ∀ e ∈ topEvs n, e.Holds rd σ := fun e he ↦ hh e (hsub e (topEvs_on hes1 e he))
    unfold pinsG at hp
    obtain ⟨e1, he1, hp⟩ := List.any_eq_true.mp hp
    split at hp
    · rename_i a b
      simp only [Bool.and_eq_true] at hp
      obtain rfl := veq_eq hp.1
      have hae : σ (.n odd) + σ b = 0 := htopn _ he1
      exact ⟨1, by norm_num, (Value.e_add_eq_zero_iff.mp hae).trans (constPow_sound htopn hp.2)⟩
    · cases hp
  · cases h

/-- **`oddRes`' residual holds** where `odd`'s word is `g^e`, `e < m`. -/
theorem oddRes_holds {odd m e : ℕ} (hσ : σ (.n odd) = ofK (addressOfIndex e)) (he : e < m) {r : CRes}
    (h : oddRes odd m r = true) : r.Holds σ := by
  unfold oddRes at h
  split at h
  · rename_i x n
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨hx, hmn⟩, hn⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true hx
    refine ⟨e, n, ?_, rep_const hn, by omega⟩
    simp only [idxC, valW_baseC, vw, hσ]
    exact rep_of (lt_trans (by omega) hn)
  · rename_i a b o cs
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    rcases h with ⟨ha, hall⟩ | ⟨hb, hall⟩
    · obtain rfl := Nat.eq_of_beq_eq_true ha
      refine ⟨_, by simpa using hall e he, ?_⟩
      simp only [CCell.addrW, CCell.valW, prodW, vw, pow_one, mul_one, hσ]
      rw [← Exec.ofK_gpow_mul o e]
      ring_nf
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      refine ⟨_, by simpa using hall e he, ?_⟩
      simp only [CCell.addrW, CCell.valW, prodW, vw, pow_one, mul_one, hσ]
      rw [mul_assoc, Exec.ofK_gpow_mul, Nat.add_comm e o]
  · cases h

/-- **`oddFam`'s residual holds** on a returning path whose events hold. -/
theorem oddFam_holds {fn : Fn} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) {odd : ℕ} {r : CRes} (h : oddFam odd fn r = true) : r.Holds σ := by
  unfold oddFam at h
  split at h
  · rename_i g r'
    split at h
    · rename_i m hm
      show (∀ c ∈ g, c.Holds σ) → r'.Holds σ
      intro hg
      obtain ⟨e, he, hσ⟩ := oddBound_sound hw hh hm hg
      exact oddRes_holds hσ he h
    · cases h
  · cases h

end Walk

end

end LeanVM.Guest.CoreMode.Own.opening_queries
