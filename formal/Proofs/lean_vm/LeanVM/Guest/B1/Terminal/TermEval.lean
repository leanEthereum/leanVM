/-
  LeanVM.Guest.B1.Terminal.TermEval

  `check_opening_terminal`'s head, selectors and tail on their evaluated valuation: every
  statement holds, every load lies in a region, and the values the terminal's check uses.
-/

module

public import LeanVM.Guest.B1.Terminal.ClaimsComplete
public import LeanVM.Guest.B1.Terminal.TermKids
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Terminal.Layout
import LeanVM.Guest.Data.ValNames.check_opening_terminal
public import LeanVM.Guest.Data.NameStrings
import Mathlib.Data.List.GetD

/-!
# The head, the selectors and the tail, evaluated

The oracle `termW b0 outs`: the buffers at `b0`, `b0 + 35`, `b0 + 70`, `b0 + 105`, and the
callees' results `outs` (`selector_tables`' at `sel_eq`, column `c`'s selector at `selV c`, the ring
switch's weight). On a valuation satisfying the evaluator's equations (`GoodS`):
`head_complete`, `sel_complete`, `tail_complete`, as `zrT_complete` for the claims.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol.Verifier hiding gpow
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The trivial call relation (the callees' relations come from their placement). -/
abbrev TrivC : CallRel := fun _ _ _ => True

/-- The committed column whose selector's value is `i`, if any. -/
def selOfV (i : ℕ) : Option ℕ := (List.range Tables.nCommittedCols).find? fun c => selV c == i

theorem selOfV_selV_all : (List.range Tables.nCommittedCols).all (fun c => selOfV (selV c) == some c) =
    true := by native_decide

theorem selOfV_selV {c : ℕ} (hc : c < Tables.nCommittedCols) : selOfV (selV c) = some c := by
  have := List.all_eq_true.mp selOfV_selV_all c (List.mem_range.mpr hc)
  simpa using this

/-- The selectors' values lie past `sel_eq` and below the claims. -/
theorem selV_bounds : ∀ c < Tables.nCommittedCols,
    val% «check_opening_terminal» "sel_eq" < selV c ∧ selV c < claimsStart := by
  native_decide

/-- The claims' values lie below the tail's. -/
theorem claims_below_tail : claimsStart + 2 < val% «check_opening_terminal» "s23#0" ∧
    val% «check_opening_terminal» "s23#0" < val% «check_opening_terminal» "ood_chain" := by
  native_decide

/-- **The oracle of `check_opening_terminal`'s evaluation**: its buffers, its callees' results. -/
noncomputable def termW (b0 : ℕ) (outs : List (List E × Main.Layout)) : ℕ → E := fun i =>
  if i = val% «check_opening_terminal» "zeta_eq_chain" then ofK (addressOfIndex b0) else
  if i = val% «check_opening_terminal» "chi_eq_chain" then ofK (addressOfIndex (b0 + 35)) else
  if i = val% «check_opening_terminal» "pi_chain" then ofK (addressOfIndex (b0 + 70)) else
  if i = val% «check_opening_terminal» "ood_chain" then ofK (addressOfIndex (b0 + 105)) else
  if i = val% «check_opening_terminal» "sel_eq" then (stRes outs).1.getD 0 0 else
  if i = val% «check_opening_terminal» "s23#0" then (outs.getD (Tables.nCommittedCols + 4) ([], [])).1.getD 0 0 else
  match selOfV i with
  | some c => (outs.getD (4 + c) ([], [])).1.getD 0 0
  | none => 0

theorem termW_sel (b0 : ℕ) (outs : List (List E × Main.Layout)) {c : ℕ}
    (hc : c < Tables.nCommittedCols) :
    termW b0 outs (selV c) = (outs.getD (4 + c) ([], [])).1.getD 0 0 := by
  obtain ⟨h1, h2⟩ := selV_bounds c hc
  have h3 := claims_below_tail
  simp only [termW]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
    ite_neg' (by omega), ite_neg' (by omega), selOfV_selV hc]

variable {rd : Reader} {S : List Atom} {σ : Val} {R : ℕ → Prop}

theorem good_hint_alloc {w : ℕ → E} {d n : ℕ} (h : GoodS rd S w σ (.atom (.hint (.alloc (.n d) n)))) :
    σ (.n d) = w d := h

theorem good_rets {w : ℕ → E} {s : Stmt} (h : GoodS rd S w σ s) :
    match s with
    | .call _ _ rets | .dispatch _ _ _ rets => ∀ v ∈ rets, σ v = w v.idx
    | _ => True := by
  cases s <;> first | exact h | trivial

/-! ## The head -/

/-- **The head, completely**: the chains' buffers, the slot points, the public input's chain (its
first two words stored, its loop, its value at `g^m`), the base `kappa_base`, the selector
tables. -/
theorem head_complete (hS : StoresAtPi S) {b0 : ℕ} {outs : List (List E × Main.Layout)}
    (hg : ∀ s ∈ termHeadT, GoodS rd S (termW b0 outs) σ s) {m : ℕ} {rm : E} {ps kbw : List E}
    (hm1 : 1 ≤ m) (e6 : σ (.n (val% «check_opening_terminal» "g_log_mem")) = gen ^ m) (e3 : σ (.n (val% «check_opening_terminal» "rm")) = rm)
    (h14 : LoadHolds rd (σ (.n (val% «check_opening_terminal» "point1"))) 0 (ps.getD 0 0)) (a14 : AddrIn R (σ (.n (val% «check_opening_terminal» "point1"))) 0)
    (hpi : ReadsAt rd (ofK (addressOfIndex (b0 + 70))) (piW rm ps m))
    (api : ∀ k ≤ m, R (b0 + 70 + k))
    (hkb : ∀ i < kbLen, LoadHolds rd (σ (.n (val% «check_opening_terminal» "kappa_base"))) i (kbw.getD i 0))
    (akb : ∀ i < kbLen, AddrIn R (σ (.n (val% «check_opening_terminal» "kappa_base"))) i) :
    (∀ s ∈ termHeadT, Fwd.SHolds TrivC rd σ s) ∧
      (∀ q ∈ termHeadT.filterMap Stmt.loadS, AddrIn R (σ q.1) q.2) ∧
      σ (.n (val% «check_opening_terminal» "zeta_eq_chain")) = ofK (addressOfIndex b0) ∧ σ (.n (val% «check_opening_terminal» "s1#0")) = word 1 0 ∧
      σ (.n (val% «check_opening_terminal» "chi_eq_chain")) = ofK (addressOfIndex (b0 + 35)) ∧ σ (.n (val% «check_opening_terminal» "s3#0")) = word 1 0 ∧
      σ (.n (val% «check_opening_terminal» "slot_point")) = σ (.n (val% «check_opening_terminal» "point")) * σ (.n (val% «check_opening_terminal» "tau_keccak_g")) ∧ σ (.n (val% «check_opening_terminal» "slot_point1")) = σ (.n (val% «check_opening_terminal» "point1")) * σ (.n (val% «check_opening_terminal» "tau_keccak_g")) ∧
      σ (.n (val% «check_opening_terminal» "pi_chain")) = ofK (addressOfIndex (b0 + 70)) ∧
      σ (.n (val% «check_opening_terminal» "s9#1")) = word 2 0 + gen ^ m ∧ σ (.n (val% «check_opening_terminal» "s9#2")) = word 2 0 ∧
      σ (.n (val% «check_opening_terminal» "pi_eq")) = (piW rm ps m).getD m 0 ∧ (∀ i < kbLen, σ (.n (kbV i)) = kbw.getD i 0) ∧
      σ (.n (val% «check_opening_terminal» "sel_eq")) = (stRes outs).1.getD 0 0 := by
  have mm : ∀ s, s ∈ termHeadT → GoodS rd S (termW b0 outs) σ s := hg
  simp only [termHeadT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp,
    forall_and, forall_eq, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at mm
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
    g19⟩, gk⟩, g28⟩ := mm
  have e20 : σ (.n (val% «check_opening_terminal» "zeta_eq_chain")) = ofK (addressOfIndex b0) := by rw [good_hint_alloc g0]; simp [termW]
  have e21 := good_const g1
  have e22 : σ (.n (val% «check_opening_terminal» "chi_eq_chain")) = ofK (addressOfIndex (b0 + 35)) := by
    rw [good_hint_alloc g3]; simp [termW]
  have e23 := good_const g4
  have e24 := goodS_mul g6 (by omega) (by omega)
  have e25 := goodS_mul g7 (by omega) (by omega)
  have e26 : σ (.n (val% «check_opening_terminal» "pi_chain")) = ofK (addressOfIndex (b0 + 70)) := by
    rw [good_hint_alloc g8]; simp [termW]
  have e27 := good_const g9
  obtain ⟨e28, l26⟩ := good_load_eq hS (n_ne_piChain (by native_decide)) g11 h14
  have e29 := good_add g12
  have e30 := good_const g14
  have e31 := good_add g15
  have e32 := good_const g16
  have e33 := goodS_mul g18 (by omega) (by omega)
  have hpk : ∀ k ≤ m, LoadHolds rd (ofK (addressOfIndex (b0 + 70))) k ((piW rm ps m).getD k 0) :=
    fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [piW_length]; omega)]
      exact hpi k (by rw [piW_length]; omega)
  have h31 : LoadHolds rd (σ (.n (val% «check_opening_terminal» "pi_eq~0"))) 0 ((piW rm ps m).getD m 0) := by
    rw [e33, e26, e6, loadHolds_mul_gen_pow, Nat.add_zero]; exact hpk m le_rfl
  obtain ⟨e34, l32⟩ := good_load_eq hS (n_ne_piChain (by native_decide)) g19 h31
  have kl : ∀ i < kbLen, σ (.n (kbV i)) = kbw.getD i 0 ∧
      (Atom.load (.n (kbV i)) (.n (val% «check_opening_terminal» "kappa_base")) i).Holds rd σ :=
    fun i hi => good_load_eq hS (n_ne_piChain (by native_decide)) (gk i hi) (hkb i hi)
  have r28 := good_rets g28
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at r28
  have e43 : σ (.n (val% «check_opening_terminal» "sel_eq")) = (stRes outs).1.getD 0 0 := by rw [r28]; simp [termW]
  have s0 : LoadHolds rd (σ (.n (val% «check_opening_terminal» "pi_chain"))) 0 (σ (.n (val% «check_opening_terminal» "s7#0"))) := by
    rw [e26, e27, word_one]
    have := hpk 0 (by omega)
    rwa [piW_getD (by omega), ite_pos' rfl] at this
  have s1 : LoadHolds rd (σ (.n (val% «check_opening_terminal» "pi_chain"))) 1 (σ (.n (val% «check_opening_terminal» "s8#1"))) := by
    rw [e26, e29, e28, e3]
    have := hpk 1 hm1
    rwa [piW_getD hm1, ite_neg' (by omega), Finset.Ico_self, Finset.prod_empty, mul_one] at this
  have a24 : ∀ k ≤ m, AddrIn R (σ (.n (val% «check_opening_terminal» "pi_chain"))) k := fun k hk =>
    ⟨b0 + 70 + k, by rw [e26, Main.addr_ofK], api k hk⟩
  have hw2 : word 2 0 = gen := word_gen
  refine ⟨fun s hs => ?_, fun q hq => ?_, e20, e21, e22, e23, e24, e25, e26,
    by rw [e31, e30, e6], e32, e34, fun i hi => (kl i hi).1, e43⟩
  · simp only [termHeadT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hs
    rcases hs with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
    · trivial
    · exact e21
    · trivial
    · trivial
    · exact e23
    · trivial
    · exact e24
    · exact e25
    · trivial
    · exact e27
    · exact s0
    · exact l26
    · exact e29
    · exact s1
    · exact e30
    · exact e31
    · exact e32
    · refine ⟨?_, fun _ => trivial⟩
      rw [e31, e30, e6, hw2]
      exact isInK_add (by simpa using gen_pow_isInK 1) (gen_pow_isInK m)
    · exact e33
    · exact l32
    · exact (kl i hi).2
    · trivial
  · rw [termHeadT, List.filterMap_append, List.filterMap_append, List.mem_append,
      List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · simp only [List.filterMap_cons, Stmt.loadS, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact a24 0 (by omega)
      · exact a14
      · exact a24 1 hm1
      · refine ⟨b0 + 70 + m, ?_, api m le_rfl⟩
        show (σ (.n (val% «check_opening_terminal» "pi_eq~0"))).limb 0 * addressOfIndex 0 = _
        rw [e33, e26, e6, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_zero]
    · obtain ⟨_, hs, hq⟩ := List.mem_filterMap.mp hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      simp only [Stmt.loadS, Option.some.injEq] at hq
      subst hq
      exact akb i (List.mem_range.mp hi)
    · simp [Stmt.loadS] at hq

/-! ## The selectors -/

/-- **Committed column `c`'s selector block, completely**: its offset `g^o` from `col_offsets`,
its `g^κ` from the base, `sel_g = g_squares·g^34`, the dispatch to `column_selector__L{κ}`. -/
theorem sel_complete (hS : StoresAtPi S) {b0 : ℕ} {outs : List (List E × Main.Layout)} {c : ℕ}
    (hc : c < Tables.nCommittedCols) (hg : ∀ s ∈ selBlockT c, GoodS rd S (termW b0 outs) σ s)
    {o κ : ℕ} (hκ : κ < 31)
    (hoff : LoadHolds rd (σ (.n (val% «check_opening_terminal» "col_offsets"))) c (gen ^ o)) (aoff : AddrIn R (σ (.n (val% «check_opening_terminal» "col_offsets"))) c)
    (hkap : σ (.n (kbV (colSrcT c))) * gen ^ colAdjT c = gen ^ κ) :
    (∀ s ∈ selBlockT c, Fwd.SHolds TrivC rd σ s) ∧ (∀ s ∈ selBlockT c, DispOk σ s) ∧
      (∀ q ∈ (selBlockT c).filterMap Stmt.loadS, AddrIn R (σ q.1) q.2) ∧
      σ (.n (selStart c)) = gen ^ o ∧ σ (.n (selKap c).2.1) = gen ^ κ ∧
      σ (.n ((selKap c).2.2 + 1)) = σ (.n (val% «check_opening_terminal» "g_squares")) * gen ^ 34 ∧
      σ (.n (selV c)) = (outs.getD (4 + c) ([], [])).1.getD 0 0 := by
  obtain ⟨hsrc, hadj⟩ := colT_bounds hc
  have hs44 : val% «check_opening_terminal» "sel_eq" < selStart c := by
    simp only [selStart, kbV, kbLen]; omega
  have hss : kbV kbLen < selStart c + 1 := by simp only [selStart]; omega
  have mm : ∀ s, s ∈ selBlockT c → GoodS rd S (termW b0 outs) σ s := hg
  simp only [selBlockT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mm
  have g0 := mm _ (Or.inl (Or.inl rfl))
  have gk : ∀ s ∈ (selKap c).1, GoodS rd S (termW b0 outs) σ s := fun s h => mm s (Or.inl (Or.inr h))
  have g1 := mm _ (Or.inr (Or.inl rfl))
  have g2 := mm _ (Or.inr (Or.inr (Or.inl rfl)))
  have g3 := mm _ (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨k1, k2, k3, k4, k5⟩ := kapT_complete (C := TrivC) hsrc hadj hss gk
  obtain ⟨e0, l0⟩ := good_load_eq hS (n_ne_piChain (by omega)) g0 hoff
  have e1 := good_const g1
  have e2 := goodS_mul g2 (by omega) (by omega)
  have r3 := good_rets g3
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at r3
  have e3 : σ (.n (selV c)) = (outs.getD (4 + c) ([], [])).1.getD 0 0 := by
    rw [r3]; exact termW_sel b0 outs hc
  have hw34 : word 17179869184 0 = gen ^ 34 := word_two_pow (a := 34) (by native_decide)
  have ek : σ (.n (selKap c).2.1) = gen ^ κ := by rw [selKap, k3, hkap]
  have hl : colSelNames.length = 31 := by simp [colSelNames]
  have hd : σ (.n (selKap c).2.1) = ofK (addressOfIndex κ) := by rw [ek, gen_pow_eq_ofK]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun q hq => ?_, e0, ek, by rw [e2, e1, hw34], e3⟩
  · simp only [selBlockT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | hs) | rfl | rfl | rfl
    · exact l0
    · exact k1 s hs
    · exact e1
    · exact e2
    · exact ⟨κ, by omega, hd, trivial⟩
  · simp only [selBlockT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | hs) | rfl | rfl | rfl
    · trivial
    · revert hs; unfold selKap kapT; split
      · simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl) <;> trivial
    · trivial
    · trivial
    · exact ⟨κ, by omega, by omega, hd⟩
  · simp only [selBlockT, List.filterMap_append, List.filterMap_cons, Stmt.loadS,
      List.filterMap_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [selKap, k2] at hq
    simp only [List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    exact aoff

/-! ## The tail -/

/-- **The tail, completely**, from value `b`, the claims' sum at `acc` and the power at `lo`: the
ring switch's weight, the out-of-domain claim's chain, the terminal's check (given its value). -/
theorem tail_complete (hS : StoresAtPi S) {b0 : ℕ} {outs : List (List E × Main.Layout)}
    {b acc lo : ℕ} (hbr : b + 2 = val% «check_opening_terminal» "s23#0")
    (hbo : b + 5 = val% «check_opening_terminal» "ood_chain")
    (hg : ∀ s ∈ (termTailT b acc lo).dropLast, GoodS rd S (termW b0 outs) σ s)
    {τ n : ℕ} {v' : E}
    (e7 : σ (.n (val% «check_opening_terminal» "tau_keccak_g")) = gen ^ τ) (e19 : σ (.n (val% «check_opening_terminal» "gmv")) = gen ^ n)
    (hod : LoadHolds rd (ofK (addressOfIndex (b0 + 105))) n v') (aod : R (b0 + 105 + n)) :
    (σ (.n (b + 9)) = σ (.n (val% «check_opening_terminal» "sumcheck_target")) →
        ∀ s ∈ (termTailT b acc lo).dropLast, Fwd.SHolds TrivC rd σ s) ∧
      (∀ q ∈ (termTailT b acc lo).dropLast.filterMap Stmt.loadS, AddrIn R (σ q.1) q.2) ∧
      σ (.n (b + 1)) = gen ^ τ * slotW ∧
      σ (.n (b + 2)) = (outs.getD (Tables.nCommittedCols + 4) ([], [])).1.getD 0 0 ∧
      σ (.n (b + 5)) = ofK (addressOfIndex (b0 + 105)) ∧ σ (.n (b + 7)) = v' ∧
      σ (.n (b + 9)) = (σ (.n acc) + σ (.n (b + 2)) * σ (.n (selV qkCol)) + σ (.n (b + 7))) *
        σ (.n (val% «check_opening_terminal» "yr_at_tail")) := by
  have mm : ∀ s, s ∈ (termTailT b acc lo).dropLast → GoodS rd S (termW b0 outs) σ s := hg
  simp only [termTailT, List.dropLast, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at mm
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := mm
  have h4 : selV qkCol < b := by
    have := (selV_bounds qkCol (by native_decide)).2
    have := claims_below_tail
    omega
  have e0 := good_const g0
  have e1 := goodS_mul g1 (by omega) (by omega)
  have r2 := good_rets g2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at r2
  have e2 : σ (.n (b + 2)) = (outs.getD (Tables.nCommittedCols + 4) ([], [])).1.getD 0 0 := by
    rw [r2, hbr]; simp [termW]
  have e3 := goodS_mul g3 (by omega) (by omega)
  have e4 := good_add g4
  have e5 : σ (.n (b + 5)) = ofK (addressOfIndex (b0 + 105)) := by
    rw [good_hint_alloc g5, hbo]; simp [termW]
  have e7' := goodS_mul g7 (by omega) (by omega)
  have h8 : LoadHolds rd (σ (.n (b + 6))) 0 v' := by
    rw [e7', e5, e19, loadHolds_mul_gen_pow, Nat.add_zero]; exact hod
  obtain ⟨e8, l8⟩ := good_load_eq hS (n_ne_piChain (by omega)) g8 h8
  have e9 := good_add g9
  have e10 := goodS_mul g10 (by omega) (by omega)
  refine ⟨fun hfin s hs => ?_, fun q hq => ?_, by rw [e1, e0, e7], e2, e5, e8,
    by rw [e10, e9, e4, e3]⟩
  · simp only [termTailT, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e0
    · exact e1
    · trivial
    · exact e3
    · exact e4
    · trivial
    · trivial
    · exact e7'
    · exact l8
    · exact e9
    · exact e10
    · show σ (.n (b + 9)) + σ (.n (val% «check_opening_terminal» "sumcheck_target")) = 0
      rw [hfin]; exact e_add_self _
  · simp only [termTailT, List.dropLast, List.filterMap_cons, Stmt.loadS, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine ⟨b0 + 105 + n, ?_, aod⟩
    show (σ (.n (b + 6))).limb 0 * addressOfIndex 0 = _
    rw [e7', e5, e19, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_zero]

end
end LeanVM.Guest.B1.VerifySub
