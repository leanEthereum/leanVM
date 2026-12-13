/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.OqQ

  The level at the opening functions' instances (`OqQ`), carried to every honest instance.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQDefs
public import LeanVM.Guest.CoreMode.Fn.level_queries.Sem
import LeanVM.Guest.CoreMode.Fn.open_stacked.LqQ
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.Whir.LqMarks
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.TermDefs
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.Memory.GuestLoops.Data
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.EndExecW
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.B1.Place.LqProof
import LeanVM.Guest.B1.Opening.QueriesMainW
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.QueriesFns
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Whir.LqSound
import LeanVM.Guest.Value.FieldBits
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop
import Std.Tactic.BVDecide.Normalize.Bool

/-!
# The level at the opening functions' instances

`oqQ_all`: `OqQ` at every honest instance, carried down the tree in four kinds of step (`oqQ_step`).

* `level_queries` to `opening_queries`: its callers are the entries of `lqTable` (`oq_callers`), whose records and
  tables `lqQ_all` and `lqW_all` give; the one call site passes the queries, the tables and the last query's word
  `g^(q - 1)`, a constant of the body (`lq_oq_sites`).
* `opening_queries` to its loop: the call passes the level on (`oq_main_sites`). The links start with `0`; at level 0
  past the odd first position, whose path `opening_first` stored at `links[1]` (`oqFirst_sound`).
* `opening_queries` to `opening_first` (level 0): the level and the links, which start with `0`.
* The loop to itself: its tail call keeps every parameter but the counter `x·g` (`loop_next_args`); the iteration
  stored its last path's run where the next one reads (`oqIter0_sound`, `oqIter1_sound`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `opening_first`'s arguments in `opening_queries`' frame. -/
def oqFirstArgsV : List V :=
  [.n oqMCap, .n oqMFlags, .n oqMEqw, .n oqMQueries, .n 14, .n oqMTabs, .n oqMNLast, .n oqMZeros]

end

public section

/-! ## The callers and the call sites -/

/-- **The opening functions' callers**: `level_queries`' specializations call `opening_queries`, which enters its
loop and, at level 0, `opening_first`. -/
theorem oq_callers : ∀ p ∈ openingQueriesLoops,
    Res.glCallers.lookup p.1 = some (Whir.lqTable.map (·.1)) ∧ Res.glCallers.lookup p.2.1 = some [p.1] ∧
      (p.2.2.2.base = 1 → Res.glCallers.lookup p.2.2.1 = some [p.1]) := by
  decide +kernel

theorem oq_notLoop : ∀ p ∈ openingQueriesLoops, (Data.loopsJ (p.1 - 1)).1 = false ∧
    (p.2.2.2.base = 1 → (Data.loopsJ (p.2.2.1 - 1)).1 = false) := by
  decide +kernel

theorem oq_ne_main : ∀ p ∈ openingQueriesLoops, p.1 ≠ fn_idx% «main» ∧ p.2.1 ≠ fn_idx% «main» ∧
    (p.2.2.2.base = 1 → p.2.2.1 ≠ fn_idx% «main») := by
  decide +kernel

/-- **`opening_queries` enters its loop on the counter's start and the level, `opening_first` on the level.** -/
theorem oq_main_sites : ∀ p ∈ openingQueriesLoops,
    Res.sitesB (fun f args _ ↦ (f != p.2.1 || args == oqMCallArgs p.2.2.2.oq (oqMK p.2.2.2.oq)) &&
      (f != p.2.2.1 || args == oqFirstArgsV)) (oqMainT p.2.2.2.oq p.2.2.1 p.2.1) = true := by
  decide +kernel

/-- **`level_queries` calls one `opening_queries`, its entry's, on its queries, tables and last query.** -/
theorem lq_oq_sites : ∀ e ∈ Whir.lqTable,
    Res.sitesB (fun f args _ ↦ !(openingQueriesLoops.any (·.1 == f)) ||
        (f == Whir.oqName e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) &&
          args == CoreMode.Own.level_queries.lqOqArgs e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.2.1))
      (Whir.lqBody e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.2) = true := by
  decide +kernel

/-- An entry's `opening_queries` has its path depth, below the cap. -/
theorem lq_oq_shape : ∀ e ∈ Whir.lqTable, ∀ p ∈ openingQueriesLoops,
    p.1 = Whir.oqName e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) →
      p.2.2.2.pd + e.2.2.2.2.2.2.1 = e.2.2.2.2.2.1 := by
  decide +kernel

theorem level0Rows_ne : ∀ p ∈ openingQueriesLoops, level0RowsFns.all (· != p.2.1) = true := by
  decide +kernel

/-! ## A loop's tail call -/

variable {p : FnId → List V → List V → Bool}

theorem sitesB_atoms : ∀ {ss : List Stmt}, AllAtoms ss → Res.sitesB p ss = true
  | [], _ => rfl
  | s :: ss, h => by
    obtain ⟨a, rfl⟩ := h s List.mem_cons_self
    exact (sitesB_atoms (ss := ss) fun t ht ↦ h t (List.mem_cons_of_mem _ ht) : _)

theorem sitesA_atoms : ∀ {arms : List (List Stmt)}, (∀ arm ∈ arms, AllAtoms arm) → Res.sitesA p arms = true
  | [], _ => rfl
  | a :: as, h => by
    show (Res.sitesB p a && Res.sitesA p as) = true
    rw [sitesB_atoms (h a List.mem_cons_self),
      sitesA_atoms fun t ht ↦ h t (List.mem_cons_of_mem _ ht)]
    rfl

/-- **The sites of a flat block with calls, then a tail**: its calls' and dispatches' callees meet `p`. -/
theorem sitesB_flatC : ∀ {ss : List Stmt} (B : List Stmt), FlatC ss →
    (∀ f args rets, Stmt.call f args rets ∈ ss → p f args rets = true) →
    (∀ x fs args rets, Stmt.dispatch x fs args rets ∈ ss → fs.all (fun f ↦ p f args rets) = true) →
    Res.sitesB p B = true → Res.sitesB p (ss ++ B) = true
  | [], _, _, _, _, hB => hB
  | s :: ss, B, hF, hc, hd, hB => by
    show (Res.sitesS p s && Res.sitesB p (ss ++ B)) = true
    rw [sitesB_flatC B (fun t ht ↦ hF t (List.mem_cons_of_mem _ ht))
      (fun f a r h ↦ hc f a r (List.mem_cons_of_mem _ h)) (fun x fs a r h ↦ hd x fs a r (List.mem_cons_of_mem _ h)) hB,
      Bool.and_true]
    rcases hF s List.mem_cons_self with ⟨a, rfl⟩ | ⟨x, arms, rfl, harms⟩ | ⟨f, a, r, rfl⟩ | ⟨x, fs, a, r, rfl⟩
    · rfl
    · exact sitesA_atoms harms
    · exact hc f a r List.mem_cons_self
    · exact hd x fs a r List.mem_cons_self

/-- **A loop iteration's tail call** passes `x·g` and the other parameters on, where its block holds. -/
theorem loop_next_args {rd : Reader} {C : CallRel} {loop : FnId} {fl : Fn} (hpl : fl.params = oqLoopParams)
    {A : List Stmt} {g : ℕ} (hbl : fl.body = A ++ oqNextT g loop) (hF : FlatC A)
    (hnc : ∀ f args rets, Stmt.call f args rets ∈ A → f ≠ loop)
    (hnd : ∀ x fs args rets, Stmt.dispatch x fs args rets ∈ A → fs.all (· != loop) = true)
    (hsub : ∀ a, a ∈ oqGuardA g → a ∈ A) {σ : Val} (hA : BlockOkC C rd σ A) {es : List Ev} {vs : List V}
    (hw : walk σ fl.body = .ret es vs) {c : Call} (hc : c ∈ calls es) (hcf : c.f = loop) :
    c.args.map σ = σ (.n oqX) * gen :: (oqLoopParams.drop 1).map σ := by
  have hs : Res.sitesB (fun f args _ ↦ f != loop || args == oqNextArgs g) fl.body = true := by
    rw [hbl]
    refine sitesB_flatC _ hF (fun f a r h ↦ by simp [hnc f a r h]) (fun x fs a r h ↦ ?_) (by simp [oqNextT,
      Res.sitesB, oqNextArgs])
    have := hnd x fs a r h
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at this ⊢
    intro f hf
    simp [this f hf]
  have h := Res.calls_sites hs hw c hc
  simp only [hcf, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h
  have hp : fl.params.map σ = σ (.n oqX) :: σ (.n oqN) :: (oqLoopParams.drop 2).map σ := by
    rw [hpl]; rfl
  rw [h, (oqGuard_hc hpl hp hA hsub).2]
  rfl

/-- **A level-0 iteration's block calls nothing but its rows**, at its one dispatch. -/
theorem loop1A_calls (s : Oq) (rows : List FnId) :
    (∀ f args rets, Stmt.call f args rets ∉ oqLoop1A s rows) ∧
      ∀ x fs args rets, Stmt.dispatch x fs args rets ∈ oqLoop1A s rows → fs = rows := by
  have hflat : ∀ {ss : List Stmt}, Flat ss → ∀ t ∈ ss, (∃ a, t = .atom a) ∨ ∃ x arms, t = .match_ x arms := by
    intro ss hF t ht
    rcases hF t ht with h | ⟨x, arms, h, -⟩
    exacts [.inl h, .inr ⟨x, arms, h⟩]
  have key : ∀ t ∈ oqLoop1A s rows, (∃ a, t = .atom a) ∨ (∃ x arms, t = .match_ x arms) ∨
      ∃ x args rets, t = .dispatch x rows args rets := by
    intro t ht
    simp only [oqLoop1A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((((((rfl | rfl) | ht) | ht) | rfl) | ht) | ht) | ht
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inl (oqSlotT_atoms _ _ _ t ht)
    · exact .inl (oqSlotT_atoms _ _ _ t ht)
    · exact .inr (.inr ⟨_, _, _, rfl⟩)
    · exact (hflat (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _) t ht).imp id .inl
    · exact (hflat (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _) t ht).imp id .inl
    · simp only [oqGuardA, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨_, rfl⟩
  refine ⟨fun f args rets h ↦ ?_, fun x fs args rets h ↦ ?_⟩
  · rcases key _ h with ⟨a, h'⟩ | ⟨x, arms, h'⟩ | ⟨x, a, r, h'⟩ <;> cases h'
  · rcases key _ h with ⟨a, h'⟩ | ⟨x, arms, h'⟩ | ⟨x', a, r, h'⟩ <;> cases h'
    rfl

variable {r : Ref}

/-- **The level passes down**: from `level_queries` to `opening_queries`, from it to its loop and to `opening_first`,
and from one iteration to the next. -/
theorem oqQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (OqQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQI
    f σ bufs kids hJt p hp
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  obtain ⟨hcal1, hcal2, hcal3⟩ := oq_callers p hp
  obtain ⟨hnl1, hnl3⟩ := oq_notLoop p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨hs, hb01, hpd, -, hpd24⟩ := oqSide_all p hp
  -- the caller's body, in the program's relation, and a frame map naming its frame
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨hpI, hbK⟩ := Res.holds_of_valid Res.fs_pos hv hfI
  have hbI : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σI fnI.body False (· = rets) :=
    holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fnI.body id (fun _ h ↦ h) hbK
  obtain ⟨V, hU, -⟩ := Whir.frameMap_at hfI hpI hbI
  refine ⟨fun hf1 ↦ ?_, fun hf2 ↦ ?_, fun hf3 hb1 ↦ ?_⟩
  · -- `opening_queries`, from `level_queries`
    subst hf1
    rcases gl_caller hfI hw hc hcal1 hcf with h | ⟨h, hl⟩
    swap
    · subst h; rw [loop_eq_loopsJ hfI, hnl1] at hl; cases hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hrec, hst⟩ := lqQ_all hr I hI e.1 σI bufsI kidsI hIt e he rfl
    have hwin := lqW_all hr I hI e.1 σI bufsI kidsI hIt e he rfl
    obtain ⟨hq1, hq11⟩ := Whir.lq_queries he
    obtain ⟨-, -, -, -, hcd8, -⟩ := lqTable_facts e he
    obtain ⟨-, hcd2, -, -⟩ := Whir.lq_shape e he
    obtain ⟨fn', hfn', -, hbody⟩ := Whir.lqTable_ok e he
    obtain rfl : fnI = fn' := Option.some.inj (hfI.symm.trans hfn')
    -- the call's site
    have hsites := Res.calls_sites (by rw [hbody]; exact lq_oq_sites e he) hw c hc
    have hany : openingQueriesLoops.any (·.1 == c.f) = true :=
      List.any_eq_true.mpr ⟨p, hp, by rw [hcf]; exact beq_self_eq_true _⟩
    simp only [hany, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hsites
    obtain ⟨hname', hargs⟩ := hsites
    have hpd' := lq_oq_shape e he p hp (hcf.symm.trans hname')
    -- the last query's word, a constant of the body
    have hlast : σI (.n (CoreMode.Own.level_queries.lqH e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.2.1).2.2.2.1) =
        gen ^ (e.2.1 - 1) := by
      have hA := hbI
      rw [hbody, Whir.lqBody, Whir.holdsList_flat_ret _ (Whir.lqBodyR_flat _ _ _ _ _ _ _ _)] at hA
      have h := hA.1 _ (by
        rw [CoreMode.Own.level_queries.lqBodyR_split]
        exact List.mem_append_left _ (CoreMode.Own.level_queries.lqLast_mem _ _ _ _))
      rw [Whir.stmtOk_atom, Whir.holds_const] at h
      rw [h, Whir.gw_eq (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt hq11 (by decide)))]
    -- the callee's parameters
    obtain rfl : fn = fm := Option.some.inj (hfn.symm.trans hfm)
    rw [hpm, hargs] at hpar
    have p3 := params_get hpar (k := oqMQueries) (by decide) rfl
    have p4 := params_get hpar (k := oqMTabs) (by decide) rfl
    have p7 := params_get hpar (k := oqMNLast) (by decide) rfl
    have hσ7 : σ (.n oqMNLast) = gen ^ (e.2.1 - 1) := p7.trans hlast
    refine ⟨e.2.1, e.2.2.2.2.2.2.1, hq1, hq11, hcd2, hcd8, hσ7, ?_, ?_, by rw [p4]; exact hst⟩
    · rw [p3, hpd']; exact hrec
    · rw [p3, hσ7, show p.2.2.2.pd = e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1 by omega]; exact hwin
  · -- the loop
    subst hf2
    obtain rfl : fn = fl := Option.some.inj (hfn.symm.trans hfl)
    rw [hpl] at hpar
    rcases gl_caller hfI hw hc hcal2 hcf with h | ⟨h, -⟩
    · -- `opening_queries`' entry: the links start with `0`, past the odd first position at level 0
      rw [List.mem_singleton] at h
      subst h
      obtain rfl : fnI = fm := Option.some.inj (hfI.symm.trans hfm)
      obtain ⟨n, cd, hq⟩ := (hQI p.1 σI bufsI kidsI hIt p hp).1 rfl
      have hsites := Res.calls_sites (by rw [hbm]; exact oq_main_sites p hp) hw c hc
      simp only [hcf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hsites
      rw [hsites.1] at hpar
      have p0 := params_get (n := 10) hpar (k := oqX) (by decide) rfl
      have p2 := params_get (n := 10) hpar (k := oqLinks) (by decide) rfl
      have p3 := params_get (n := 10) hpar (k := oqQueries) (by decide) rfl
      have p4 := params_get (n := 10) hpar (k := oqNLast) (by decide) rfl
      have p7 := params_get (n := 10) hpar (k := oqTabs) (by decide) rfl
      refine ⟨n, cd, by rw [p3, p4, p7]; exact hq, fun v hv ↦ ?_⟩
      have hbK' := hbK
      rw [hbm, oqMainT, holdsList_append] at hbK'
      rcases hb01 with hb0 | hb1
      · have hb' : p.2.2.2.oq.base = 0 := hb0
        simp only [oqMainA, hb', Nat.zero_ne_one, ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList,
          Stmt.Holds,          List.map_cons, List.map_nil] at hbK'
        obtain ⟨-, -, -, h12, hl12, -, -, h15, -⟩ := hbK'
        have h12' : σI (.n 12) = word 0 0 := h12
        have h15' : σI (.n 15) = word 1 0 := h15
        have hl12' : LoadHolds r.img.read (σI (.n 11)) 0 (σI (.n 12)) := hl12
        rw [h12', word_zero] at hl12'
        rw [show oqMK p.2.2.2.oq = 15 by simp [oqMK, hb']] at p0
        rw [show oqMLoopLinks p.2.2.2.oq = 11 by simp [oqMLoopLinks, hb']] at p2
        rw [show oqPaths p.2.2.2 = 1 by simp [oqPaths, hb0], pow_one] at hv
        rw [p2, p0, h15', word_one, mul_one] at hv
        exact .inl (loadHolds_unique hv hl12')
      · have hb' : p.2.2.2.oq.base = 1 := hb1
        simp only [oqMainA, hb', ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList, Stmt.Holds,
          List.map_cons, List.map_nil] at hbK'
        obtain ⟨-, -, -, -, -, -, h15, hl15, h16, h17, -, hzero, hnz⟩ := hbK'
        have h15' : σI (.n 15) = word 0 0 := h15
        have h16' : σI (.n 16) = word 1 0 := h16
        have h17' : σI (.n 17) = σI (.n oqMOdd) + σI (.n 16) := h17
        have hl15' : LoadHolds r.img.read (σI (.n 14)) 0 (σI (.n 15)) := hl15
        rw [h15', word_zero] at hl15'
        rw [show oqMK p.2.2.2.oq = 22 by simp [oqMK, hb']] at p0
        rw [show oqMLoopLinks p.2.2.2.oq = 19 by simp [oqMLoopLinks, hb']] at p2
        rw [show oqPaths p.2.2.2 = 2 by simp [oqPaths, hb1]] at hv
        by_cases h0 : σI (.n 17) = 0
        · obtain ⟨h19, -, -, h22, -⟩ := hzero h0
          have h19' : σI (.n 19) = σI (.n 14) * σI (.n oqMOdd) := h19
          have h22' : σI (.n 22) = word 1 0 := h22
          rw [h17', h16', word_one] at h0
          rw [p2, p0, h19', h22', e_add_eq_zero_iff.mp h0, word_one, mul_one, one_pow, mul_one] at hv
          exact .inl (loadHolds_unique hv hl15')
        · obtain ⟨h18, hass, hfirst, h19, -, -, h22, -⟩ := hnz h0
          have h18' : σI (.n 18) = word 2 0 := h18
          have hass' : σI (.n oqMOdd) + σI (.n 18) = 0 := hass
          have h19' : σI (.n 19) = σI (.n 14) * σI (.n oqMOdd) := h19
          have h22' : σI (.n 22) = word 1 0 := h22
          rw [h18', word_gen] at hass'
          unfold OqTail at htail
          rw [hb1] at htail
          obtain ⟨-, ff, hff, hpf, hbf⟩ := htail
          have hf6 : p.2.2.2.folds = 6 := by
            rcases hs with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · exact absurd ((show p.2.2.2.base = 0 from h).symm.trans hb1) (by decide)
          obtain ⟨hn1, hn11, -, hcd8, hnl, hrecs, -, hT⟩ := hq
          obtain ⟨_, _, _, _, hopen, _, pr, _, hl1, hrun, _, _⟩ := oqFirst_sound hκ (L := r.img) rfl
            hb1 hf6 hpd hpd24 hcd8 hn1
            (by omega) hU l0All hff hpf hbf (Res.KidRel.rel hfirst) hnl hrecs hT
          rw [p2, p0, h19', h22', e_add_eq_zero_iff.mp hass', word_one, one_pow, mul_one, ← pow_one gen] at hv
          have hv' := (loadHolds_mul_gen_pow r.img.read (σI (.n 14)) 1 0 v).mp hv
          rw [Nat.zero_add] at hl1
          obtain rfl := loadHolds_unique hv' hl1
          exact .inr ⟨_, hopen.2.1, hrun⟩
    · -- the loop's tail call: the iteration's last path stored its run where the next one reads
      subst h
      obtain rfl : fnI = fn := Option.some.inj (hfI.symm.trans hfl)
      obtain ⟨n, cd, hq, -⟩ := (hQI p.2.1 σI bufsI kidsI hIt p hp).2.1 rfl
      have hq' := hq
      obtain ⟨hn1, hn11, -, hcd8, hnl, hrecs, -, hT⟩ := hq'
      unfold OqTail at htail
      rcases hb01 with hb0 | hb1
      · rw [hb0] at htail
        have hbl : fnI.body = oqLoop0A p.2.2.2.oq ++ oqNextT (oqEnd p.2.2.2.oq (oqA0 p.2.2.2.oq) false) p.2.1 := htail
        have hF := oqLoop0A_flat p.2.2.2.oq
        have hA : BlockOkC (coreProgram.Rel r.img.read) r.img.read σI (oqLoop0A p.2.2.2.oq) := by
          have h := hbI
          rw [hbl, holdsList_append, holdsList_flatC (flatC_of_flat hF)] at h
          exact h.1
        have hnext := loop_next_args hpl hbl (flatC_of_flat hF)
          (fun f a r h ↦ by rcases hF _ h with ⟨_, h'⟩ | ⟨_, _, h', _⟩ <;> cases h')
          (fun x fs a r h ↦ by rcases hF _ h with ⟨_, h'⟩ | ⟨_, _, h', _⟩ <;> cases h')
          (fun a h ↦ by unfold oqLoop0A; exact List.mem_append_right _ h) hA hw hc hcf
        rw [hnext] at hpar
        have p0 := params_get (n := 10) hpar (k := oqX) (by decide) rfl
        have p2 := params_get (n := 10) hpar (k := oqLinks) (by decide) rfl
        have p3 := params_get (n := 10) hpar (k := oqQueries) (by decide) rfl
        have p4 := params_get (n := 10) hpar (k := oqNLast) (by decide) rfl
        have p7 := params_get (n := 10) hpar (k := oqTabs) (by decide) rfl
        refine ⟨n, cd, by rw [p3, p4, p7]; exact hq, fun v hv ↦ ?_⟩
        obtain ⟨_, _, _, _, hopen, _, pr, _, hl1, hrun, _, _⟩ := oqIter0_sound hκ (L := r.img) rfl
          hs hb0 hpd hpd24 hcd8 hn1
          (by omega) (hA.blockOk hF) hnl hrecs hT (lk := σI (.n oqLinks) * σI (.n oqX)) (k := 0)
          (by rw [pow_zero, mul_one])
        rw [show oqPaths p.2.2.2 = 1 by simp [oqPaths, hb0], pow_one] at hv
        rw [p2, p0, ← mul_assoc, ← pow_one gen] at hv
        have hv' := (loadHolds_mul_gen_pow r.img.read (σI (.n oqLinks) * σI (.n oqX)) 1 0 v).mp hv
        rw [Nat.zero_add] at hl1
        obtain rfl := loadHolds_unique hv' hl1
        exact .inr ⟨_, hopen.2.1, hrun⟩
      · rw [hb1] at htail
        obtain ⟨htail, -⟩ := htail
        have hbl : fnI.body = oqLoop1A p.2.2.2.oq level0RowsFns ++
            oqNextT (oqEnd p.2.2.2.oq (oqAbt p.2.2.2.oq) false) p.2.1 := htail
        have hF := oqLoop1A_flatC p.2.2.2.oq level0RowsFns
        have hf6 : p.2.2.2.folds = 6 := by
          rcases hs with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · exact absurd ((show p.2.2.2.base = 0 from h).symm.trans hb1) (by decide)
        have hA : BlockOkC (coreProgram.Rel r.img.read) r.img.read σI (oqLoop1A p.2.2.2.oq level0RowsFns) := by
          have h := hbI
          rw [hbl, holdsList_append, holdsList_flatC hF] at h
          exact h.1
        have hnext := loop_next_args hpl hbl hF (fun f a r h ↦ absurd h ((loop1A_calls _ _).1 f a r))
          (fun x fs a r h ↦ by rw [(loop1A_calls _ _).2 x fs a r h]; exact level0Rows_ne p hp)
          (fun a h ↦ by unfold oqLoop1A; exact List.mem_append_right _ h) hA hw hc hcf
        rw [hnext] at hpar
        have p0 := params_get (n := 10) hpar (k := oqX) (by decide) rfl
        have p2 := params_get (n := 10) hpar (k := oqLinks) (by decide) rfl
        have p3 := params_get (n := 10) hpar (k := oqQueries) (by decide) rfl
        have p4 := params_get (n := 10) hpar (k := oqNLast) (by decide) rfl
        have p7 := params_get (n := 10) hpar (k := oqTabs) (by decide) rfl
        refine ⟨n, cd, by rw [p3, p4, p7]; exact hq, fun v hv ↦ ?_⟩
        obtain ⟨-, _, _, _, _, hopen, _, pr, _, hl1, hrun, _, _⟩ := oqIter1_sound hκ (L := r.img) rfl
          hb1 hf6 hpd hpd24
          hcd8 hn1 (by omega) hU l0All hA hnl hrecs hT (lk := σI (.n oqLinks) * σI (.n oqX) * σI (.n oqX))
          (k := 0) (by rw [pow_zero, mul_one])
        rw [show oqPaths p.2.2.2 = 2 by simp [oqPaths, hb1]] at hv
        rw [p2, p0, show σI (.n oqLinks) * (σI (.n oqX) * gen) ^ 2 =
          σI (.n oqLinks) * σI (.n oqX) * σI (.n oqX) * gen ^ 2 by ring] at hv
        have hv' := (loadHolds_mul_gen_pow r.img.read (σI (.n oqLinks) * σI (.n oqX) * σI (.n oqX)) 2 0 v).mp hv
        obtain rfl := loadHolds_unique hv' hl1
        exact .inr ⟨_, hopen.2.1, hrun⟩
  · -- `opening_first`, from `opening_queries` at level 0
    subst hf3
    have htail' := htail
    unfold OqTail at htail'
    rw [hb1] at htail'
    obtain ⟨-, ff, hff, hpf, -⟩ := htail'
    obtain rfl : fn = ff := Option.some.inj (hfn.symm.trans hff)
    rcases gl_caller hfI hw hc (hcal3 hb1) hcf with h | ⟨h, hl⟩
    swap
    · subst h; rw [loop_eq_loopsJ hfI, hnl3 hb1] at hl; cases hl
    rw [List.mem_singleton] at h
    subst h
    obtain rfl : fnI = fm := Option.some.inj (hfI.symm.trans hfm)
    obtain ⟨n, cd, hq⟩ := (hQI p.1 σI bufsI kidsI hIt p hp).1 rfl
    have hsites := Res.calls_sites (by rw [hbm]; exact oq_main_sites p hp) hw c hc
    simp only [hcf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsites
    rw [hpf, hsites.2] at hpar
    have p3 := params_get (n := 8) hpar (k := oqFQueries) (by decide) rfl
    have p4 := params_get (n := 8) hpar (k := oqFLinks) (by decide) rfl
    have p5 := params_get (n := 8) hpar (k := oqFTabs) (by decide) rfl
    have p6 := params_get (n := 8) hpar (k := oqFNLast) (by decide) rfl
    refine ⟨n, cd, by rw [p3, p5, p6]; exact hq, ?_⟩
    have hbK' := hbK
    rw [hbm, oqMainT, holdsList_append] at hbK'
    have hb' : p.2.2.2.oq.base = 1 := hb1
    simp only [oqMainA, hb', ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList, Stmt.Holds,
      List.map_cons, List.map_nil] at hbK'
    obtain ⟨-, -, -, -, -, -, h15, hl15, -⟩ := hbK'
    have h15' : σI (.n 15) = word 0 0 := h15
    have hl15' : LoadHolds r.img.read (σI (.n 14)) 0 (σI (.n 15)) := hl15
    rw [h15', word_zero] at hl15'
    rw [p4]
    exact hl15'

/-- **The level at every honest instance of an opening function.** -/
theorem oqQ_all (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, OqQ r J := by
  refine insts_all hr (oqQ_step hr) fun J hroot f σ bufs kids hJt p hp ↦ ?_
  have hm := hroot _ _ _ _ hJt
  obtain ⟨h1, h2, h3⟩ := oq_ne_main p hp
  refine ⟨fun hf ↦ absurd (hf ▸ hm) h1, fun hf ↦ absurd (hf ▸ hm) h2, fun hf hb ↦ absurd (hf ▸ hm) (h3 hb)⟩

end

end LeanVM.Guest.EndExec
