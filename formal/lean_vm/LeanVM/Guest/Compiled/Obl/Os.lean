/-
  LeanVM.Guest.Compiled.Obl.Os

  The obligations of `open_stacked__L0` to `__L10`: at each level, the dispatch into
  `level_queries` gets the callee's windows from the dispatch into `level_positions` before it.
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestU
public import LeanVM.Guest.B1.Whir.LpSound
public import LeanVM.Guest.B1.Whir.HelperAll
public import LeanVM.Guest.B1.Bits.QueryWindowsAll
public import LeanVM.Guest.B1.Opening.QueriesWalk

/-!
# `open_stacked`

`open_stacked__L{m}` (eleven parameters, the window table `tabs` its argument `10`, in relation `1`)
matches, at each level, on the rate `σ x` for the rate's values (statement `m`: arm `r` sets the
squeeze count `squeezes_g` to `g^S`, `S` the arm's), dispatches on it into `level_positions`
(statement `k`) and then into `level_queries` (statement `i`). At arm `r`, `level_positions`'
meaning (B1's `lp_sound`, `MeaningLevelPositions`) puts the windows of the queries its `S`
squeezes decode at its argument `7`, the window pointers, which the `level_queries` arm gets as its
argument `5` (the same value, or the same product of one value by a constant: `sameVal`): B1's
`QueryWinsOk`, so `OqMainWins` at `g^n` (`oqMainWins_of_queryWinsOk`), the callee's
`XSpec.lq n odd base d cd`, when the decodes cover the walk (`lpCovers`). `osSiteOk` decides a
site, `os_obl` gives `OblFn`.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Guest.B1.Whir LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `level_positions`' windows -/

/-- The decode's numbers a walk of `oqCount odd base n` queries at depth `d` and cap depth `cd`
needs of `sq` squeezes. -/
def lpCovers (sq n odd base d cd : ℕ) : Bool :=
  Nat.ble (oqCount odd base n) (sq * (128 / d)) && Nat.ble 1 (128 / d) &&
    digitsVal (osPowDigits (128 / d)) 1 == 128 / d && Nat.blt 0 sq && Nat.blt sq ordG &&
    queryWindowsShapes.contains (dqwName d cd, d, cd)

/-- **The window pointers name windows**: every query `S·128/d` decodes covers, its pointer at
`qbp` a frame run of its windows at a position below `2^d`. -/
theorem queryWinsOk_of_lp {rd : Reader} {S d cd q : ℕ} (hd : 1 ≤ 128 / d)
    (hq : q ≤ S * (128 / d)) {args rets : List E} (h : MeaningLevelPositions S d cd rd args rets) :
    QueryWinsOk rd (args.getD 7 0) q d cd := by
  intro k hk bp hbp
  set per := 128 / d
  have hjj : k / per < S := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; exact lt_of_lt_of_le hk hq
  have ht : k % per < per := Nat.mod_lt _ (by omega)
  have hk' : k = k / per * per + k % per := by
    have := Nat.div_add_mod k per; rw [Nat.mul_comm] at this; omega
  have hw := h.1 (k / per) hjj
  simp only [MeaningDecodeQueryWindows] at hw
  obtain ⟨-, hall⟩ := hw
  obtain ⟨-, p, hptr, hrun⟩ := hall (k % per) ht
  rw [loadHolds_mul_gen_pow, ← hk'] at hptr
  rw [loadHolds_unique hbp hptr]
  exact ⟨_, by unfold qwPosOf; exact Nat.mod_lt _ (by positivity), hrun⟩

/-- **A call of `level_positions`** of `lpTable` at `[w0, fs0..fs4, qpos, qbp, tabs, g^S]`, the
table at `tabs`: its window pointers at `qbp` name windows for the walk of `oqCount odd base n`
queries its `S` squeezes cover. -/
theorem lp_walk {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {e : String × String × ℕ × ℕ}
    (he : e ∈ lpTable) {S n odd base : ℕ} (hodd : odd = 1 → base = 1)
    (hcov : lpCovers S n odd base e.2.2.1 e.2.2.2 = true)
    {args rets : List E} (hwt : WinTabs L.read (args.getD 8 0)) (hSg : args.getD 9 0 = gen ^ S)
    (hrel : coreProgram.Rel L.read e.1 args rets) :
    OqMainWins L.read e.2.2.1 e.2.2.2 odd base (args.getD 7 0) (gen ^ n) := by
  obtain ⟨hf, hl⟩ := lpTable_ok e he
  simp only [lpCovers, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.contains_iff_mem] at hcov
  obtain ⟨⟨⟨⟨⟨hq, hper⟩, hpw⟩, hs0⟩, hso⟩, hshape⟩ := hcov
  have hm := Whir.lp_sound hf hl hpw hs0 hso
    (fun a r ha hc ↦ decode_query_windows_all_holds _ hshape hκ L a r ha hc) hwt hSg hrel
  exact oqMainWins_of_queryWinsOk hodd (queryWinsOk_of_lp hper hq hm)

/-! ## The sites -/

/-- An arm of the rate's match sets value `sv` to `g^S`: a constant `g^S` copied into it. -/
def sqArmOk (arm : List Stmt) (sv : V) (S : ℕ) : Bool :=
  Stmt.noRetList arm && arm.any fun
    | .atom (.copy a c) => veq a sv && gpConst arm c S
    | _ => false

theorem sqArmOk_spec {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {arm : List Stmt}
    {sv : V} {S : ℕ} (h : sqArmOk arm sv S = true) (ha : Stmt.HoldsList C rd σ arm True kret) :
    σ sv = gen ^ S := by
  simp only [sqArmOk, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hnr, st, hst, hk⟩ := h
  split at hk
  · rename_i a c
    simp only [Bool.and_eq_true] at hk
    obtain ⟨hv, hc⟩ := hk
    obtain rfl := eq_of_veq hv
    have e := atom_of_mem hnr ha hst
    simp only [Atom.Holds] at e
    rw [e, gpConst_spec hnr ha hc]
  · exact absurd hk (by simp)

/-- Arm `r`: the `level_queries` arm `q` takes `XSpec.lq n odd base d cd`, and the
`level_positions` arm `p` is one of `lpTable` covering that walk in `S` squeezes. -/
def armOk (p q : String) (S : ℕ) : Bool :=
  match xSpecOf q with
  | some (.lq n odd base d cd) =>
      (odd != 1 || base == 1) && lpTable.any fun e =>
        Obl.nameKey e.1 == Obl.nameKey p && e.2.2.1 == d && e.2.2.2 == cd &&
          lpCovers S n odd base d cd
  | _ => false

theorem armOk_spec {p q : String} {S : ℕ} {sp : XSpec} (h : armOk p q S = true)
    (hq : xSpecOf q = some sp) :
    ∃ n odd base d cd, sp = .lq n odd base d cd ∧ (odd = 1 → base = 1) ∧ ∃ e ∈ lpTable, e.1 = p ∧
      e.2.2.1 = d ∧ e.2.2.2 = cd ∧ lpCovers S n odd base d cd = true := by
  unfold armOk at h
  rw [hq] at h
  split at h
  · rename_i n odd base d cd heq
    obtain rfl := Option.some.inj heq
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      List.any_eq_true] at h
    obtain ⟨ho, e, he, ⟨⟨hk, hd⟩, hcd⟩, hc⟩ := h
    exact ⟨n, odd, base, d, cd, rfl, fun h1 => ho.resolve_left (not_not.mpr h1), e, he,
      nameKey_inj hk, hd, hcd, hc⟩
  · exact absurd h (by simp)

/-- **A site**: statement `m` matches on `x`, its arm `r` setting the squeeze count to
`g^(Ss[r])`; statement `k > m` dispatches on `x` into `level_positions` on `argsP`, with the window
table `σ 10`, the window pointers `argsP[7]` and the squeeze count `argsP[9]`; statement `i > k`
dispatches on `x` into `level_queries` on `argsQ`, its argument `5` the same window pointers, each
arm `armOk`; the statements before `i` return nowhere. -/
def osSiteOk (body : List Stmt) (i k m : ℕ) (Ss : List ℕ) : Bool :=
  decide (m < k) && decide (k < i) && Stmt.noRetList (body.take i) &&
    match body.drop m, body.drop k, body.drop i with
    | .match_ y arms :: _, .dispatch x fsP argsP _ :: _, .dispatch x' fsQ argsQ _ :: _ =>
        decide (y = x) && decide (x' = x) && decide (fsQ.length = fsP.length) &&
          decide (fsQ.length ≤ arms.length) && decide (arms.length < 64) &&
          decide (10 ≤ argsP.length) && decide (6 ≤ argsQ.length) &&
          decide (argsP.getD 8 default = .n 10) &&
          sameVal (body.take i) (argsQ.getD 5 default) (argsP.getD 7 default) &&
          (List.range fsQ.length).all fun r =>
            sqArmOk (arms.getD r []) (argsP.getD 9 default) (Ss.getD r 0) &&
              armOk (fsP.getD r "") (fsQ.getD r "") (Ss.getD r 0)
    | _, _, _ => false

theorem osSiteOk_spec {body : List Stmt} {i k m : ℕ} {Ss : List ℕ} (h : osSiteOk body i k m Ss = true) :
    m < k ∧ k < i ∧ Stmt.noRetList (body.take i) = true ∧
    ∃ x arms r0 fsP argsP retsP r1 fsQ argsQ retsQ r2,
      body.drop m = .match_ x arms :: r0 ∧
      body.drop k = .dispatch x fsP argsP retsP :: r1 ∧ body.drop i = .dispatch x fsQ argsQ retsQ :: r2 ∧
      fsQ.length = fsP.length ∧ fsQ.length ≤ arms.length ∧ arms.length < 64 ∧ 10 ≤ argsP.length ∧
      6 ≤ argsQ.length ∧ argsP.getD 8 default = .n 10 ∧
      sameVal (body.take i) (argsQ.getD 5 default) (argsP.getD 7 default) = true ∧
      ∀ r < fsQ.length, sqArmOk (arms.getD r []) (argsP.getD 9 default) (Ss.getD r 0) = true ∧
        armOk (fsP.getD r "") (fsQ.getD r "") (Ss.getD r 0) = true := by
  unfold osSiteOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmk, hki⟩, hnr⟩, h⟩ := h
  refine ⟨hmk, hki, hnr, ?_⟩
  split at h
  · rename_i y arms r0 x fsP argsP retsP r1 x' fsQ argsQ retsQ r2 hm hk hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hl⟩, hla⟩, h64⟩, hp⟩, hq⟩, h8⟩, h5⟩, harm⟩ := h
    exact ⟨y, arms, r0, fsP, argsP, retsP, r1, fsQ, argsQ, retsQ, r2, hm, hk, hi, hl, hla, h64, hp,
      hq, h8, h5, fun r hr => harm r hr⟩
  · exact absurd h (by simp)

/-- **`open_stacked`'s decided check**: function `j` has eleven parameters and the window table
at argument `10` in its precondition, each site `(i, k, m, Ss)` is `osSiteOk`, and the analysis
accepts it with the `level_queries` dispatches as sites. -/
def osOkF (g : Fn) (sites : List (ℕ × ℕ × ℕ × List ℕ)) : Bool :=
  decide (g.params = (List.range 11).map V.n) && decide ((10, 1) ∈ (guestTab.sig g.name).xpre) &&
    sites.all (fun p => osSiteOk g.body p.1 p.2.1 p.2.2.1 p.2.2.2) &&
    chkFnX guestTab [] (sites.map (·.1)) g

/-- `osOkF` of function `j`. -/
noncomputable def osOk (j : ℕ) (sites : List (ℕ × ℕ × ℕ × List ℕ)) : Bool :=
  osOkF (coreProgram.getD j default) sites

/-- **`open_stacked`'s obligations**, from its decided check. -/
theorem os_obl {j : ℕ} {sites : List (ℕ × ℕ × ℕ × List ℕ)} (hok : osOk j sites = true) :
    OblFn (coreProgram.getD j default) := by
  simp only [osOk, osOkF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hp, hx⟩, hs⟩, hc⟩ := hok
  apply oblFn_of_chkX hc (fun _ _ _ _ _ _ _ p hp => absurd hp List.not_mem_nil)
  intro κ L _ h2 C σ hC hpre i hi st ss hd hl
  obtain ⟨⟨i', k, m, Ss⟩, hik, rfl⟩ := List.mem_map.mp hi
  obtain ⟨hmk, hki, hnr, x, arms, r0, fsP, argsP, retsP, r1, fsQ, argsQ, retsQ, r2, hdm, hdk, hdi,
    hlen, hla, h64, hlP, hlQ, h8, h5, harm⟩ := osSiteOk_spec (hs _ hik)
  rw [hdi] at hd
  obtain ⟨rfl, -⟩ := List.cons.inj hd
  have hwt : WinTabs L.read (σ (.n 10)) := by
    have := hpre.1.2.2 (10, 1) hx (by rw [hp]; simp)
    rw [hp, getD_range_map (by norm_num : 10 < 11)] at this
    exact this.2.1 rfl
  have hdisp := holds_at hki hnr hdk hl
  simp only [Stmt.HoldsList, Stmt.Holds, and_true] at hdisp
  obtain ⟨r', hr', hxr', hCr⟩ := hdisp
  have hmat := holds_at (hmk.trans hki) hnr hdm hl
  simp only [Stmt.HoldsList, Stmt.Holds, and_true] at hmat
  obtain ⟨r'', hr'', hxr'', harmH⟩ := (holdsArms_iff x arms 0 True (fun _ => True)).mp hmat
  intro r hr hxr _ sp hsp
  obtain ⟨hsq, ha⟩ := harm r hr
  obtain ⟨n, odd, base, d, cd, rfl, hodd, e, he, he1, hd, hcd, hcov⟩ :=
    armOk_spec ha (by rw [List.getD_eq_getElem _ _ hr]; exact hsp)
  have hrr : r' = r := by
    rw [← gen_pow_eq_ofK] at hxr' hxr
    exact gen_pow_inj (by omega) (by omega) (hxr'.symm.trans hxr)
  subst hrr
  have hrr' : r'' = r' := by
    rw [Nat.zero_add, ← gen_pow_eq_ofK] at hxr''
    rw [← gen_pow_eq_ofK] at hxr
    exact gen_pow_inj (by omega) (by omega) (hxr''.symm.trans hxr)
  subst hrr'
  have harmH' : Stmt.HoldsList C L.read σ (arms.getD r'' []) True (fun _ => True) := by
    rw [List.getD_eq_getElem _ _ hr'']
    exact harmH
  have hSg := sqArmOk_spec hsq harmH'
  have hrel := (hC _ _ _ hCr).1
  rw [List.getElem_eq_getD (fallback := ""), ← he1] at hrel
  rw [← hd, ← hcd] at hcov
  have hw := lp_walk (h2.trans maxLogMem_le) L he hodd hcov
    (by rw [getD_map_lt (by omega), h8]; exact hwt)
    (by rw [getD_map_lt (by omega)]; exact hSg) hrel
  simp only [XSpec.Holds]
  rw [getD_map_lt (by omega), sameVal_spec hnr hl h5, ← getD_map_lt (σ := σ) (l := argsP) (i := 7)
    (by omega), ← hd, ← hcd]
  exact hw

end
end LeanVM.Guest.Compiled.Obl
