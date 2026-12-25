/-
  LeanVM.Guest.Compiled.Obl.Os

  The obligations of `open_stacked__L0` to `__L10`: at each level, the dispatch into
  `level_queries` gets the records' windows from the dispatch into `level_positions` before it.
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestU
public import LeanVM.Guest.B1.Whir.LpSound
public import LeanVM.Guest.B1.Whir.HelperAll
public import LeanVM.Guest.B1.Bits.QueryWindowsAll
public import LeanVM.Guest.B1.Opening.QueriesWalk
import LeanVM.Core.Value.Bits

/-!
# `open_stacked`

`open_stacked__L{m}` takes the window table `tabs` in relation `1` (B1's `WinTabs`). At each level
it matches on the rate's selector `x` for the rate's values (statement `m`, `level_rate`: arm `r`
sets the squeeze count `squeezes_g` to `g^S`, `S` the arm's), dispatches on `x` into
`level_positions` (statement `k`, on `[w0, fs0, queries, tabs, squeezes_g]`) and then into
`level_queries` (statement `i`, on the same `queries`). At arm `r`, `level_positions`' meaning (B1's
`lp_sound`, `MeaningLevelPositions`) puts the windows of the `S·192/d` queries its squeezes decode
in the records at `queries` (`qWins_of_lp`), which is `QWins` below `g^n` for the `n + 1` queries
of the `level_queries` arm (`lpCovers`), its `XSpec.lq pd q n`. `osSiteOk` decides a site, `os_obl`
gives `OblFn`.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Guest.B1.Whir LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `level_positions`' records -/

/-- The decode's numbers the records `0 .. n` at depth `d` and cap depth `cd` need of `sq`
squeezes. -/
def lpCovers (sq n d cd : ℕ) : Bool :=
  Nat.ble (n + 1) (sq * (192 / d)) && Nat.ble 1 (192 / d) &&
    digitsVal (osPowDigits (192 / d)) 1 == 192 / d && Nat.blt 0 sq && Nat.blt sq ordG &&
    queryWindowsShapes.contains (dqwName d cd, d, cd)

/-- **The records hold pointers to path windows**: those of every query `S·192/d` decodes
cover, the record of query `e` at `queries·g^e`. -/
theorem qWins_of_lp {rd : Reader} {S d cd n : ℕ} (hd : 1 ≤ 192 / d) (hq : n + 1 ≤ S * (192 / d))
    (hn : n < 992) {args rets : List E} (h : MeaningLevelPositions S d cd rd args rets) :
    QWins rd (d - cd) (args.getD 2 0) (gen ^ n) := by
  intro m e hm hm33 hem w hw
  obtain rfl : n = m := gen_pow_inj (by omega) (by omega) hm
  have hjj : e / (192 / d) < S := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have he : e / (192 / d) * (192 / d) + (qWins + e % (192 / d)) = qWins + e := by
    have := Nat.div_add_mod e (192 / d)
    rw [Nat.mul_comm] at this
    omega
  obtain ⟨rs, t, -, hdec0, -⟩ := h
  have hdec := hdec0 (e / (192 / d)) hjj
  simp only [MeaningDecodeQueryWindows] at hdec
  obtain ⟨-, p, hptr, hrun⟩ := hdec.2 (e % (192 / d)) (Nat.mod_lt _ (by omega))
  rw [loadHolds_mul_gen_pow, he] at hptr
  rw [loadHolds_unique hw hptr]
  exact winsP_of_run hrun

/-- **A call of `level_positions`** of `lpTable` at `[w0, t0, queries, tabs, g^S]`, the table at
`tabs`: the records below `g^n` at `queries` hold pointers to path windows, `n + 1` queries its
`S` squeezes cover. -/
theorem lp_walk {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {e : FnId × FnId × ℕ × ℕ}
    (he : e ∈ lpTable) {S n : ℕ} (hn : n < 992) (hcov : lpCovers S n e.2.2.1 e.2.2.2 = true)
    {args rets : List E} (hwt : WinTabs L.read (args.getD 3 0)) (hSg : args.getD 4 0 = gen ^ S)
    (hrel : coreProgram.Rel L.read e.1 args rets) :
    QWins L.read (e.2.2.1 - e.2.2.2) (args.getD 2 0) (gen ^ n) := by
  obtain ⟨hf, hl⟩ := lpTable_ok e he
  simp only [lpCovers, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.contains_iff_mem] at hcov
  obtain ⟨⟨⟨⟨⟨hq, hper⟩, hpw⟩, hs0⟩, hso⟩, hshape⟩ := hcov
  have hm := Whir.lp_sound hf hl hpw hs0 hso
    (fun a r ha hc ↦ decode_query_windows_all_holds _ hshape hκ L L.read rfl a r ha hc) hwt hSg hrel
  exact qWins_of_lp hper hq hn hm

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

/-- Arm `r`, after the statements `pre`: the `level_queries` arm `q` takes `XSpec.lq pd qi n` on
the `queries` (`argsQ[qi]`) of `level_positions` (`argsP[2]`), and the `level_positions` arm `p`
is one of `lpTable` at path depth `pd` covering its `n + 1` queries in `S` squeezes. -/
def armOk (pre : List Stmt) (argsP argsQ : List V) (p q : FnId) (S : ℕ) : Bool :=
  match xSpecOf q with
  | some (.lq pd qi n) =>
    Nat.blt qi argsQ.length && Nat.blt n 992 &&
      sameVal pre (argsQ.getD qi default) (argsP.getD 2 default) &&
      lpTable.any fun e => Nat.beq e.1 p && Nat.beq (e.2.2.1 - e.2.2.2) pd && lpCovers S n e.2.2.1 e.2.2.2
  | _ => false

theorem armOk_spec {pre : List Stmt} {argsP argsQ : List V} {p q : FnId} {S : ℕ} {sp : XSpec}
    (h : armOk pre argsP argsQ p q S = true) (hq : xSpecOf q = some sp) :
    ∃ pd qi n, sp = .lq pd qi n ∧ qi < argsQ.length ∧ n < 992 ∧
      sameVal pre (argsQ.getD qi default) (argsP.getD 2 default) = true ∧
      ∃ e ∈ lpTable, e.1 = p ∧ e.2.2.1 - e.2.2.2 = pd ∧ lpCovers S n e.2.2.1 e.2.2.2 = true := by
  unfold armOk at h
  rw [hq] at h
  match sp, h with
  | .lq pd qi n, h =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.any_eq_true] at h
    obtain ⟨⟨⟨hqi, hn⟩, hs⟩, e, he, ⟨h1, h2⟩, hc⟩ := h
    exact ⟨pd, qi, n, rfl, hqi, hn, hs, e, he, h1, h2, hc⟩

/-- The value `v` is a parameter of `g` its table entry puts in relation `1`, the window table. -/
def tabsOk (g : Fn) (v : V) : Bool :=
  (guestTab.sig g.id).xpre.any fun p =>
    Nat.beq p.2 1 && Nat.blt p.1 g.params.length && veq (g.params.getD p.1 default) v

theorem tabsOk_spec {g : Fn} {v : V} (h : tabsOk g v = true) {rd : Reader} {σ : Val}
    (hpre : guestU rd g.id (g.params.map σ)) : WinTabs rd (σ v) := by
  obtain ⟨p, hp, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hk
  obtain ⟨⟨h1, hl⟩, hv⟩ := hk
  have := hpre.1.2.2 p hp (by simpa using hl)
  rw [h1, getD_map_lt hl, eq_of_veq hv] at this
  exact this.2.1 rfl

/-- **A site of `open_stacked__L{m}` (`g`)**: statement `m` matches on `x`, its arm `r` setting
the squeeze count to `g^(Ss[r])`; statement `k > m` dispatches on `x` into `level_positions` on
`argsP`, with the window table its argument `3` and the squeeze count its argument `4`; statement
`i > k` dispatches on `x` into `level_queries` on `argsQ`, each arm `armOk`; the statements before
`i` return nowhere. -/
def osSiteOk (g : Fn) (i k m : ℕ) (Ss : List ℕ) : Bool :=
  Nat.blt m k && Nat.blt k i && Stmt.noRetList (g.body.take i) &&
    match g.body.drop m, g.body.drop k, g.body.drop i with
    | .match_ y arms :: _, .dispatch x fsP argsP _ :: _, .dispatch x' fsQ argsQ _ :: _ =>
        veq y x && veq x' x && Nat.beq fsQ.length fsP.length && Nat.ble fsQ.length arms.length &&
          Nat.blt arms.length 64 && Nat.blt 4 argsP.length && tabsOk g (argsP.getD 3 default) &&
          (List.range fsQ.length).all fun r =>
            sqArmOk (arms.getD r []) (argsP.getD 4 default) (Ss.getD r 0) &&
              armOk (g.body.take i) argsP argsQ (fsP.getD r 0) (fsQ.getD r 0) (Ss.getD r 0)
    | _, _, _ => false

theorem osSiteOk_spec {g : Fn} {i k m : ℕ} {Ss : List ℕ} (h : osSiteOk g i k m Ss = true) :
    m < k ∧ k < i ∧ Stmt.noRetList (g.body.take i) = true ∧
    ∃ x arms r0 fsP argsP retsP r1 fsQ argsQ retsQ r2,
      g.body.drop m = .match_ x arms :: r0 ∧
      g.body.drop k = .dispatch x fsP argsP retsP :: r1 ∧
      g.body.drop i = .dispatch x fsQ argsQ retsQ :: r2 ∧
      fsQ.length = fsP.length ∧ fsQ.length ≤ arms.length ∧ arms.length < 64 ∧ 4 < argsP.length ∧
      tabsOk g (argsP.getD 3 default) = true ∧
      ∀ r < fsQ.length, sqArmOk (arms.getD r []) (argsP.getD 4 default) (Ss.getD r 0) = true ∧
        armOk (g.body.take i) argsP argsQ (fsP.getD r 0) (fsQ.getD r 0) (Ss.getD r 0) = true := by
  unfold osSiteOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hmk, hki⟩, hnr⟩, h⟩ := h
  refine ⟨hmk, hki, hnr, ?_⟩
  split at h
  · rename_i y arms r0 x fsP argsP retsP r1 x' fsQ argsQ retsQ r2 hm hk hi
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hy, hx⟩, hl⟩, hla⟩, h64⟩, hp⟩, ht⟩, harm⟩ := h
    obtain rfl := eq_of_veq hy
    obtain rfl := eq_of_veq hx
    exact ⟨_, arms, r0, fsP, argsP, retsP, r1, fsQ, argsQ, retsQ, r2, hm, hk, hi, hl, hla, h64, hp,
      ht, fun r hr => harm r hr⟩
  · exact absurd h (by simp)

/-- **`open_stacked`'s decided check**: each site `(i, k, m, Ss)` an `osSiteOk`, and the analysis
accepts it with the `level_queries` dispatches as sites. -/
def osOkF (g : Fn) (sites : List (ℕ × ℕ × ℕ × List ℕ)) : Bool :=
  sites.all (fun p => osSiteOk g p.1 p.2.1 p.2.2.1 p.2.2.2) &&
    chkFnX guestTab [] (sites.map (·.1)) g

/-- `osOkF` of function `j`. -/
noncomputable def osOk (j : ℕ) (sites : List (ℕ × ℕ × ℕ × List ℕ)) : Bool :=
  osOkF (coreProgram.getD j default) sites

/-- **`open_stacked`'s obligations**, from its decided check. -/
theorem os_obl {j : ℕ} {sites : List (ℕ × ℕ × ℕ × List ℕ)} (hok : osOk j sites = true) :
    OblFn (coreProgram.getD j default) := by
  simp only [osOk, osOkF, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hs, hc⟩ := hok
  apply oblFn_of_chkX hc (fun _ _ _ _ _ _ _ p hp => absurd hp List.not_mem_nil)
  intro κ L _ h2 C σ hC hpre i hi st ss hd hl
  obtain ⟨⟨i', k, m, Ss⟩, hik, rfl⟩ := List.mem_map.mp hi
  obtain ⟨hmk, hki, hnr, x, arms, r0, fsP, argsP, retsP, r1, fsQ, argsQ, retsQ, r2, hdm, hdk, hdi,
    hlen, hla, h64, hlP, ht, harm⟩ := osSiteOk_spec (hs _ hik)
  rw [hdi] at hd
  obtain ⟨rfl, -⟩ := List.cons.inj hd
  have hwt := tabsOk_spec ht hpre
  have hdisp := holds_at hki hnr hdk hl
  simp only [Stmt.HoldsList, Stmt.Holds, and_true] at hdisp
  obtain ⟨r', hr', hxr', hCr⟩ := hdisp
  have hmat := holds_at (hmk.trans hki) hnr hdm hl
  simp only [Stmt.HoldsList, Stmt.Holds] at hmat
  obtain ⟨r'', hr'', hxr'', harmH⟩ := (holdsArms_iff x arms 0 True (fun _ => True)).mp hmat
  intro r hr hxr _ sp hsp
  obtain ⟨hsq, ha⟩ := harm r hr
  obtain ⟨pd, qi, n, rfl, hqi, hn, hsame, e, he, he1, hpd, hcov⟩ :=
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
  rw [List.getElem_eq_getD (fallback := 0), ← he1] at hrel
  have hw := lp_walk (h2.trans maxLogMem_le) L he hn hcov
    (by rw [getD_map_lt (by omega)]; exact hwt) (by rw [getD_map_lt (by omega)]; exact hSg) hrel
  simp only [XSpec.Holds]
  rw [getD_map_lt hqi, sameVal_spec hnr hl hsame, ← getD_map_lt (σ := σ) (l := argsP) (i := 2)
    (by omega), ← hpd]
  exact hw

end
end LeanVM.Guest.Compiled.Obl
