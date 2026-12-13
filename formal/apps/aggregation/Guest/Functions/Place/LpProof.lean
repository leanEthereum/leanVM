/-
  Guest.Functions.Place.LpProof

  `level_positions` placed at every frame pointer (`lp_placed`).
-/

module

public import Guest.Functions.Place.Lp
import Guest.Memory.PopsNil
import Guest.Functions.Whir.Commit
public import Guest.Functions.Whir.DataSpec
import Guest.StmtsAppend
public import Guest.Functions.Place.SqAtE
public import Guest.Functions.Whir.HelperTables
import Guest.Functions.Whir.CSqLoop
public import Guest.Functions.Whir.LpSound
import Guest.Exact.Free
import Guest.Memory.GuestWf
import Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Ring

/-!
# `level_positions`, placed

`lp_placed`: at every frame pointer, the specialization's walk is straight-line (its squeeze run
allocated, the sponge's pointer `t0` stored in row `1`, the decoders' group, the last row loaded and returned);
on every memory holding its squeeze run (row `1 + t` the pointer `lpPtr … t`: `t0`, then the loop's output
runs), the decoders' runs, the loop's output runs and the caller's words, it relates its arguments to the last
row's pointer in `lpN` words, the group placed by `os_sq_groupE`. `lp_placedQ`: by a tree whose nodes satisfy a
node predicate its exact nodes satisfy, the loop's iteration `t` at its words (`SqIterF`), the decoders placed
loading from the caller's words they read (`lpCellsV`); `lp_placedE` at `ExactAt`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open Common.Transcript
open Common

@[expose] public section

/-! ## Square and multiply, honestly -/

/-- The values of the square-and-multiply chain on `X` from `X^a`. -/
def lqPowVals (X : E) : List Bool → ℕ → List E
  | [], _ => []
  | true :: ds, a => [X ^ (2 * a), X ^ (2 * a + 1)] ++ lqPowVals X ds (2 * a + 1)
  | false :: ds, a => [X ^ (2 * a)] ++ lqPowVals X ds (2 * a)

theorem lqPowVals_length (X : E) : ∀ (ds : List Bool) (a : ℕ),
    (lqPowVals X ds a).length = ds.length + (ds.filter id).length
  | [], _ => rfl
  | true :: ds, a => by simp [lqPowVals, lqPowVals_length X ds]; omega
  | false :: ds, a => by simp [lqPowVals, lqPowVals_length X ds]; omega

/-- **The square-and-multiply chain, honestly.** -/
theorem lq_powSteps_complete {C : CallRel} {rd : Reader} {σ : Val} (x : ℕ) :
    ∀ (ds : List Bool) (acc k a : ℕ), σ (.n acc) = σ (.n x) ^ a →
    (∀ j < (lqPowVals (σ (.n x)) ds a).length,
      σ (.n (k + j)) = (lqPowVals (σ (.n x)) ds a).getD j 0) →
    AllOk C rd σ (osPowSteps x ds acc k).1 ∧
      σ (.n (osPowSteps x ds acc k).2) = σ (.n x) ^ digitsVal ds a
  | [], _, _, _, ha, _ => ⟨allOk_nil, ha⟩
  | true :: ds, acc, k, a, ha, hv => by
    have v0 := hv 0 (by simp [lqPowVals])
    have v1 := hv 1 (by simp [lqPowVals])
    simp only [lqPowVals, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, Nat.add_zero] at v0 v1
    have := lq_powSteps_complete (C := C) (rd := rd) x ds (k + 1) (k + 2) (2 * a + 1) v1
      (fun j hj ↦ by
        have := hv (j + 2) (by simp [lqPowVals]; omega)
        simp only [lqPowVals, List.cons_append, List.nil_append, List.getD_cons_succ] at this
        rw [show k + 2 + j = k + (j + 2) by ring, this])
    simp only [osPowSteps, ↓reduceIte, allOk_cons, Whir.StmtOk, osMul, Atom.Holds]
    refine ⟨⟨by rw [v0, ha, ← pow_add]; ring_nf, by rw [v1, v0]; ring, this.1⟩, ?_⟩
    rw [this.2]; rfl
  | false :: ds, acc, k, a, ha, hv => by
    have v0 := hv 0 (by simp [lqPowVals])
    simp only [lqPowVals, List.cons_append, List.nil_append, List.getD_cons_zero,
      Nat.add_zero] at v0
    have := lq_powSteps_complete (C := C) (rd := rd) x ds k (k + 1) (2 * a) v0 (fun j hj ↦ by
      have := hv (j + 1) (by simp [lqPowVals]; omega)
      simp only [lqPowVals, List.cons_append, List.nil_append, List.getD_cons_succ] at this
      rw [show k + 1 + j = k + (j + 1) by ring, this])
    simp only [osPowSteps, Bool.false_eq_true, ↓reduceIte, allOk_cons, Whir.StmtOk, osMul, Atom.Holds]
    refine ⟨⟨by rw [v0, ha, ← pow_add]; ring_nf, this.1⟩, ?_⟩
    rw [this.2]; simp [digitsVal]

/-! ## The body -/

theorem lpBodyA_straight (d cd : ℕ) (loop : FnId) :
    (lpBodyA d cd loop).all Main.Stmt.straight = true := rfl

theorem lpBodyA_allocs (d cd : ℕ) (loop : FnId) :
    (lpBodyA d cd loop).filterMap Main.Stmt.allocSz = [(.n 7, .inr (.n 6))] := rfl

theorem lpBodyA_addrs (d cd : ℕ) (loop : FnId) :
    (lpBodyA d cd loop).filterMap Main.Stmt.addrS = [] := rfl

theorem lpBodyA_calls (d cd : ℕ) (loop : FnId) :
    (lpBodyA d cd loop).filterMap Main.Stmt.callS =
      [(none, dqwName d cd, [.n 0, .n 2, .n 3], []),
        (some (.n 9), loop, [.n 10, .n 4, .n 7, .n 2, .n 3], [])] := rfl

theorem lpBodyA_hints (d cd : ℕ) (loop : FnId) :
    (lpBodyA d cd loop).filterMap hintS = [.allocDyn (.n 7) (.n 6)] := rfl

theorem lpBodyA_loads (d cd : ℕ) (loop : FnId) :
    (lpBodyA d cd loop).filterMap Stmt.loadS = [((.n 7 : V), 1), ((.n 11 : V), 0)] := rfl

theorem lp_addr (b e t : ℕ) : (ofK (addressOfIndex b) * gen ^ e).limb 0 * addressOfIndex t =
    addressOfIndex (b + e + t) := by
  rw [gen_pow_eq_ofK, limb0_mul_ofK, limb_ofK]
  simp only [Fin.val_zero, ↓reduceIte, Common.Parameters.addressOfIndex, ← pow_add]

theorem lp_logG_gw {e : ℕ} (he : e < 2 ^ 64 - 1) : logG (gw e) = e := by
  rw [Whir.gw_eq (by unfold u128Bound; omega), logG_gen_pow he]

/-- **`level_positions`' loop ends with its tail call**: it is a loop helper. -/
theorem lpLoop_isLoop {d cd : ℕ} {loop : FnId} {fn : Fn} (hf : coreProgram.find? loop = some fn)
    (hb : fn.body = lpLoopBody d cd loop) : coreProgram.loop loop = true := by
  have hn : fn.id = loop := by simpa using List.find?_some hf
  rw [Program.loop_of_find? hf, Fn.loop, hb, hn]
  simp [lpLoopBody, sqLoopBody, osLoopTail, List.reverse_append]

/-- **`level_positions` ends with its returns**: it is no loop helper. -/
theorem lp_notLoop {d cd : ℕ} {name loop : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = lpBody d cd loop) : coreProgram.loop name = false := by
  rw [Program.loop_of_find? hf, Fn.loop, hb]
  simp [lpBody, List.reverse_append]

/-! ## Placed -/

/-- **The words `level_positions`' decoders read**, of its records at `qv` and its window table at `tabs`: squeeze
`j`'s positions at `j·(128/d) + i` and their window pointers `qWins` past them, the table's `256` words. -/
def lpCellsV (qv tabs : E) (S d i : ℕ) : Prop :=
  (∃ k < S * (128 / d), qv.limb 0 * addressOfIndex k = addressOfIndex i ∨
      qv.limb 0 * addressOfIndex (qWins + k) = addressOfIndex i) ∨
    ∃ j < 256, tabs.limb 0 * addressOfIndex j = addressOfIndex i

/-- **`level_positions`' own words**: its squeeze run at `g^sqzE` of `S + 1` words, its loop's guard, the last row. -/
def LpOwnF (sqzE S : ℕ) (σ : Val) : Prop :=
  σ (.n 6) = gen ^ (S + 1) ∧ σ (.n 7) = ofK (addressOfIndex sqzE) ∧ σ (.n 9) = gen + gen ^ S ∧
    σ (.n 10) = gen ∧ σ (.n 11) = ofK (addressOfIndex sqzE) * gen ^ S

/-- The squeeze run's words, `level_positions` entered at `fp`: row `0` unused, row `1 + t` the pointer `lpPtr … t`. -/
def lpRows (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop : FnId) (S d cd fp : ℕ) (t0 : E) : List E :=
  0 :: (List.range S).map (lpPtr fs cert name loop S d cd fp t0)

theorem lpRows_length (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop : FnId) (S d cd fp : ℕ) (t0 : E) :
    (lpRows fs cert name loop S d cd fp t0).length = S + 1 := by
  simp [lpRows]

theorem lpRows_get {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name loop : FnId} {S d cd fp : ℕ} {t0 : E}
    {t : ℕ} (ht : t < S) :
    (lpRows fs cert name loop S d cd fp t0)[1 + t]'(by simp [lpRows]; omega) =
      lpPtr fs cert name loop S d cd fp t0 t := by
  simp [lpRows, Nat.add_comm 1 t]

/-- **`level_positions` at one specialization, placed at `fp`, its nodes satisfying `Q rd`**: by a tree popping
nothing; its squeeze run's row `1 + t` the pointer `lpPtr … t` (the sponge `S0`'s `t0`, then the loop's output
runs), its squeezes' words `w j`, `w (1 + t)` the challenge of the squeeze state `t + 1` from `S0`; `Q rd` of its
own exact node at its words (`hQn`, `LpOwnF`), of each exact iteration at its words (`hQ`, `SqIterF`), of the
decoders' exact trees placed loading from the caller's words they read (`hQd`). -/
theorem lp_placedQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {name loop : FnId}
    {S d cd : ℕ} (hlp : FnIs name (osParams 5) (lpBody d cd loop))
    (hl : FnIs loop (osParams 5) (lpLoopBody d cd loop)) (hS : 0 < S) (hSo : S < ordG) (hSB : S ≤ 64)
    (hpw : digitsVal (osPowDigits (128 / d)) 1 = 128 / d)
    (hdec : QwDecodeAtDE fs cert κ d cd (dqwName d cd)) (hfit : cert loop (.n 17) + 13 ≤ fs loop)
    {w : ℕ → E} {t0 : E} {S0 : KeccakState} (hw : ∀ t < S - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1)))
    {eq : ℕ} {tabs : E} {Lin : Layout} (fp : ℕ)
    (hreg : ∀ k < S * (128 / d), RegionL Lin (eq + k) ∧ RegionL Lin (eq + (qWins + k)))
    (hregt : ∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧ RegionL Lin i)
    (hreg0 : ∀ o, 8 ≤ o → o < 13 → ∃ i, t0.limb 0 * addressOfIndex o = addressOfIndex i ∧ RegionL Lin i)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → PtrAt rd t0 S0 ∧
      LpMem cert S d cd (lpDecPos fs name loop S d cd fp) w (ofK (addressOfIndex eq)) tabs rd)
    (Q : Reader → FnId → Val → Prop)
    (hQn : ∀ rd (σ : Val), LpOwnF (fp + fs name) S σ → ExactAt coreProgram rd name σ → Q rd name σ)
    (hQ : ∀ rd t (σ : Val), t < S - 1 → SqIterF (lpLvP d cd) (gen ^ (1 + t)) (gen ^ S)
        (ofK (addressOfIndex (fp + fs name))) (ofK (addressOfIndex eq) * gen ^ (lpLvP d cd).posOff) tabs
        (lpPtr fs cert name loop S d cd fp t0 t) (lpPtr fs cert name loop S d cd fp t0 (t + 1)) (sqStates S0 t) σ →
        ExactAt coreProgram rd loop σ → Q rd loop σ)
    (hQd : ∀ rd (t : Tree) args rets, t.name = sqDecName (lpLvP d cd) → t.Valid coreProgram rd args rets →
      t.PlacedIn coreProgram fs cert (fun i ↦ RegionL Lin i ∧ lpCellsV (ofK (addressOfIndex eq)) tabs S d i) →
      t.Every (ExactAt coreProgram rd) → t.Every (Q rd)) :
    ∃ Lown : Layout,
      Within (lpRuns fs cert name loop S d cd S0 w fp ++ Lown) fp (lpN fs name loop S d cd) ∧
      DisjL (lpRuns fs cert name loop S d cd S0 w fp ++ Lown) ∧
      ∀ rd, LowDef κ rd → MemL rd (lpRuns fs cert name loop S d cd S0 w fp ++ Lown ++ Lin) →
        RelAtInPE coreProgram fs cert rd (Q rd) (RegionL Lin)
          (RegionL (lpRuns fs cert name loop S d cd S0 w fp)) fp (lpN fs name loop S d cd) name
          [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ S] [lpLast fs cert name loop S d cd fp t0] [] := by
  obtain ⟨fnL, hfL, hpL, hbL⟩ := hl
  obtain ⟨fn, hf, hps, hb⟩ := hlp
  have hll : coreProgram.loop loop = true := lpLoop_isLoop hfL hbL
  have hnl : coreProgram.loop name = false := lp_notLoop hf hb
  set lv : OsLv := lpLvP d cd with hlv
  have hpo : lv.posOff = 0 := rfl
  have hit : SqIterC lv := fun rd X N sqz queries tabs t t' S h1 h2 h3 h4 ↦
    let ⟨σ, hpar, hA, h5, hd, hg, hta, h6, h30⟩ := sqIterC'_holds lv hpw rd X N sqz queries tabs t t' S h1 h2 h3 h4
    ⟨σ, hA, hpar, h5, hd, hg, hta, h6, h30⟩
  have hdec' : QwDecodeAtDE fs cert κ lv.depth lv.capDepth (sqDecName lv) := hdec
  set P := 128 / d with hP
  set b := lpKidsAt fs name S fp with hbdef
  set sqzE := fp + fs name with hsqzE
  set sqz : E := ofK (addressOfIndex sqzE) with hsqz
  set W : List E := lpRows fs cert name loop S d cd fp t0 with hW
  set queries : E := ofK (addressOfIndex eq) with hqs
  set Lk : Layout := (sqzE, W) :: Lin with hLk
  have hO : ordG = 2 ^ 64 - 1 := rfl
  have hS64 : S + 1 < 2 ^ 64 - 1 := by omega
  have hsp : sqPer lv = P := rfl
  have hdn : sqDecName (lpLv d cd) = dqwName d cd := rfl
  have hdp : (default : OsLv).posOff = 0 := rfl
  have hlvP : lpLvP d cd = lpLv d cd := rfl
  have hWl : W.length = S + 1 := lpRows_length ..
  have hrowM : ∀ rd, MemL rd Lk → ∀ t < S, LoadHolds rd sqz (1 + t) (lpPtr fs cert name loop S d cd fp t0 t) := by
    intro rd hm t ht
    have h := hm _ List.mem_cons_self (1 + t) (by rw [hWl]; omega)
    rwa [lpRows_get ht] at h
  -- the group
  have hgroup := os_sq_groupE fs cert κ hfL hpL hbL hll hit Q hdec' hfit
    (n := S) (by omega) hSo S0 t0 hw
    (w := w) (sqz := sqz) (tabs := tabs) (eq := eq) (Lk := Lk) b
    (fun rd hl hm ↦ by
      have hM := hmem rd hl (fun q hq ↦ hm q (List.mem_cons_of_mem _ hq))
      refine ⟨hM.2.1, ⟨hM.1, fun t ht ↦ ⟨?_, ?_⟩⟩, fun j hj i hi ↦ ?_⟩
      · rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hrowM rd hm t (by omega)
      · rw [loadHolds_mul_gen_pow, show 1 + t + 1 = 1 + (t + 1) by omega]
        exact hrowM rd hm (t + 1) (by omega)
      · have := (hM.2.2 j hj i hi).1
        rw [hpo, pow_zero, mul_one, ← pow_mul, loadHolds_mul_gen_pow]
        exact this)
    (fun j hj1 hj t ht ↦ ⟨sqzE + j + t, by rw [lp_addr],
      ⟨(sqzE, W), List.mem_cons_self, by omega, by rw [hWl]; omega⟩⟩)
    (fun o h1 h2 ↦ let ⟨i, hi, q, hq, hq1, hq2⟩ := hreg0 o h1 h2
      ⟨i, hi, q, List.mem_cons_of_mem _ hq, hq1, hq2⟩)
    (Rd := fun i ↦ RegionL Lin i ∧ lpCellsV queries tabs S d i)
    (fun i hi ↦ by
      obtain ⟨q, hq, h1, h2⟩ := hi.1
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩)
    (fun j hj t ht ↦ by
      have ht' : t < P := ht
      have hk : j * P + t < S * P := by
        have := Nat.mul_le_mul_right P (show j + 1 ≤ S by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hpo, hsp, show eq + 0 + j * P + t = eq + (j * P + t) by omega]
      exact ⟨(hreg _ hk).1, Or.inl ⟨j * P + t, hk, Or.inl (Main.addr_ofK _ _)⟩⟩)
    (fun j hj t ht ↦ by
      have ht' : t < P := ht
      have hk : j * P + t < S * P := by
        have := Nat.mul_le_mul_right P (show j + 1 ≤ S by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hpo, hsp, show eq + 0 + j * P + (qWins + t) = eq + (qWins + (j * P + t)) by omega]
      exact ⟨(hreg _ hk).2, Or.inl ⟨j * P + t, hk, Or.inr (Main.addr_ofK _ _)⟩⟩)
    (fun t ht ↦ by
      obtain ⟨i, hi, hR⟩ := hregt t ht
      exact ⟨i, hi, hR, Or.inr ⟨t, ht, hi⟩⟩)
  -- the honest values
  set tL : E := lpLast fs cert name loop S d cd fp t0 with htL
  set vals : List E := [w 0, t0, queries, tabs, gen ^ S, gw 1, gen ^ S * gw 1, sqz, gw 1, gw 1 + gen ^ S,
    gw 1, sqz * gen ^ S, tL] with hvals
  set σ : Val := fun v ↦ if v.path = [] ∧ v.tag = 0 then vals.getD v.idx 0 else 0 with hσ
  have hv : ∀ i, σ (.n i) = vals.getD i 0 := fun i ↦ by simp [hσ]
  have hg1 : gw 1 = gen := by rw [Whir.gw_eq (by unfold u128Bound; norm_num), pow_one]
  -- the walk
  have hst := lpBodyA_straight d cd loop
  have hwalk : walk σ fn.body = .ret ((lpBodyA d cd loop).flatMap (Main.slEvs σ)) [.n 12] := by
    rw [hb, lpBody_split]; exact Main.walk_straight σ _ _ hst
  set es := (lpBodyA d cd loop).flatMap (Main.slEvs σ) with hes_def
  obtain ⟨i1, i2, i3, i4⟩ := Main.straight_parts σ _ hst
  have h6 : σ (.n 6) = gen ^ (S + 1) := by simp [hv, hvals, hg1, pow_succ]
  have h7 : σ (.n 7) = sqz := by simp [hv, hvals]
  have h9 : σ (.n 9) = gen + gen ^ S := by simp [hv, hvals, hg1]
  have h11 : σ (.n 11) = sqz * gen ^ S := by simp [hv, hvals]
  have hal : allocs σ es = [S + 1] := by
    rw [i2, lpBodyA_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, h6, logG_gen_pow hS64]
  have hcalls : calls es = [⟨dqwName d cd, [.n 0, .n 2, .n 3], [], true⟩,
      ⟨loop, [.n 10, .n 4, .n 7, .n 2, .n 3], [], decide (gen + gen ^ S ≠ 0)⟩] := by
    rw [i4, lpBodyA_calls]
    simp [Main.mkCall, h9]
  have hown : ∀ k < S + 1, ownData cert fp (fp + fs name) name (allocs σ es) es (sqzE + k) :=
    fun k hk => by
      rw [hal]
      exact Or.inl ⟨(S + 1, fp + fs name), by simp [bases], by omega, by simp only; omega⟩
  -- the group's calls
  obtain ⟨LownG, hWG, hDG, hKG⟩ := hgroup hQ hQd σ
    ⟨dqwName d cd, [.n 0, .n 2, .n 3], [], true⟩
    ⟨loop, [.n 10, .n 4, .n 7, .n 2, .n 3], [], decide (gen + gen ^ S ≠ 0)⟩ rfl rfl
    (by simp [hv, hvals, hqs, lpLv, hdp]) rfl rfl rfl
    (by simp [hv, hvals, hg1, hqs, lpLv, hdp]) rfl
  set runs := sqGroupRuns fs cert lv loop S b S0 w with hruns
  have hrunsE : lpRuns fs cert name loop S d cd S0 w fp = runs := rfl
  rw [hrunsE]
  refine ⟨(sqzE, W) :: LownG, ?_, ?_, fun rd hlow hL => ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · have := hWG q (List.mem_append_left _ hq)
      unfold lpN; simp only [hbdef, lpKidsAt, hdn, hlvP] at this ⊢; omega
    · simp only [hWl, lpN]; omega
    · have := hWG q (List.mem_append_right _ hq)
      unfold lpN; simp only [hbdef, lpKidsAt, hdn, hlvP] at this ⊢; omega
  · have hc : DisjL ((sqzE, W) :: (runs ++ LownG)) := by
      unfold DisjL
      refine List.pairwise_cons.mpr ⟨fun q hq => Or.inl ?_, hDG⟩
      have := hWG q hq
      simp only [hWl, hbdef, lpKidsAt] at this ⊢; omega
    exact List.Pairwise.perm hc List.perm_middle.symm fun h => Or.symm h
  have hLin : MemL rd Lin := fun q hq => hL q (List.mem_append_right _ hq)
  have hE : ReadsAt rd sqz W :=
    hL (_, _) (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hLk : MemL rd Lk := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hE
    · exact hLin q hq
  have hM := hmem rd hlow hLin
  have hrowM' := hrowM rd hLk
  have hSrow : LoadHolds rd (sqz * gen ^ S) 0 tL := by
    rw [loadHolds_mul_gen_pow, Nat.add_zero, show S = 1 + (S - 1) by omega]
    exact hrowM' (S - 1) (by omega)
  have hholds : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False (fun r ↦ r = [tL]) := by
    rw [hb, lpBody_split, holdsList_flat_ret _ (lpBodyA_flat d cd loop)]
    refine ⟨?_, ?_⟩
    · simp only [lpBodyA, osLoopCallR, allOk_cons, allOk_nil, and_true, StmtOk,
        Atom.Holds, List.map_cons, List.map_nil, List.nil_append,
        List.cons_append, implies_true, osLd, osCst, osMul, osAdd, hv]
      simp [hvals, hg1]
      exact ⟨by simpa [lpPtr, sqPtr] using hrowM' 0 hS,
        isInK_add (by rw [← pow_one gen]; exact gen_pow_isInK 1) (gen_pow_isInK S), hSrow⟩
    · simp [hv, hvals]
  have hes : ∀ e ∈ es, e.Holds rd σ := by
    have := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf))
      hholds
    rw [hwalk] at this
    exact fun e he => (this.1 e he).1
  -- the window pointers
  have hWp : MemL rd (sqW fs cert lv loop S eq b) := by
    intro q hq
    simp only [sqW, List.mem_singleton] at hq
    subst hq
    intro k hk
    simp only [sqWinPtrs, List.length_map, List.length_range] at hk
    have hP0 : 0 < P := by
      rcases Nat.eq_zero_or_pos P with h | h
      · rw [hsp, h, Nat.mul_zero] at hk; omega
      · exact h
    have hj : k / P < S := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; rw [hsp] at hk; exact hk)
    have hi : k % P < P := Nat.mod_lt _ hP0
    have := (hM.2.2 (k / P) hj (k % P) hi).2
    rw [Nat.div_add_mod'] at this
    simp only [sqWinPtrs, List.getElem_map, List.getElem_range, hpo, Nat.add_zero]
    exact (loadHolds_ofK_iff (by omega)).mp this
  -- the group's kids
  have hK := hKG rd (fun i ↦ RegionL Lin i ∨ ownData cert fp (fp + fs name) name (allocs σ es) es i)
    (fun _ ↦ False) hlow
    (fun q hq ↦ hL q (by
      rcases List.mem_append.mp hq with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
    (Main.memL_append.mpr ⟨hLk, hWp⟩)
    (fun i hi ↦ Or.inl (by
      obtain ⟨q, hq, h1, h2⟩ := hi
      have hq' : q ∈ ((sqzE, W) :: Lin) ++ sqW fs cert lv loop S eq b := hq
      rcases List.mem_append.mp hq' with hq | hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · right
          have := hown (i - sqzE) (by simp only [hWl] at h2; omega)
          rwa [show sqzE + (i - sqzE) = i by omega] at this
        · exact Or.inl ⟨q, hq, h1, h2⟩
      · simp only [sqW, List.mem_singleton] at hq
        subst hq
        simp only [sqWinPtrs, List.length_map, List.length_range, hpo, Nat.add_zero] at h1 h2
        left
        have := (hreg (i - (eq + qWins)) (by rw [hsp] at h2; omega)).2
        rwa [show eq + (qWins + (i - (eq + qWins))) = i by omega] at this))
  have hnw := walk_noWit (σ := σ) fn.body (by rw [hb]; rfl)
  rw [hwalk] at hnw
  have hrel := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (Q := Q rd) (pss := [[], []]) (ps := [])
    (R := RegionL Lin) (D := RegionL runs) (Dk := RegionL runs)
    (N := fs (sqDecName lv) + sqTot fs lv loop (S - 1) 0) (fp := fp)
    (args := [w 0, t0, queries, tabs, gen ^ S]) (rets := [tL])
    coreProgram_wf hf (Or.inl hnl)
    (by rw [hps]; simp [osParams, List.range_succ, hv, hvals]) hwalk
    (by simp [hv, hvals]) hes
    (by rw [hal, i1, lpBodyA_allocs]; simp [bases, h7, hsqz, hsqzE])
    (fun q hq => by rw [i3, lpBodyA_addrs] at hq; simp at hq)
    (by
      have hb' : fp + fs name + (allocs σ es).sum = b := by
        rw [hal]; simp [hbdef, lpKidsAt]
      rw [hcalls, hb']
      exact hK)
    (fun A hA => by
      rw [loadAddrs_straight σ _ hst, lpBodyA_loads] at hA
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl
      · refine ⟨sqzE + 1, ?_, Or.inl (hown _ (by omega))⟩
        rw [h7, hsqz, Main.addr_ofK]
      · refine ⟨sqzE + S + 0, ?_, Or.inl ?_⟩
        · rw [h11, hsqz, lp_addr]
        · exact hown _ (by omega))
    (fun i hi => Or.inr hi) (splice_nil_of _ _ hnw (by simp))
    (hQn rd σ ⟨h6, h7, h9, by simp [hv, hvals, hg1], h11⟩ (exactAt_of_walk hf hwalk fun e he =>
      evs_exact_of_hints (σ := σ) (pre := lpBodyA d cd loop)
        (fun x hx => by rw [lpBodyA_hints] at hx; simp only [List.mem_singleton] at hx; subst hx; rfl) e he rd))
  rw [hal] at hrel
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hrel
  exact hrel

/-- **`level_positions` at one specialization, placed at `fp`, exact**: by a tree popping nothing whose
every node is exact on the memory (`lp_placedQ` at `ExactAt`). -/
theorem lp_placedE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {name loop : FnId}
    {S d cd : ℕ} (hlp : FnIs name (osParams 5) (lpBody d cd loop))
    (hl : FnIs loop (osParams 5) (lpLoopBody d cd loop)) (hS : 0 < S) (hSo : S < ordG) (hSB : S ≤ 64)
    (hpw : digitsVal (osPowDigits (128 / d)) 1 = 128 / d)
    (hdec : QwDecodeAtDE fs cert κ d cd (dqwName d cd)) (hfit : cert loop (.n 17) + 13 ≤ fs loop)
    {w : ℕ → E} {t0 : E} {S0 : KeccakState} (hw : ∀ t < S - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1)))
    {eq : ℕ} {tabs : E} {Lin : Layout} (fp : ℕ)
    (hreg : ∀ k < S * (128 / d), RegionL Lin (eq + k) ∧ RegionL Lin (eq + (qWins + k)))
    (hregt : ∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧ RegionL Lin i)
    (hreg0 : ∀ o, 8 ≤ o → o < 13 → ∃ i, t0.limb 0 * addressOfIndex o = addressOfIndex i ∧ RegionL Lin i)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → PtrAt rd t0 S0 ∧
      LpMem cert S d cd (lpDecPos fs name loop S d cd fp) w (ofK (addressOfIndex eq)) tabs rd) :
    ∃ Lown : Layout,
      Within (lpRuns fs cert name loop S d cd S0 w fp ++ Lown) fp (lpN fs name loop S d cd) ∧
      DisjL (lpRuns fs cert name loop S d cd S0 w fp ++ Lown) ∧
      ∀ rd, LowDef κ rd → MemL rd (lpRuns fs cert name loop S d cd S0 w fp ++ Lown ++ Lin) →
        RelAtInPE coreProgram fs cert rd (ExactAt coreProgram rd) (RegionL Lin)
          (RegionL (lpRuns fs cert name loop S d cd S0 w fp)) fp (lpN fs name loop S d cd) name
          [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ S] [lpLast fs cert name loop S d cd fp t0] [] :=
  lp_placedQ fs cert κ hlp hl hS hSo hSB hpw hdec hfit hw fp hreg hregt hreg0 hmem
    (fun rd ↦ ExactAt coreProgram rd) (fun _ _ _ h ↦ h) (fun _ _ _ _ _ h ↦ h) (fun _ _ _ _ _ _ _ h ↦ h)

/-- **`level_positions` at one specialization, placed at `fp`** (`lp_placedE`). -/
theorem lp_placed (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {name loop : FnId}
    {S d cd : ℕ} (hlp : FnIs name (osParams 5) (lpBody d cd loop))
    (hl : FnIs loop (osParams 5) (lpLoopBody d cd loop)) (hS : 0 < S) (hSo : S < ordG) (hSB : S ≤ 64)
    (hpw : digitsVal (osPowDigits (128 / d)) 1 = 128 / d)
    (hdec : QwDecodeAtDE fs cert κ d cd (dqwName d cd)) (hfit : cert loop (.n 17) + 13 ≤ fs loop)
    {w : ℕ → E} {t0 : E} {S0 : KeccakState} (hw : ∀ t < S - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1)))
    {eq : ℕ} {tabs : E} {Lin : Layout} (fp : ℕ)
    (hreg : ∀ k < S * (128 / d), RegionL Lin (eq + k) ∧ RegionL Lin (eq + (qWins + k)))
    (hregt : ∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧ RegionL Lin i)
    (hreg0 : ∀ o, 8 ≤ o → o < 13 → ∃ i, t0.limb 0 * addressOfIndex o = addressOfIndex i ∧ RegionL Lin i)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → PtrAt rd t0 S0 ∧
      LpMem cert S d cd (lpDecPos fs name loop S d cd fp) w (ofK (addressOfIndex eq)) tabs rd) :
    ∃ Lown : Layout,
      Within (lpRuns fs cert name loop S d cd S0 w fp ++ Lown) fp (lpN fs name loop S d cd) ∧
      DisjL (lpRuns fs cert name loop S d cd S0 w fp ++ Lown) ∧
      ∀ rd, LowDef κ rd → MemL rd (lpRuns fs cert name loop S d cd S0 w fp ++ Lown ++ Lin) →
        RelAtIn coreProgram fs cert rd (RegionL Lin)
          (RegionL (lpRuns fs cert name loop S d cd S0 w fp)) fp (lpN fs name loop S d cd) name
          [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ S] [lpLast fs cert name loop S d cd fp t0] := by
  obtain ⟨Lown, hW, hD, hR⟩ := lp_placedE fs cert κ hlp hl hS hSo hSB hpw hdec hfit hw fp hreg hregt hreg0 hmem
  exact ⟨Lown, hW, hD, fun rd hl hm => RelAtInT.relAtIn (hR rd hl hm)⟩

/-! ## Every specialization -/

/-- The constants of `lpTable`'s entries the proof uses. -/
theorem lpTable_facts : ∀ e ∈ lpTable,
    digitsVal (osPowDigits (128 / e.2.2.1)) 1 = 128 / e.2.2.1 ∧
    (dqwName e.2.2.1 e.2.2.2, e.2.2.1, e.2.2.2) ∈ queryWindowsShapes := by
  decide +kernel

end
end LeanVM.Guest.Functions
