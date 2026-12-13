/-
  LeanVM.Guest.B1.Whir.CHonNamed

  open_stacked's named callees at their honest values: `opening_message`, `squeeze_point_from` and
  the rounds' `plain_round` from the run's sponges, on every memory holding the caller's words.
-/

module

public import LeanVM.Guest.B1.Whir.CHonBodyRun
public import LeanVM.Guest.B1.Place.ArmCalls
import LeanVM.Guest.B1.Whir.CHonLvCM
import LeanVM.Guest.B1.Whir.CHonMemFin
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Whir.CHonLvP
import LeanVM.Guest.B1.Whir.CHonLvs

/-!
# The named callees at their honest values

The calls' values of each block (`cvOf`, the body's at the honest data `cvLv` and `tailCV`) fix the named calls'
arguments and returns: a plain block's call statements are its frames (`calls_plain`); level `l`'s frames before
its positions are its rounds' `plain_round`s, then its `squeeze_point_from` at a non-final level or its
`opening_message` at the final one (`cv_level_mid`, `cv_level_fin`), the closing rounds' their `plain_round`s
(`osTlCallsA_spec`). With the reads of the run's words (`BodyFacts.reads_rnd`, `reads_fin`, `reads_ood`,
`reads_tail`), `named_of` gives `OsNamedA` through the sponge's data `Sp` on the run (`SpFacts`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## A plain block's frames -/

/-- A frame's call statement's variables, as `callVs` lists them. -/
def frameVs : Option V × FnId × List V × List V → List V
  | (none, _, a, r) => a ++ r
  | (some cv, _, a, _) => cv :: a

/-- **A plain block's call statements are its frames.** -/
theorem calls_plain : ∀ l : List Stmt, Arm.Plain l →
    l.filterMap callVs = (l.filterMap Main.Stmt.callS).map frameVs
  | [], _ => rfl
  | s :: l, h => by
    simp only [Arm.Plain, List.all_cons, Bool.and_eq_true] at h
    have ih := calls_plain l h.2
    match s, h.1 with
    | .atom _, _ => simpa only [List.filterMap_cons, callVs, Main.Stmt.callS] using ih
    | .call .., _ => simp only [List.filterMap_cons, callVs, Main.Stmt.callS, List.map_cons, frameVs, ih]
    | .callIf .., _ => simp only [List.filterMap_cons, callVs, Main.Stmt.callS, List.map_cons, frameVs, ih]
    | .ite .., _ => simpa only [List.filterMap_cons, callVs, Main.Stmt.callS] using ih
    | .match_ .., _ => simpa only [List.filterMap_cons, callVs, Main.Stmt.callS] using ih
    | .ret _, _ => simpa only [List.filterMap_cons, callVs, Main.Stmt.callS] using ih

/-- **A plain block's calls' values**, frame by frame. -/
theorem cvOf_plain {l : List Stmt} (h : Arm.Plain l) (σ : Val) :
    cvOf l σ = (l.filterMap Main.Stmt.callS).map fun x ↦ (frameVs x).map σ := by
  rw [cvOf, calls_plain l h, List.map_map]
  rfl

theorem callS_nil {l : List Stmt} (h : Arm.Plain l) (hc : l.filterMap callVs = []) :
    l.filterMap Main.Stmt.callS = [] := by
  rw [calls_plain l h] at hc
  exact List.map_eq_nil_iff.mp hc

theorem frameVs_none {x : Option V × FnId × List V × List V} (h : x.1 = none) :
    frameVs x = x.2.2.1 ++ x.2.2.2 := by
  obtain ⟨cv, f, a, r⟩ := x
  simp only at h
  subst h
  rfl

/-! ## The frames before a level's positions -/

theorem osCommit_callS (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : ∃ a r : List V,
    (osCommit c lvl lv s).1.filterMap Main.Stmt.callS = [(none, spfName lv.logCols, a, r)] ∧
    a.length = 3 ∧ r.length = 1 := by
  unfold osCommit
  dsimp only
  simp only [List.filterMap_append, Arm.callS_atoms (Arm.osStIn_atoms _ _ _), Arm.callS_atoms (Arm.osPad_atoms _ _),
    Arm.callS_atoms (Arm.osMatS_atoms _ _ _ _), List.nil_append]
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem osFinalMsg_callS (c : OsCfg) (s : OsSt) : ∃ a r : List V,
    (osFinalMsg c s).1.filterMap Main.Stmt.callS = [(none, omName (c.yrLen, 1), a, r)] ∧
    a.length = 3 ∧ r.length = 4 := by
  unfold osFinalMsg
  dsimp only
  simp only [List.filterMap_append, Arm.callS_atoms (Arm.osCurS_atoms _), Arm.callS_atoms (Arm.osPtr_atoms _),
    List.nil_append]
  exact ⟨_, _, rfl, rfl, by simp [osRun]⟩

theorem osPreA_split (c : OsCfg) (l : ℕ) :
    (osLevel c l (c.levels.getD l default) (osStAt c l)).1 =
      osPreA c l ++ ((osPositions c l (Arm.lvPosSt c l (osLvA c l) (osLvSt c l))).1 ++
        Arm.lvPost c l (osLvA c l) (osLvSt c l)) :=
  Arm.osLevel_split c l _ _

theorem osPreA_plain (c : OsCfg) (l : ℕ) : Arm.Plain (osPreA c l) := Arm.lvPre_plain c l _ _

/-- The frames before a level's positions: its rounds', then its message's. -/
theorem osPreA_callS (c : OsCfg) (l : ℕ) :
    (osPreA c l).filterMap Main.Stmt.callS = osRndCallsA c l ++
      (if l = c.yrLevel then osFinalMsg c
        (osRounds c (osLvA c l).foldsOff (osLvA c l).folds (osRates c l (osLvSt c l)).2).2
      else osCommit c l (osLvA c l)
        (osRounds c (osLvA c l).foldsOff (osLvA c l).folds (osRates c l (osLvSt c l)).2).2).1.filterMap
        Main.Stmt.callS := by
  unfold osPreA osRndCallsA
  dsimp only
  simp only [List.filterMap_append]
  rw [callS_nil (Arm.osRates_plain _ _ _) (osRates_calls _ _ _),
    callS_nil (Arm.osQGrind_plain _) (osQGrind_calls _)]
  simp only [List.nil_append, List.append_nil]

/-- Level `l`'s rounds' frames: one `plain_round` a round. -/
theorem osRndCallsA_spec (c : OsCfg) (l : ℕ) : (osRndCallsA c l).length = (osLvA c l).folds ∧
    ∀ x ∈ osRndCallsA c l, x.1 = none ∧ x.2.1 = fn_idx% «plain_round» ∧ x.2.2.1.length = 3 ∧
      x.2.2.2.length = 4 := by
  unfold osRndCallsA
  dsimp only
  rw [osRounds_eq]
  exact Arm.osTailRounds_callS _ _ _ _

/-- **A non-final level's calls' values**: its rounds' frames, then its `squeeze_point_from`'s. -/
theorem cv_level_mid (σ : Val) (c : OsCfg) {l : ℕ} (hl : l ≠ c.yrLevel) : ∃ (a r : List V) (rest : List (List E)),
    a.length = 3 ∧ r.length = 1 ∧
    cvOf (osLevel c l (c.levels.getD l default) (osStAt c l)).1 σ =
      (osRndCallsA c l).map (fun x ↦ (frameVs x).map σ) ++ ((a ++ r).map σ :: rest) ∧
    (osPreA c l).filterMap Main.Stmt.callS = osRndCallsA c l ++ [(none, spfName (osLvA c l).logCols, a, r)] := by
  obtain ⟨a, r, hcs, la, lr⟩ := osCommit_callS c l (osLvA c l)
    (osRounds c (osLvA c l).foldsOff (osLvA c l).folds (osRates c l (osLvSt c l)).2).2
  have hf : (osPreA c l).filterMap Main.Stmt.callS = osRndCallsA c l ++
      [(none, spfName (osLvA c l).logCols, a, r)] := by
    rw [osPreA_callS]
    simp only [hl, ↓reduceIte]
    rw [hcs]
  refine ⟨a, r, cvOf ((osPositions c l (Arm.lvPosSt c l (osLvA c l) (osLvSt c l))).1 ++
    Arm.lvPost c l (osLvA c l) (osLvSt c l)) σ, la, lr, ?_, hf⟩
  rw [osPreA_split, cvOf_append, cvOf_plain (osPreA_plain _ _), hf]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
    frameVs]

/-- **The final level's calls' values**: its rounds' frames, then its `opening_message`'s. -/
theorem cv_level_fin (σ : Val) (c : OsCfg) : ∃ (a r : List V) (rest : List (List E)),
    a.length = 3 ∧ r.length = 4 ∧
    cvOf (osLevel c c.yrLevel (c.levels.getD c.yrLevel default) (osStAt c c.yrLevel)).1 σ =
      (osRndCallsA c c.yrLevel).map (fun x ↦ (frameVs x).map σ) ++ ((a ++ r).map σ :: rest) ∧
    (osPreA c c.yrLevel).filterMap Main.Stmt.callS =
      osRndCallsA c c.yrLevel ++ [(none, omName (c.yrLen, 1), a, r)] := by
  obtain ⟨a, r, hcs, la, lr⟩ := osFinalMsg_callS c
    (osRounds c (osLvA c c.yrLevel).foldsOff (osLvA c c.yrLevel).folds
      (osRates c c.yrLevel (osLvSt c c.yrLevel)).2).2
  have hf : (osPreA c c.yrLevel).filterMap Main.Stmt.callS = osRndCallsA c c.yrLevel ++
      [(none, omName (c.yrLen, 1), a, r)] := by
    rw [osPreA_callS]
    simp only [↓reduceIte]
    rw [hcs]
  refine ⟨a, r, cvOf ((osPositions c c.yrLevel (Arm.lvPosSt c c.yrLevel (osLvA c c.yrLevel)
    (osLvSt c c.yrLevel))).1 ++ Arm.lvPost c c.yrLevel (osLvA c c.yrLevel) (osLvSt c c.yrLevel)) σ, la, lr, ?_, hf⟩
  rw [osPreA_split, cvOf_append, cvOf_plain (osPreA_plain _ _), hf]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
    frameVs]

/-! ## The rounds' calls' values -/

theorem tailCV_length : ∀ (pairs : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E),
    (tailCV pairs S sp cl cur ts).length = pairs.length
  | [], _, _, _, _, _ => rfl
  | p :: rest, S, sp, cl, cur, ts => by simp only [tailCV, List.length_cons, tailCV_length rest]

/-- **The rounds' calls' values, round `j`'s**: its sponge's pointer (`sp`, then the rounds' returned
`ts`) and claim, the cursor `2j` words on, and `plain_round`'s returns from the state after the
rounds before it. -/
theorem tailCV_getElem? : ∀ (pairs : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E)
    (j : ℕ), j < pairs.length → ∃ cl' : E, (tailCV pairs S sp cl cur ts)[j]? = some
      ([(sp :: ts).getD j 0, cur * gen ^ (2 * j), cl'] ++
        tailRets ((pairs.take j).foldl tailState S) (cur * gen ^ (2 * j)) cl' (pairs.getD j (0, 0))
          (ts.getD j 0))
  | [], _, _, _, _, _, _, h => absurd h (by simp)
  | p :: rest, S, sp, cl, cur, ts, 0, _ => ⟨cl, by simp [tailCV]⟩
  | p :: rest, S, sp, cl, cur, ts, j + 1, h => by
    obtain ⟨cl', e⟩ := tailCV_getElem? rest (tailState S p) (ts.getD 0 0)
      ((tailRets S cur cl p (ts.getD 0 0)).getD 2 0) (cur * gen ^ 2) ts.tail j (by simpa using h)
    refine ⟨cl', ?_⟩
    have hp : cur * gen ^ 2 * gen ^ (2 * j) = cur * gen ^ (2 * (j + 1)) := by
      rw [mul_gen_pow_add]; congr 2; omega
    simp only [tailCV, List.getElem?_cons_succ, e, List.take_succ_cons, List.foldl_cons, List.getD_cons_succ, hp,
      getD_cons_tail, getD_tail]

/-! ## The closing rounds' frames -/

/-- **The closing rounds' frames**: one `plain_round` a round, and their calls' values. -/
theorem osTlCallsA_spec (c : OsCfg) :
    (osTlCallsA c).length = c.yrLog ∧
    (∀ x ∈ osTlCallsA c, x.1 = none ∧ x.2.1 = fn_idx% «plain_round» ∧ x.2.2.1.length = 3 ∧
      x.2.2.2.length = 4) ∧
    ∀ σ, cvOf (osTail c (osLvsEnd c)).1 σ = (osTlCallsA c).map fun x ↦ (frameVs x).map σ := by
  refine ⟨(Arm.osTlA_callS c).1, (Arm.osTlA_callS c).2, fun σ ↦ ?_⟩
  rw [cvOf_plain (Arm.osTail_plain _ _)]
  rfl

theorem seg_pairs {P : List (E × E)} {R : List E} {j : ℕ} (hj : j < P.length) :
    ((tailWords P ++ R).drop (2 * j)).take 2 = [(P.getD j (0, 0)).1, (P.getD j (0, 0)).2] := by
  have := tailWords_length P
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact tailWords_seg P j hj

namespace LvFacts

variable {h : OsHD} {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w)
include F

theorem fold_eq {l : ℕ} (hl : l < h.c.levels.length) : (h.L l).level.fold = (osLvA h.c l).folds := by
  have hy := F.yrE
  by_cases hf : l = h.c.yrLevel
  · subst hf; exact F.fin.2.1
  · exact (F.mid l (by omega)).2.1

theorem mu_eq {l : ℕ} (hl : l < h.c.yrLevel) : (h.L l).mu h.logN = (osLvA h.c l).logCols := by
  have hy := F.yrE
  obtain ⟨-, -, hcols, -⟩ := F.mid l hl
  show h.logN - (h.L l).s1.alphas.length = _
  rw [LvAt.s1, rsSt_alphas_length, F.gam l (by omega), F.rl l (by omega)]
  exact hcols

/-- A level's words start with its rounds'. -/
theorem xs_rounds {l : ℕ} (hl : l < h.c.levels.length) : ∃ R, (h.L l).xs = tailWords (h.L l).pairs ++ R := by
  have hy := F.yrE
  by_cases hf : l = h.c.yrLevel
  · subst hf
    obtain ⟨pairs, W', hd, -, hxsL, -⟩ := F.last
    have hp : h.Lf.pairs = pairs := by unfold LvAt.pairs; rw [hd]
    exact ⟨_, by rw [hp]; exact hxsL⟩
  · obtain ⟨pairs, W', hd, -, hxsL, -⟩ := F.step l (by omega)
    have hp : (h.L l).pairs = pairs := by unfold LvAt.pairs; rw [hd]
    exact ⟨W'.words ++ (h.L (l + 1)).xs, by rw [hp, hxsL, List.append_assoc]⟩

/-- **A level's round's words in memory**, at its cursor. -/
theorem reads_rnd {b : ℕ} {cur : E} {l : ℕ} (hl : l < h.c.levels.length) {j : ℕ} (hj : j < (h.L l).pairs.length) :
    ∀ rd, OsMemC h.c b h.own cur xs rd →
      ReadsAt rd (cur * gen ^ (xs.length - (h.xsAt l).length) * gen ^ (2 * j))
        [((h.L l).pairs.getD j (0, 0)).1, ((h.L l).pairs.getD j (0, 0)).2] := by
  rintro rd ⟨hrdx, -⟩
  have hy := F.yrE
  obtain ⟨R, hR⟩ := F.xs_rounds hl
  have hsuf : (h.L l).xs <:+ xs := by obtain ⟨p, hp⟩ := F.suf l hl; exact ⟨p, hp.symm⟩
  have hxa : h.xsAt l = (h.L l).xs := h.xsAt_of (by omega)
  have hlen : (h.L l).xs.length = 2 * (h.L l).pairs.length + R.length := by
    rw [hR, List.length_append, tailWords_length]
  have := segR hrdx hsuf (k := 2 * j) (m := 2) (by omega)
  have e : ((h.L l).xs.drop (2 * j)).take 2 = [((h.L l).pairs.getD j (0, 0)).1, ((h.L l).pairs.getD j (0, 0)).2] := by
    rw [hR]; exact seg_pairs hj
  rw [e] at this
  rw [hxa, mul_gen_pow_add]
  exact this

end LvFacts

namespace BodyFacts

variable {h : OsHD} {args xs : List E} {lane : ℕ} {w : WhirEnd} (F : BodyFacts h args xs lane w)
include F

/-- **The final level's polynomial and nonce in memory**: at its cursor past its rounds, the
polynomial in `final_msg`. -/
theorem reads_fin {b : ℕ} {cur : E} :
    ∀ rd, OsMemC h.c b h.own cur xs rd →
      ReadsAt rd (MidW.cur1 (h.c.levels.getD h.c.yrLevel default)
        (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))) (h.Lf.fw.poly ++ [h.Lf.fw.nq]) ∧
      ReadsAt rd (osPtrA h.c b 0) h.Lf.fw.poly := by
  have hy := F.lv.yrE
  have hln : h.c.yrLevel < h.c.levels.length := by omega
  have hS := F.lv.hs
  obtain ⟨pairs, W', hd, -, hxsL, -⟩ := id F.lv.last
  have hLfw : h.Lf.fw = W' := by unfold LvAt.fw; rw [hd]
  have hLp : h.Lf.pairs = pairs := by unfold LvAt.pairs; rw [hd]
  have hpl : pairs.length = (h.c.levels.getD h.c.yrLevel default).folds := hLp ▸ F.lv.rl _ hln
  have hfl : W'.poly.length = h.c.yrLen := by rw [← hLfw]; exact F.lv.poly
  have hsuf : h.Lf.xs <:+ xs := by obtain ⟨p, hp⟩ := F.lv.suf _ hln; exact ⟨p, hp.symm⟩
  have hxa : h.xsAt h.c.yrLevel = h.Lf.xs := h.xsAt_of le_rfl
  have hxs' : h.Lf.xs = tailWords pairs ++ (W'.poly ++ ([W'.nq] ++ tailWords W'.pairs)) := by
    rw [hxsL]; simp [FinW.words]
  have htw := tailWords_length pairs
  have hlen : h.Lf.xs.length = 2 * pairs.length + h.c.yrLen + 1 + (tailWords W'.pairs).length := by
    rw [hxs']; simp [htw, hfl]; omega
  rintro rd ⟨hrdx, hm⟩
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have := segR hrdx hsuf (k := 2 * pairs.length) (m := h.c.yrLen + 1) (by omega)
    have e : (h.Lf.xs.drop (2 * pairs.length)).take (h.c.yrLen + 1) = W'.poly ++ [W'.nq] := by
      rw [hxs', ← htw, List.drop_left, ← List.append_assoc, List.take_left' (by simp [hfl])]
    rw [e] at this
    rw [hLfw, hxa, MidW.cur1, mul_gen_pow_add, ← hpl]
    exact this
  · have := (h.fin_hs hS hm (j := k) (by rw [← F.lv.poly]; exact hk)).1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this

/-- **A non-final level's out-of-domain point in memory** at its `ood_z` slot: the root halves'
permutation's challenge, then the squeezes after it. -/
theorem reads_ood {b : ℕ} {cur : E} {l : ℕ} (hl : l < h.c.yrLevel) :
    ∀ rd, OsMemC h.c b h.own cur xs rd →
      ReadsAt rd (osPtrA h.c b 5 * gen ^ ((l + 1) * ligColsCap))
        (challengeOf (commitP1 (h.L l).S1 (h.L l).nw.x0 (h.L l).nw.x1) ::
          ((⟨commitP1 (h.L l).S1 (h.L l).nw.x0 (h.L l).nw.x1, []⟩ : Fs).squeezeN
            ((osLvA h.c l).logCols - 1)).1) := by
  rintro rd ⟨-, hm⟩
  have hy := F.lv.yrE
  obtain ⟨-, -, -, hcols1, hdepth, hqueries, -, -, -, hsq, -⟩ := F.lv.mid l hl
  have hmu := F.lv.mu_eq hl
  have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
    rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
  have hE := midEqs (F.lv.step l hl) hmu (by simp only [osLvA]; omega) hdep hqueries hsq 0 0 0 ⟨[], [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hz := h.ood_rows F.lv.hs hm hl (F.lv.z0 l hl)
  rw [← hE.z0] at hz
  obtain ⟨m, hm1⟩ : ∃ m, (h.c.levels.getD l default).logCols = m + 1 :=
    ⟨_ - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [hm1, oodPt_succ] at hz
  rw [show (osLvA h.c l).logCols - 1 = m by simp only [osLvA, hm1, Nat.add_sub_cancel]]
  exact hz

/-- **A closing round's words in memory**, at its cursor. -/
theorem reads_tail {b : ℕ} {cur : E} {j : ℕ} (hj : j < h.c.yrLog) :
    ∀ rd, OsMemC h.c b h.own cur xs rd →
      ReadsAt rd (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length) * gen ^ (2 * j))
        [(h.Lf.fw.pairs.getD j (0, 0)).1, (h.Lf.fw.pairs.getD j (0, 0)).2] := by
  intro rd hrd
  have hy := F.lv.yrE
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  have hxa : h.xsAt h.c.levels.length = tailWords h.Lf.fw.pairs := by simp only [OsHD.xsAt, hn, ↓reduceIte]
  have hjp : j < h.Lf.fw.pairs.length := by rw [F.pl]; exact hj
  have r := segR hrd.1 F.tsuf (k := 2 * j) (m := 2) (by rw [tailWords_length]; omega)
  rw [tailWords_seg _ _ hjp] at r
  rw [hxa, mul_gen_pow_add]
  exact r

end BodyFacts

namespace BodyFacts

variable {h : OsHD} {args xs : List E} {lane : ℕ} {w : WhirEnd} (F : BodyFacts h args xs lane w)
  {Sp : OsSpD} (G : SpFacts h Sp)
include F G

/-- **A level's rounds at their honest values**, from its rounds' calls' values. -/
theorem named_rnd {b : ℕ} {cur : E} {σ : Val} {l : ℕ} (hl : l < h.c.levels.length) {aR : E} {ts : List E}
    (haR : osARA h.c Sp l = aR) (hts : osTsA h.c Sp l = ts)
    (hA : (osRndCallsA h.c l).map (fun x ↦ (frameVs x).map σ) =
      tailCV (h.L l).pairs (h.SAt l) aR (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length)) ts) :
    ∀ j < (osLvA h.c l).folds, ∀ x ∈ (osRndCallsA h.c l)[j]?,
      OtrHonA (OsMemC h.c b h.own cur xs) (osRndStA (osPairsA h.c Sp l) (osLvStA h.c Sp l) j)
        ((osPairsA h.c Sp l).getD j (0, 0)) (osRndPtrA (osARA h.c Sp l) (osTsA h.c Sp l) j)
        ((osTsA h.c Sp l).getD j 0) (x.2.2.1.map σ) (x.2.2.2.map σ) := by
  intro j hj x hx
  have hy := F.lv.yrE
  have hpl := F.lv.rl l hl
  have hP : osPairsA h.c Sp l = (h.L l).pairs := by
    unfold osPairsA
    split_ifs with hf
    · subst hf; exact G.fin.1
    · exact (G.mid l (by omega)).1
  have hS : osLvStA h.c Sp l = h.SAt l := G.st l (by omega)
  obtain ⟨-, hfr⟩ := osRndCallsA_spec h.c l
  obtain ⟨h1, -, la, -⟩ := hfr x (List.mem_of_getElem? (Option.mem_def.mp hx))
  obtain ⟨cl', e⟩ := tailCV_getElem? (h.L l).pairs (h.SAt l) aR (h.claimAt l)
    (cur * gen ^ (xs.length - (h.xsAt l).length)) ts j (by simp only [osLvA] at hj; omega)
  rw [← hA, List.getElem?_map, Option.mem_def.mp hx, Option.map_some, Option.some.injEq, frameVs_none h1,
    List.map_append] at e
  obtain ⟨ea, er⟩ := List.append_inj e (by simp [la])
  rw [hP, hS, haR, hts]
  refine ⟨_, _, ea, er, F.lv.reads_rnd hl (by simp only [osLvA] at hj; omega)⟩

/-- **A level's named calls at their honest values**: its rounds, then its `squeeze_point_from` at a
non-final level, its `opening_message` at the final one. -/
theorem named_lv {b : ℕ} {cur tabs : E} {σ : Val} {l : ℕ} (hl : l < h.c.levels.length)
    (hcv : cvOf (osLevel h.c l (h.c.levels.getD l default) (osStAt h.c l)).1 σ =
      h.cvLv Sp b tabs cur xs l (σ (.n osRate))) :
    (∀ j < (osLvA h.c l).folds, ∀ x ∈ (osRndCallsA h.c l)[j]?,
      OtrHonA (OsMemC h.c b h.own cur xs) (osRndStA (osPairsA h.c Sp l) (osLvStA h.c Sp l) j)
        ((osPairsA h.c Sp l).getD j (0, 0)) (osRndPtrA (osARA h.c Sp l) (osTsA h.c Sp l) j)
        ((osTsA h.c Sp l).getD j 0) (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
    ∀ x ∈ (osPreA h.c l).filterMap Main.Stmt.callS,
      (∀ n nonce, osKindOf x.2.1 = some (.msg n nonce) →
        OmHonA (OsMemC h.c b h.own cur xs) (osMsgInA h.c Sp l) (osMsgA Sp) n Sp.fin.aF Sp.fin.t
          (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
      ∀ n, osKindOf x.2.1 = some (.spf n) →
        SpfHonA (OsMemC h.c b h.own cur xs) ((Sp.mid l).P1 (osLvStA h.c Sp l) 0) n (Sp.mid l).t1 (Sp.mid l).t2
          (x.2.2.1.map σ) (x.2.2.2.map σ) := by
  have hy := F.lv.yrE
  have hAl : ((osRndCallsA h.c l).map fun x ↦ (frameVs x).map σ).length = (h.L l).pairs.length := by
    rw [List.length_map, (osRndCallsA_spec h.c l).1, F.lv.rl l hl]
  have hkr : ∀ x ∈ osRndCallsA h.c l, osKindOf x.2.1 = some .plain := fun x hx ↦ by
    rw [((osRndCallsA_spec h.c l).2 x hx).2.1]; exact F.lv.nm.1
  by_cases hf : l = h.c.yrLevel
  · subst hf
    obtain ⟨a, r, rest, la, lr, hL0, hfr⟩ := cv_level_fin σ h.c
    rw [hL0, OsHD.cvLv] at hcv
    simp only [↓reduceIte, cvFin] at hcv
    obtain ⟨hA, hB⟩ := List.append_inj hcv (by rw [hAl, tailCV_length]; rfl)
    obtain ⟨e1, -⟩ := List.cons.inj hB
    rw [List.map_append] at e1
    have e1' : List.map σ a ++ List.map σ r = [_, _, _] ++ _ := e1
    obtain ⟨ea, er⟩ := List.append_inj e1' (by simp [la])
    refine ⟨F.named_rnd G hl (by simp only [osARA, ↓reduceIte]; rfl) (by simp only [osTsA, ↓reduceIte]; rfl) hA, fun x hx ↦ ?_⟩
    rw [hfr, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ⟨fun n nonce hK ↦ (by rw [hkr x hx] at hK; cases hK), fun n hK ↦ (by rw [hkr x hx] at hK; cases hK)⟩
    refine ⟨fun n nonce hK ↦ ?_, fun n hK ↦ (by rw [F.lv.nm.2.2.1] at hK; cases hK)⟩
    rw [F.lv.nm.2.2.1] at hK
    obtain ⟨hn, -⟩ := OsKind.msg.inj (Option.some.inj hK)
    subst hn
    have hm1 : osMsgA Sp = (h.Lf.fw.poly, h.Lf.fw.nq) := by
      unfold osMsgA; rw [G.fin.2.1, G.fin.2.2]; rfl
    have hin : osMsgInA h.c Sp h.c.yrLevel = (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1
        (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b osIxLaneA) Sp.fin).S1 (h.SAt h.c.yrLevel)
        (h.claimAt h.c.yrLevel) := by
      simp only [osMsgInA, ↓reduceIte]
      rw [G.st _ le_rfl]
      exact (G.fin.st (osLvA h.c h.c.yrLevel) _ 0 _).1
    show OmHonA _ _ _ _ _ _ (List.map σ a) (List.map σ r)
    refine ⟨by rw [hm1]; exact F.lv.poly, _, _, ea, ?_, fun rd hrd ↦ ?_⟩
    · rw [er, hin, hm1]
      rfl
    · rw [hm1]
      exact F.reads_fin rd hrd
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨a, r, rest, la, lr, hL0, hfr⟩ := cv_level_mid σ h.c hf
    rw [hL0, OsHD.cvLv] at hcv
    simp only [hf, ↓reduceIte, cvMid, List.append_assoc] at hcv
    obtain ⟨hA, hB⟩ := List.append_inj hcv (by rw [hAl, tailCV_length]; rfl)
    obtain ⟨e1, -⟩ := List.cons.inj hB
    rw [List.map_append] at e1
    have e1' : List.map σ a ++ List.map σ r = [_, _, _] ++ [_] := e1
    obtain ⟨ea, er⟩ := List.append_inj e1' (by simp [la])
    refine ⟨F.named_rnd G hl (by simp only [osARA, hf, ↓reduceIte]; rfl) (by simp only [osTsA, hf, ↓reduceIte]; rfl) hA, fun x hx ↦ ?_⟩
    obtain ⟨kspf, -, -⟩ := F.lv.nm.2.2.2.1 l hl'
    beta_reduce at kspf
    rw [hfr, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ⟨fun n nonce hK ↦ (by rw [hkr x hx] at hK; cases hK), fun n hK ↦ (by rw [hkr x hx] at hK; cases hK)⟩
    refine ⟨fun n nonce hK ↦ (by rw [kspf] at hK; cases hK), fun n hK ↦ ?_⟩
    rw [kspf] at hK
    obtain rfl := OsKind.spf.inj (Option.some.inj hK)
    obtain ⟨-, -, -, hcols1, hdepth, hqueries, -, -, -, hsq, -⟩ := F.lv.mid l hl'
    have hmu := F.lv.mu_eq hl'
    have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
    have hE := midEqs (F.lv.step l hl') hmu (by simp only [osLvA]; omega) hdep hqueries hsq (digestHalves (h.root l)).1
      (digestHalves (h.root l)).2 0 (Sp.mid l)
    have hSA : h.SAt l = (h.L l).S := h.SAt_of (by omega)
    have hP1 : (Sp.mid l).P1 (osLvStA h.c Sp l) 0 = commitP1 (h.L l).S1 (h.L l).nw.x0 (h.L l).nw.x1 := by
      rw [G.st l (by omega), hSA, ((G.mid l hl').st (osLvA h.c l) (h.L l).S 0 0).2.1, MidW.P1, hE.S1]
      rfl
    have hW1 : ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l)).P1 (h.SAt l)
        (h.claimAt l) = commitP1 (h.L l).S1 (h.L l).nw.x0 (h.L l).nw.x1 := by
      rw [MidW.P1, MidW.S1_cl _ _ _ 0, hSA, hE.S1]
      rfl
    show SpfHonA _ _ _ _ _ (List.map σ a) (List.map σ r)
    rw [hP1]
    refine ⟨_, _, ea, er, fun rd hrd ↦ ?_⟩
    rw [hW1]
    exact F.reads_ood hl' rd hrd

/-- **The closing rounds at their honest values.** -/
theorem named_tail {b : ℕ} {cur : E} {σ : Val}
    (hcv : cvOf (osTail h.c (osLvsEnd h.c)).1 σ = tailCV h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
      (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts) :
    ∀ j < h.c.yrLog, ∀ x ∈ (osTlCallsA h.c)[j]?,
      OtrHonA (OsMemC h.c b h.own cur xs) (osTailStA h.c Sp j) (Sp.tw.getD j (0, 0))
        ((Sp.fin.tq :: Sp.ts).getD j 0) (Sp.ts.getD j 0) (x.2.2.1.map σ) (x.2.2.2.map σ) := by
  intro j hj x hx
  obtain ⟨hlen, hfr, hcvs⟩ := osTlCallsA_spec h.c
  have hjp : j < h.Lf.fw.pairs.length := by rw [F.pl]; exact hj
  obtain ⟨cl', e⟩ := tailCV_getElem? h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
    (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts j hjp
  rw [← hcv, hcvs σ, List.getElem?_map, Option.mem_def.mp hx, Option.map_some, Option.some.injEq] at e
  obtain ⟨h1, -, la, -⟩ := hfr x (List.mem_of_getElem? (Option.mem_def.mp hx))
  rw [frameVs_none h1, List.map_append] at e
  obtain ⟨ea, er⟩ := List.append_inj e (by simp [la])
  have hst : (h.Lf.fw.pairs.take j).foldl tailState (h.SAt h.c.levels.length) = osTailStA h.c Sp j := by
    rw [osTailStA, G.tw, G.S3]; rfl
  rw [G.tw]
  refine ⟨_, _, ea, ?_, fun rd hrd ↦ F.reads_tail hj rd hrd⟩
  rw [er, hst]

/-- **The named callees at their honest values**, from the blocks' calls' values. -/
theorem named_of {b : ℕ} {cur tabs : E} {σ : Val}
    (hlv : ∀ i < h.c.levels.length, cvOf (osLevel h.c i (h.c.levels.getD i default) (osStAt h.c i)).1 σ =
      h.cvLv Sp b tabs cur xs i (σ (.n osRate)))
    (htl : cvOf (osTail h.c (osLvsEnd h.c)).1 σ = tailCV h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
      (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts) :
    OsNamedA h.c b h.own cur xs Sp σ :=
  ⟨fun l hl ↦ (F.named_lv G hl (hlv l hl)).1, fun l hl ↦ (F.named_lv G hl (hlv l hl)).2, F.named_tail G htl⟩

end BodyFacts

end
end LeanVM.Guest.B1.Whir
