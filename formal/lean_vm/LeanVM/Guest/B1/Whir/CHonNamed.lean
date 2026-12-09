/-
  LeanVM.Guest.B1.Whir.CHonNamed

  open_stacked's named callees at their honest values: `opening_message`, `squeeze_point_from` and
  `opening_tail_round` from the run's sponges, on every memory holding the caller's words.
-/

module

public import LeanVM.Guest.B1.Whir.CHonBodyRun
public import LeanVM.Guest.B1.Place.ArmCalls
import LeanVM.Guest.B1.Whir.CHonLvCM
import LeanVM.Guest.B1.Whir.CHonMemFin
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Whir.CHonLvP
import LeanVM.Guest.B1.Whir.Folds

/-!
# The named callees at their honest values

The calls' values of each block (`cvOf`, the body's at the honest data `cvLv` and `tailCV`) fix the named calls'
arguments and returns: a plain block's call statements are its frames (`calls_plain`); level `l`'s frames before
its positions are its `opening_message` and, at a non-final level, its `squeeze_point_from` (`osPreA_callS_mid`,
`osPreA_callS_fin`), the closing rounds' their `opening_tail_round`s (`osTlCallsA_spec`). With the reads of the run's
words (the cursor's words, `sent`, `final_msg`, `ood_z`), `named_of` gives `OsNamedA` at the run's sponges: level
`l`'s message words `msgW l`, the closing rounds' words `h.Lf.fw.pairs`; `spP_of` gives the commitments' states.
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

/-! ## The frames before a level's positions -/

theorem osCommit_callS (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : ∃ a1 r1 a2 r2 : List V,
    (osCommit c lvl lv s).1.filterMap Main.Stmt.callS =
      [(none, omName (2 + lv.folds, 1), a1, r1), (none, spfName lv.logCols, a2, r2)] ∧
    a1.length = 3 ∧ r1.length = 4 ∧ a2.length = 3 ∧ r2.length = 1 := by
  unfold osCommit
  dsimp only
  simp only [List.filterMap_append, Arm.callS_atoms (Arm.osHeap_atoms _ _), Arm.callS_atoms (Arm.osCurS_atoms _),
    Arm.callS_atoms (Arm.gcInlineT_atoms _ _ _ _), Arm.callS_atoms (Arm.osMatS_atoms _ _ _ _), List.nil_append]
  exact ⟨_, _, _, _, rfl, rfl, by simp [osRun], rfl, rfl⟩

theorem osFinalMsg_callS (c : OsCfg) (lv : OsLv) (s : OsSt) : ∃ a r : List V,
    (osFinalMsg c lv s).1.filterMap Main.Stmt.callS = [(none, omName (c.yrLen + lv.folds, 1), a, r)] ∧
    a.length = 3 ∧ r.length = 4 := by
  unfold osFinalMsg
  dsimp only
  simp only [List.filterMap_append, Arm.callS_atoms (Arm.osCurS_atoms _), List.nil_append]
  exact ⟨_, _, rfl, rfl, by simp [osRun]⟩

theorem osPreA_split (c : OsCfg) (l : ℕ) :
    (osLevel c l (c.levels.getD l default) (osStAt c l)).1 =
      osPreA c l ++ ((osPositions c l (Arm.lvPosSt c l (osLvA c l) (osLvSt c l))).1 ++
        Arm.lvPost c l (osLvA c l) (osLvSt c l)) :=
  Arm.osLevel_split c l _ _

theorem osPreA_plain (c : OsCfg) (l : ℕ) : Arm.Plain (osPreA c l) := Arm.lvPre_plain c l _ _

/-- The frames around a level's message: its `level_rate` values', its rounds', its query grind's (none). -/
theorem osPreA_callS (c : OsCfg) (l : ℕ) :
    (osPreA c l).filterMap Main.Stmt.callS =
      (if l = c.yrLevel then osFinalMsg c (osLvA c l)
        (osRounds c (osLvA c l).foldsOff (osLvA c l).folds (osRates c l (osLvSt c l)).2).2
      else osCommit c l (osLvA c l)
        (osRounds c (osLvA c l).foldsOff (osLvA c l).folds (osRates c l (osLvSt c l)).2).2).1.filterMap
        Main.Stmt.callS := by
  unfold osPreA
  dsimp only
  simp only [List.filterMap_append]
  rw [callS_nil (Arm.osRates_plain _ _ _) (osRates_calls _ _ _),
    callS_nil (Arm.osRounds_plain _ _ _ _) (osRounds_calls _ _ _ _),
    callS_nil (Arm.osQGrind_plain _) (osQGrind_calls _)]
  simp only [List.nil_append, List.append_nil]

theorem osPreA_callS_mid {c : OsCfg} {l : ℕ} (hl : l ≠ c.yrLevel) : ∃ a1 r1 a2 r2 : List V,
    (osPreA c l).filterMap Main.Stmt.callS =
      [(none, omName (2 + (osLvA c l).folds, 1), a1, r1), (none, spfName (osLvA c l).logCols, a2, r2)] ∧
    a1.length = 3 ∧ r1.length = 4 ∧ a2.length = 3 ∧ r2.length = 1 := by
  rw [osPreA_callS]
  simp only [hl, ↓reduceIte]
  exact osCommit_callS _ _ _ _

theorem osPreA_callS_fin {c : OsCfg} {l : ℕ} (hl : l = c.yrLevel) : ∃ a r : List V,
    (osPreA c l).filterMap Main.Stmt.callS = [(none, omName (c.yrLen + (osLvA c l).folds, 1), a, r)] ∧
    a.length = 3 ∧ r.length = 4 := by
  subst hl
  rw [osPreA_callS]
  simp only [↓reduceIte]
  exact osFinalMsg_callS _ _ _

/-! ## The closing rounds' frames -/

/-- **The closing rounds' frames**: one `opening_tail_round` a round, and their calls' values. -/
theorem osTlCallsA_spec (c : OsCfg) :
    (osTlCallsA c).length = c.yrLog ∧
    (∀ x ∈ osTlCallsA c, x.1 = none ∧ x.2.1 = fn_idx% «opening_tail_round» ∧ x.2.2.1.length = 4 ∧
      x.2.2.2.length = 4) ∧
    ∀ σ, cvOf (osTail c (osLvsEnd c)).1 σ = (osTlCallsA c).map fun x ↦ (frameVs x).map σ := by
  refine ⟨(Arm.osTlA_callS c).1, (Arm.osTlA_callS c).2, fun σ ↦ ?_⟩
  rw [cvOf_plain (Arm.osTail_plain _ _)]
  rfl

/-- **The closing rounds' calls' values, round `j`'s**: its token and claim, the cursor `2j` words on, the table,
and `opening_tail_round`'s returns from the state after the rounds before it. -/
theorem tailCV_getElem? (tabs : E) : ∀ (pairs : List (E × E)) (S : KeccakState) (tok cl cur : E) (j : ℕ),
    j < pairs.length → ∃ tk cl' : E, (tailCV tabs pairs S tok cl cur)[j]? = some
      ([tk, cur * gen ^ (2 * j), cl', tabs] ++
        tailRets ((pairs.take j).foldl tailState S) (cur * gen ^ (2 * j)) cl' (pairs.getD j (0, 0)))
  | [], _, _, _, _, _, h => absurd h (by simp)
  | p :: rest, S, tok, cl, cur, 0, _ => ⟨tok, cl, by simp [tailCV]⟩
  | p :: rest, S, tok, cl, cur, j + 1, h => by
    obtain ⟨tk, cl', e⟩ := tailCV_getElem? tabs rest (tailState S p) 0 ((tailRets S cur cl p).getD 2 0)
      (cur * gen ^ 2) j (by simpa using h)
    refine ⟨tk, cl', ?_⟩
    have hp : cur * gen ^ 2 * gen ^ (2 * j) = cur * gen ^ (2 * (j + 1)) := by
      rw [mul_gen_pow_add]; congr 2; omega
    simp only [tailCV, List.getElem?_cons_succ, e, List.take_succ_cons, List.foldl_cons, List.getD_cons_succ, hp]

theorem osRoundsA_cap : ∀ (n : ℕ) (A : KeccakState) (xs : List E), osRoundsA n A xs = roundsCap n A xs
  | 0, _, _ => rfl
  | n + 1, _, _ => osRoundsA_cap n _ _

namespace OsHD

/-- **Level `l`'s message words and nonce**: at the final level its lane and the query nonce, else the next root's
two cells, the high part and the out-of-domain nonce. -/
noncomputable def msgW (h : OsHD) (l : ℕ) : List E × E :=
  if l = h.c.yrLevel then (h.Lf.fw.fold, h.Lf.fw.nn)
  else ((h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high, (h.L l).nw.n1)

end OsHD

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
  obtain ⟨-, hfold, hcols, -⟩ := F.mid l hl
  show h.logN - (h.L l).s1.alphas.length = _
  rw [LvAt.s1, roundsSpec_alphas_length, F.gam l (by omega), hfold]
  exact hcols

/-- The state level `l` starts from, by the levels' `λ` permutations. -/
theorem lvStart {l : ℕ} (hl : l < h.c.levels.length) :
    osLvStartA (h.SAt 0) (lvSp h.logN h.Ls) l = h.SAt l := by
  cases l with
  | zero => rfl
  | succ l => exact (F.SAt_succ l hl).symm

/-- **The state level `l`'s message starts from** is the run's, after its rounds. -/
theorem msgIn {l : ℕ} (hl : l < h.c.levels.length) :
    osMsgInA h.c (h.SAt 0) (lvSp h.logN h.Ls) l = (h.L l).S1 := by
  have hy := F.yrE
  have hS : h.SAt l = (h.L l).S := by simp only [OsHD.SAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  unfold osMsgInA
  rw [F.lvStart hl, osRoundsA_cap, hS, ← F.fold_eq hl]
  rfl

end LvFacts

namespace BodyFacts

variable {h : OsHD} {args xs : List E} {lane : ℕ} {w : WhirEnd} (F : BodyFacts h args xs lane w)
include F

/-- **A non-final level's message and out-of-domain point at their honest values.** -/
theorem named_mid {b : ℕ} {cur tabs : E} {σ : Val} {l : ℕ} (hl : l < h.c.yrLevel)
    (hcv : cvOf (osLevel h.c l (h.c.levels.getD l default) (osStAt h.c l)).1 σ =
      h.cvLv b tabs cur xs l (σ (.n osRate))) :
    ∀ x ∈ (osPreA h.c l).filterMap Main.Stmt.callS,
      (∀ n nonce, osKindOf x.2.1 = some (.msg n nonce) →
        OmHonA (OsMemQ h.c b h.own cur tabs xs) (osMsgInA h.c (h.SAt 0) (lvSp h.logN h.Ls) l) (h.msgW l) n
          (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
      ∀ n, osKindOf x.2.1 = some (.spf n) →
        SpfHonA (OsMemQ h.c b h.own cur tabs xs) (osMsgOutA h.c (h.SAt 0) (lvSp h.logN h.Ls) (h.msgW l) l) n
          (x.2.2.1.map σ) (x.2.2.2.map σ) := by
  have hy := F.lv.yrE
  have hln : l < h.c.levels.length := by omega
  have hny : l ≠ h.c.yrLevel := by omega
  have hS := F.lv.hs
  obtain ⟨kom, kspf, -, -⟩ := F.lv.nm.2.2.2.1 l hl
  beta_reduce at kom kspf
  obtain ⟨a1, r1, a2, r2, hcs, la1, lr1, la2, lr2⟩ := osPreA_callS_mid (c := h.c) hny
  -- the frames' values
  have hL := hcv
  rw [osPreA_split, cvOf_append, cvOf_plain (osPreA_plain _ _), hcs, OsHD.cvLv] at hL
  simp only [hny, ↓reduceIte, cvMid, commitCV, List.map_cons, List.map_nil, List.cons_append, List.nil_append, frameVs,
    List.cons.injEq] at hL
  obtain ⟨e1, e2, -⟩ := hL
  rw [List.map_append] at e1 e2
  have e1' : List.map σ a1 ++ List.map σ r1 = [_, _, _] ++ _ := e1
  have e2' : List.map σ a2 ++ List.map σ r2 = [_, _, _] ++ [_] := e2
  obtain ⟨ea1, er1⟩ := List.append_inj e1' (by simp [la1])
  obtain ⟨ea2, er2⟩ := List.append_inj e2' (by simp [la2])
  -- the level's words
  obtain ⟨-, hfold, hcols, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.lv.mid l hl
  have hmu := F.lv.mu_eq hl
  have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
    rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
  obtain ⟨rw, W', hd, hrl7, -, hxsL, -, hnext, -, -, -⟩ := id (F.lv.step l hl)
  have hLnw : (h.L l).nw = W' := by simp only [LvAt.nw, hd]
  have hhl : W'.high.length = (osLvA h.c l).folds := by rw [hnext.hlen, hfold]
  have hrwl : rw.length = 5 * (osLvA h.c l).folds := by rw [hrl7, hfold]
  have hE := midEqs (F.lv.step l hl) hfold hmu hdep hqueries hsq (digestHalves (h.root l)).1
    (digestHalves (h.root l)).2 (osPtrA h.c b (11 + l)) (h.claimAt l)
  have hin := F.lv.msgIn hln
  have hW : h.msgW l = (W'.x0 :: W'.x1 :: W'.high, W'.n1) := by
    simp only [OsHD.msgW, hny, ↓reduceIte, hLnw]
  have hS1 : MidW.S1 (h.c.levels.getD l default) (h.SAt l) (h.claimAt l)
      ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (osPtrA h.c b (11 + l))) =
      osMsgInA h.c (h.SAt 0) (lvSp h.logN h.Ls) l := by
    have hSA : h.SAt l = (h.L l).S := by simp only [OsHD.SAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
    rw [hin, hSA]
    exact hE.S1
  have hmsg : MidW.msg ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
      (osPtrA h.c b (11 + l))) = W'.x0 :: W'.x1 :: W'.high := by
    show (h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high = _
    rw [hLnw]
  have hn1 : ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
      (osPtrA h.c b (11 + l))).n1 = W'.n1 := by
    show (h.L l).nw.n1 = _
    rw [hLnw]
  -- the memory
  have hsuf : (h.L l).xs <:+ xs := by obtain ⟨p, hp⟩ := F.lv.suf l hln; exact ⟨p, hp.symm⟩
  have hxa : h.xsAt l = (h.L l).xs := by simp only [OsHD.xsAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  have hxs' : (h.L l).xs = rw ++ ((W'.x0 :: W'.x1 :: W'.high ++ [W'.n1]) ++ ([W'.y0, W'.nn] ++ (h.L (l + 1)).xs)) := by
    rw [hxsL]; simp [NextW.words]
  have hmem : ∀ rd, OsMemQ h.c b h.own cur tabs xs rd →
      ReadsAt rd (MidW.cur1 (h.c.levels.getD l default) (cur * gen ^ (xs.length - (h.xsAt l).length)))
        ((W'.x0 :: W'.x1 :: W'.high) ++ [W'.n1]) ∧
      ReadsAt rd (osPtrA h.c b (11 + l)) (W'.x0 :: W'.x1 :: W'.high) ∧
      ReadsAt rd (osPtrA h.c b 7 * gen ^ ((l + 1) * ligColsCap))
        (challengeOf (omState (h.L l).S1 (W'.x0 :: W'.x1 :: W'.high) (some W'.n1)) ::
          ((⟨omState (h.L l).S1 (W'.x0 :: W'.x1 :: W'.high) (some W'.n1), []⟩ : Fs).squeezeN
            ((osLvA h.c l).logCols - 1)).1) := by
    rintro rd ⟨hrdx, -, hm⟩
    have hlen : 5 * (osLvA h.c l).folds + ((W'.x0 :: W'.x1 :: W'.high) ++ [W'.n1]).length ≤ (h.L l).xs.length := by
      rw [hxs']; simp [hrwl]
    have r1 := segR hrdx hsuf (k := 5 * (osLvA h.c l).folds) (m := ((W'.x0 :: W'.x1 :: W'.high) ++ [W'.n1]).length) hlen
    rw [hxs', seg_eq hrwl.symm, ← hxs'] at r1
    refine ⟨?_, ?_, ?_⟩
    · simp only [MidW.cur1, hxa, mul_gen_pow_add]
      exact r1
    · have hrd := h.reads hm (hS.sentLt (le_of_lt hl)) (by unfold osIxQposA; omega)
        (by rw [h.ownW_sent hl, hS.sent hl]; simp only [OsHD.sentC, hLnw, List.length_cons, hhl]; omega)
      rw [h.ownW_sent hl] at hrd
      simpa only [OsHD.sentC, hLnw] using hrd
    · have hz := h.ood_rows hS hm hl (F.lv.z0 l hl)
      rw [← hE.z0] at hz
      simpa only [hmsg, hn1] using hz
  intro x hx
  rw [hcs] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · refine ⟨fun n nonce hK ↦ ?_, fun n hK ↦ by rw [kom] at hK; cases hK⟩
    rw [kom] at hK
    obtain ⟨hn, -⟩ := OsKind.msg.inj (Option.some.inj hK)
    subst hn
    show OmHonA _ _ _ _ (List.map σ a1) (List.map σ r1)
    rw [hW]
    exact ⟨by simp only [List.length_cons, hhl]; omega, _, _, _, 0, ea1,
      by rw [er1, hS1, hmsg, hn1], fun rd hrd ↦ ⟨(hmem rd hrd).1, (hmem rd hrd).2.1⟩⟩
  · rw [List.mem_singleton] at hx
    subst hx
    refine ⟨fun n nonce hK ↦ (by rw [kspf] at hK; cases hK), fun n hK ↦ ?_⟩
    rw [kspf] at hK
    obtain rfl := OsKind.spf.inj (Option.some.inj hK)
    show SpfHonA _ _ _ (List.map σ a2) (List.map σ r2)
    refine ⟨_, _, _, _, ea2, er2, fun rd hrd ↦ ?_⟩
    have := (hmem rd hrd).2.2
    rw [hW, osMsgOutA, hin]
    simp only [hS1, hmsg, hn1, hin]
    exact this

/-- **The final level's message at its honest values.** -/
theorem named_fin {b : ℕ} {cur tabs : E} {σ : Val}
    (hcv : cvOf (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) (osStAt h.c h.c.yrLevel)).1 σ =
      h.cvLv b tabs cur xs h.c.yrLevel (σ (.n osRate))) :
    ∀ x ∈ (osPreA h.c h.c.yrLevel).filterMap Main.Stmt.callS,
      (∀ n nonce, osKindOf x.2.1 = some (.msg n nonce) →
        OmHonA (OsMemQ h.c b h.own cur tabs xs) (osMsgInA h.c (h.SAt 0) (lvSp h.logN h.Ls) h.c.yrLevel)
          (h.msgW h.c.yrLevel) n (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
      ∀ n, osKindOf x.2.1 = some (.spf n) →
        SpfHonA (OsMemQ h.c b h.own cur tabs xs)
          (osMsgOutA h.c (h.SAt 0) (lvSp h.logN h.Ls) (h.msgW h.c.yrLevel) h.c.yrLevel) n
          (x.2.2.1.map σ) (x.2.2.2.map σ) := by
  have hy := F.lv.yrE
  have hln : h.c.yrLevel < h.c.levels.length := by omega
  have hS := F.lv.hs
  have kom := F.lv.nm.2.2.1
  beta_reduce at kom
  obtain ⟨a, r, hcs, la, lr⟩ := osPreA_callS_fin (c := h.c) (l := h.c.yrLevel) rfl
  have hL := hcv
  rw [osPreA_split, cvOf_append, cvOf_plain (osPreA_plain _ _), hcs, OsHD.cvLv] at hL
  simp only [↓reduceIte, cvFin, List.map_cons, List.map_nil, List.cons_append, List.nil_append, frameVs,
    List.cons.injEq] at hL
  obtain ⟨e1, -⟩ := hL
  rw [List.map_append] at e1
  have e1' : List.map σ a ++ List.map σ r = [_, _, _] ++ _ := e1
  obtain ⟨ea, er⟩ := List.append_inj e1' (by simp [la])
  obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.lv.fin
  have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
    rw [hdepth]
    show _ = h.logN - h.Lf.s1.alphas.length + _
    rw [LvAt.s1, roundsSpec_alphas_length, F.lv.gam _ hln, hfold, hlog]
  obtain ⟨rw, W', hd, hrl7, -, hxsL, -, -, -⟩ := id F.lv.last
  have hLfw : h.Lf.fw = W' := by simp only [LvAt.fw, hd]
  have hrwl : rw.length = 5 * (osLvA h.c h.c.yrLevel).folds := by rw [hrl7, hfold]
  have hfl : W'.fold.length = h.c.yrLen + (osLvA h.c h.c.yrLevel).folds := by rw [← hLfw]; exact F.lv.lane
  have hE := finEqs F.lv.last hfold hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
    (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) (h.claimAt h.c.yrLevel)
  have hin := F.lv.msgIn hln
  have hW : h.msgW h.c.yrLevel = (W'.fold, W'.nn) := by simp only [OsHD.msgW, ↓reduceIte, hLfw]
  have hS1 : FinWD.S1 (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
      (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
        (osPtrA h.c b (11 + h.c.yrLevel))) = osMsgInA h.c (h.SAt 0) (lvSp h.logN h.Ls) h.c.yrLevel := by
    have hSA : h.SAt h.c.yrLevel = h.Lf.S := by simp only [OsHD.SAt, le_refl, ↓reduceIte]
    rw [hin, hSA]
    exact hE.S1
  have hsuf : h.Lf.xs <:+ xs := by obtain ⟨p, hp⟩ := F.lv.suf _ hln; exact ⟨p, hp.symm⟩
  have hxa : h.xsAt h.c.yrLevel = h.Lf.xs := by simp only [OsHD.xsAt, le_refl, ↓reduceIte]
  have hxs' : h.Lf.xs = rw ++ ((W'.fold ++ [W'.nn]) ++ tailWords W'.pairs) := by
    rw [hxsL]; simp [FinW.words]
  have hmem : ∀ rd, OsMemQ h.c b h.own cur tabs xs rd →
      ReadsAt rd (MidW.cur1 (h.c.levels.getD h.c.yrLevel default)
        (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))) (W'.fold ++ [W'.nn]) ∧
      ReadsAt rd (osPtrA h.c b 0) W'.fold := by
    rintro rd ⟨hrdx, -, hm⟩
    have hlen : 5 * (osLvA h.c h.c.yrLevel).folds + (W'.fold ++ [W'.nn]).length ≤ h.Lf.xs.length := by
      rw [hxs']; simp [hrwl]
    have r1 := segR hrdx hsuf (k := 5 * (osLvA h.c h.c.yrLevel).folds) (m := (W'.fold ++ [W'.nn]).length) hlen
    rw [hxs', seg_eq hrwl.symm, ← hxs'] at r1
    refine ⟨?_, ?_⟩
    · simp only [MidW.cur1, hxa, mul_gen_pow_add]
      exact r1
    · have h2 : (osSizesL h.c).getD 0 0 = h.c.yrLen + (osLvA h.c h.c.yrLevel).folds := by
        rw [hS.head (j := 0) (by omega)]; rfl
      have hrd := h.reads hm (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega)
        (by rw [h.ownW_fmsg, h2, OsHD.fmsgC, hLfw, hfl])
      rw [h.ownW_fmsg, OsHD.fmsgC, hLfw] at hrd
      exact hrd
  intro x hx
  rw [hcs, List.mem_singleton] at hx
  subst hx
  refine ⟨fun n nonce hK ↦ ?_, fun n hK ↦ by rw [kom] at hK; cases hK⟩
  rw [kom] at hK
  obtain ⟨hn, -⟩ := OsKind.msg.inj (Option.some.inj hK)
  subst hn
  show OmHonA _ _ _ _ (List.map σ a) (List.map σ r)
  rw [hW]
  have hla : (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b (11 + h.c.yrLevel))).lane = W'.fold := by
    show h.Lf.fw.fold = _
    rw [hLfw]
  have hnq : (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b (11 + h.c.yrLevel))).nq = W'.nn := by
    show h.Lf.fw.nn = _
    rw [hLfw]
  exact ⟨hfl, _, _, _, 0, ea, by rw [er, hS1, hla, hnq], hmem⟩

/-- **The closing rounds at their honest values.** -/
theorem named_tail {b : ℕ} {cur tabs : E} {σ : Val}
    (hcv : cvOf (osTail h.c (osLvsEnd h.c)).1 σ = tailCV tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) 0
      (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length))) :
    ∀ j < h.c.yrLog, ∀ x ∈ (osTlCallsA h.c)[j]?,
      OtrHonA (OsMemQ h.c b h.own cur tabs xs) (osTailStA h.c (lvSp h.logN h.Ls) h.Lf.fw.pairs j)
        (h.Lf.fw.pairs.getD j (0, 0)) (x.2.2.1.map σ) (x.2.2.2.map σ) := by
  intro j hj x hx
  have hy := F.lv.yrE
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  have hxa : h.xsAt h.c.levels.length = tailWords h.Lf.fw.pairs := by simp only [OsHD.xsAt, hn, ↓reduceIte]
  have hca : h.SAt h.c.levels.length = (lvSp h.logN h.Ls h.c.yrLevel).Q := by
    simp only [OsHD.SAt, hn, ↓reduceIte]; rfl
  obtain ⟨hlen, hfr, hcvs⟩ := osTlCallsA_spec h.c
  have hjp : j < h.Lf.fw.pairs.length := by rw [F.pl]; exact hj
  obtain ⟨tk, cl', e⟩ := tailCV_getElem? tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) 0
    (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) j hjp
  rw [← hcv, hcvs σ, List.getElem?_map, Option.mem_def.mp hx, Option.map_some, Option.some.injEq] at e
  obtain ⟨h1, -, la, lr⟩ := hfr x (List.mem_of_getElem? (Option.mem_def.mp hx))
  have hfv : frameVs x = x.2.2.1 ++ x.2.2.2 := by
    obtain ⟨cv, f, a', r'⟩ := x
    simp only at h1
    subst h1
    rfl
  rw [hfv, List.map_append] at e
  obtain ⟨ea, er⟩ := List.append_inj e (by simp [la])
  refine ⟨_, _, _, _, 0, ea, ?_, fun rd hrd ↦ ?_⟩
  · rw [er, tailRets, osTailStA, ← hca]
    rfl
  · have r := segR hrd.1 F.tsuf (k := 2 * j) (m := 2) (by rw [tailWords_length]; omega)
    rw [tailWords_seg _ _ hjp] at r
    rw [hxa, mul_gen_pow_add]
    exact r

/-- **The named callees at their honest values**, from the blocks' calls' values. -/
theorem named_of {b : ℕ} {cur tabs : E} {σ : Val}
    (hlv : ∀ i < h.c.levels.length, cvOf (osLevel h.c i (h.c.levels.getD i default) (osStAt h.c i)).1 σ =
      h.cvLv b tabs cur xs i (σ (.n osRate)))
    (htl : cvOf (osTail h.c (osLvsEnd h.c)).1 σ = tailCV tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) 0
      (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length))) :
    OsNamedA h.c b h.own cur tabs xs (h.SAt 0) (lvSp h.logN h.Ls) h.msgW h.Lf.fw.pairs σ := by
  have hy := F.lv.yrE
  refine ⟨fun l hl ↦ ?_, F.named_tail htl⟩
  by_cases hf : l = h.c.yrLevel
  · subst hf
    exact F.named_fin (hlv _ hl)
  · exact F.named_mid (by omega) (hlv l hl)

/-- **A non-final level's commitment continues its out-of-domain point's squeezes.** -/
theorem spP_of : ∀ l < h.c.yrLevel, (lvSp h.logN h.Ls l).P =
    ((⟨osMsgOutA h.c (h.SAt 0) (lvSp h.logN h.Ls) (h.msgW l) l, []⟩ : Fs).squeezeN
      ((osLvA h.c l).logCols - 1)).2.state := by
  intro l hl
  have hy := F.lv.yrE
  rw [osMsgOutA, F.lv.msgIn (by omega), ← F.lv.mu_eq hl]
  simp only [OsHD.msgW, show l ≠ h.c.yrLevel by omega, ↓reduceIte]
  rfl

end BodyFacts

end
end LeanVM.Guest.B1.Whir
