/-
  Guest.Functions.Whir.CHonNamed

  open_stacked's named callees at their honest values: `opening_message`, `squeeze_point_from` and
  `opening_tail_round` from the run's sponges, on every memory holding the caller's words.
-/

module

public import Guest.Functions.Whir.CHonBodyRun
public import Guest.Functions.Place.ArmCalls
import Guest.Functions.Whir.CHonLvCM
import Guest.Functions.Whir.CHonMemFin
import Guest.Functions.Whir.CHonMemLv
import Guest.Functions.Whir.CHonLvP
import Guest.Functions.Whir.Folds
import Guest.Functions.Whir.CHonLvs

/-!
# The named callees at their honest values

The calls' values of each block (`cvOf`, the body's at the honest data `cvLv` and `tailCV`) fix the named calls'
arguments and returns: a plain block's call statements are its frames (`calls_plain`); level `l`'s frames before
its positions are its `opening_message` and, at a non-final level, its `squeeze_point_from` (`osPreA_callS_mid`,
`osPreA_callS_fin`), the closing rounds' their `opening_tail_round`s (`osTlCallsA_spec`). With the reads of the run's
words (the cursor's words, `sent`, `final_msg`, `ood_z`: `BodyFacts.reads_mid`, `reads_fin`, `reads_tail`),
`named_of` gives `OsNamedA` at the run's sponges: level
`l`'s message words, the closing rounds' words, through the sponge's data `Sp` on the run (`SpFacts`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Common Common.Parameters
open Common.KeccakHash Common.Transcript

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
    Arm.callS_atoms (Arm.gcInlineT_atoms _ _ _ _), Arm.callS_atoms (Arm.osMatS_atoms _ _ _ _),
    Arm.callS_atoms (Arm.osPtr_atoms _), Arm.callS_atoms (Arm.osPad_atoms _ _), List.nil_append]
  exact ⟨_, _, _, _, rfl, rfl, by simp [osRun], rfl, rfl⟩

theorem osFinalMsg_callS (c : OsCfg) (lv : OsLv) (s : OsSt) : ∃ a r : List V,
    (osFinalMsg c lv s).1.filterMap Main.Stmt.callS = [(none, omName (c.yrLen + lv.folds, 1), a, r)] ∧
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

/-- **The closing rounds' calls' values, round `j`'s**: its sponge's pointer (`sp`, then the rounds'
returned `ts`) and claim, the cursor `2j` words on, the table, and `opening_tail_round`'s returns
from the state after the rounds before it. -/
theorem tailCV_getElem? (tabs : E) : ∀ (pairs : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E)
    (j : ℕ), j < pairs.length → ∃ cl' : E, (tailCV tabs pairs S sp cl cur ts)[j]? = some
      ([(sp :: ts).getD j 0, cur * gen ^ (2 * j), cl', tabs] ++
        tailRets ((pairs.take j).foldl tailState S) (cur * gen ^ (2 * j)) cl' (pairs.getD j (0, 0))
          (ts.getD j 0))
  | [], _, _, _, _, _, _, h => absurd h (by simp)
  | p :: rest, S, sp, cl, cur, ts, 0, _ => ⟨cl, by simp [tailCV]⟩
  | p :: rest, S, sp, cl, cur, ts, j + 1, h => by
    obtain ⟨cl', e⟩ := tailCV_getElem? tabs rest (tailState S p) (ts.getD 0 0) ((tailRets S cur cl p (ts.getD 0 0)).getD 2 0)
      (cur * gen ^ 2) ts.tail j (by simpa using h)
    refine ⟨cl', ?_⟩
    have hp : cur * gen ^ 2 * gen ^ (2 * j) = cur * gen ^ (2 * (j + 1)) := by
      rw [mul_gen_pow_add]; congr 2; omega
    simp only [tailCV, List.getElem?_cons_succ, e, List.take_succ_cons, List.foldl_cons, List.getD_cons_succ, hp,
      getD_cons_tail, getD_tail]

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

end LvFacts

namespace SpFacts

variable {h : OsHD} {Sp : OsSpD} (G : SpFacts h Sp)
include G

/-- **The state a non-final level's message starts from** is the run's, after its rounds, its words
the run's. -/
theorem msgMid {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w) {l : ℕ} (hl : l < h.c.yrLevel) :
    osMsgInA h.c Sp l = (h.L l).S1 ∧
      osMsgA h.c Sp l = ((h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high, (h.L l).nw.n1) := by
  have hy := F.yrE
  have hne : l ≠ h.c.yrLevel := by omega
  obtain ⟨erw, ex0, ex1, ehi, en1, -⟩ := G.mid l hl 0
  refine ⟨?_, ?_⟩
  · simp only [osMsgInA, hne, ↓reduceIte, MidW.S1, roundsTr_cap, erw, G.st l (by omega),
      h.SAt_of (show l ≤ h.c.yrLevel by omega), ← F.fold_eq (by omega : l < h.c.levels.length)]
    rfl
  · simp only [osMsgA, hne, ↓reduceIte, MidW.msg, ex0, ex1, ehi, en1]
    rfl

/-- **The state the final level's message starts from** is the run's, after its rounds, its words
the run's. -/
theorem msgFin {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w) :
    osMsgInA h.c Sp h.c.yrLevel = h.Lf.S1 ∧ osMsgA h.c Sp h.c.yrLevel = (h.Lf.fw.fold, h.Lf.fw.nn) := by
  have hy := F.yrE
  obtain ⟨erw, ela, enq, -⟩ := G.fin 0
  refine ⟨?_, ?_⟩
  · simp only [osMsgInA, ↓reduceIte, FinWD.S1, roundsTr_cap, erw, G.st _ le_rfl, h.SAt_of le_rfl,
      ← F.fold_eq (by omega : h.c.yrLevel < h.c.levels.length)]
    rfl
  · simp only [osMsgA, ↓reduceIte, ela, enq]
    rfl

end SpFacts



namespace BodyFacts

variable {h : OsHD} {args xs : List E} {lane : ℕ} {w : WhirEnd} (F : BodyFacts h args xs lane w)
include F

/-- **A non-final level's words in memory**: its message and nonce at its cursor past its rounds, its
message in `sent`, its out-of-domain point at its `ood_z` slot. -/
theorem reads_mid {b : ℕ} {cur : E} {l : ℕ} (hl : l < h.c.yrLevel) :
    ∀ rd, OsMemC h.c b h.own cur xs rd →
      ReadsAt rd (MidW.cur1 (h.c.levels.getD l default) (cur * gen ^ (xs.length - (h.xsAt l).length)))
        (((h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high) ++ [(h.L l).nw.n1]) ∧
      ReadsAt rd (osPtrA h.c b (11 + l)) ((h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high) ∧
      ReadsAt rd (osPtrA h.c b 7 * gen ^ ((l + 1) * ligColsCap))
        (challengeOf (omState ⟨(h.L l).S1, []⟩ ((h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high)
            (some (h.L l).nw.n1)) ::
          ((⟨omState ⟨(h.L l).S1, []⟩ ((h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high) (some (h.L l).nw.n1),
            []⟩ : Fs).squeezeN ((osLvA h.c l).logCols - 1)).1) := by
  have hy := F.lv.yrE
  have hln : l < h.c.levels.length := by omega
  have hS := F.lv.hs
  obtain ⟨-, hfold, -, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.lv.mid l hl
  have hmu := F.lv.mu_eq hl
  have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
    rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
  obtain ⟨rw, W', hd, hrl7, -, hxsL, -, hnext, -, -, -⟩ := id (F.lv.step l hl)
  have hLnw : (h.L l).nw = W' := by simp only [LvAt.nw, hd]
  have hhl : W'.high.length = (osLvA h.c l).folds := by rw [hnext.hlen, hfold]
  have hrwl : rw.length = 5 * (osLvA h.c l).folds := by rw [hrl7, hfold]
  have hE := midEqs (F.lv.step l hl) hfold hmu hdep hqueries hsq 0 0 0 0 (0, 0, 0, 0, 0)
  have hmsg : MidW.msg ((h.L l).midW 0 0 0 (0, 0, 0, 0, 0)) = W'.x0 :: W'.x1 :: W'.high := by
    show (h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high = _
    rw [hLnw]
  have hn1 : ((h.L l).midW 0 0 0 (0, 0, 0, 0, 0)).n1 = W'.n1 := by
    show (h.L l).nw.n1 = _
    rw [hLnw]
  rw [hLnw]
  have hsuf : (h.L l).xs <:+ xs := by obtain ⟨p, hp⟩ := F.lv.suf l hln; exact ⟨p, hp.symm⟩
  have hxa : h.xsAt l = (h.L l).xs := by simp only [OsHD.xsAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  have hxs' : (h.L l).xs = rw ++ ((W'.x0 :: W'.x1 :: W'.high ++ [W'.n1]) ++ ([W'.y0, W'.nn] ++ (h.L (l + 1)).xs)) := by
    rw [hxsL]; simp [NextW.words]
  rintro rd ⟨hrdx, hm⟩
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

/-- **The final level's words in memory**: its message and nonce at its cursor past its rounds, its
message in `final_msg`. -/
theorem reads_fin {b : ℕ} {cur : E} :
    ∀ rd, OsMemC h.c b h.own cur xs rd →
      ReadsAt rd (MidW.cur1 (h.c.levels.getD h.c.yrLevel default)
        (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))) (h.Lf.fw.fold ++ [h.Lf.fw.nn]) ∧
      ReadsAt rd (osPtrA h.c b 0) h.Lf.fw.fold := by
  have hy := F.lv.yrE
  have hln : h.c.yrLevel < h.c.levels.length := by omega
  have hS := F.lv.hs
  obtain ⟨-, hfold, -⟩ := F.lv.fin
  obtain ⟨rw, W', hd, hrl7, -, hxsL, -, -, -⟩ := id F.lv.last
  have hLfw : h.Lf.fw = W' := by simp only [LvAt.fw, hd]
  have hrwl : rw.length = 5 * (osLvA h.c h.c.yrLevel).folds := by rw [hrl7, hfold]
  have hfl : W'.fold.length = h.c.yrLen + (osLvA h.c h.c.yrLevel).folds := by rw [← hLfw]; exact F.lv.lane
  rw [hLfw]
  have hsuf : h.Lf.xs <:+ xs := by obtain ⟨p, hp⟩ := F.lv.suf _ hln; exact ⟨p, hp.symm⟩
  have hxa : h.xsAt h.c.yrLevel = h.Lf.xs := by simp only [OsHD.xsAt, le_refl, ↓reduceIte]
  have hxs' : h.Lf.xs = rw ++ ((W'.fold ++ [W'.nn]) ++ tailWords W'.pairs) := by
    rw [hxsL]; simp [FinW.words]
  rintro rd ⟨hrdx, hm⟩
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

/-- **A non-final level's message and out-of-domain point at their honest values.** -/
theorem named_mid {b : ℕ} {cur tabs : E} {σ : Val} {l : ℕ} (hl : l < h.c.yrLevel)
    (hcv : cvOf (osLevel h.c l (h.c.levels.getD l default) (osStAt h.c l)).1 σ =
      h.cvLv Sp b tabs cur xs l (σ (.n osRate))) :
    ∀ x ∈ (osPreA h.c l).filterMap Main.Stmt.callS,
      (∀ n nonce, osKindOf x.2.1 = some (.msg n nonce) →
        OmHonA (OsMemC h.c b h.own cur xs) (osMsgInA h.c Sp l) (osMsgA h.c Sp l) n (osMsgPtrA h.c Sp l)
          (osMsgRetA h.c Sp l) (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
      ∀ n, osKindOf x.2.1 = some (.spf n) →
        SpfHonA (OsMemC h.c b h.own cur xs) (osMsgOutA h.c Sp l) n (Sp.mid l).t1 (Sp.mid l).t2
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
    (digestHalves (h.root l)).2 (osPtrA h.c b (11 + l)) (h.claimAt l) (midPtrs (Sp.mid l))
  obtain ⟨hin, hM⟩ := G.msgMid F.lv hl
  rw [hLnw] at hM
  have hSA : h.SAt l = (h.L l).S := by simp only [OsHD.SAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  have hS1 : MidW.S1 (h.c.levels.getD l default) (h.SAt l) (h.claimAt l)
      ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (osPtrA h.c b (11 + l))
        (midPtrs (Sp.mid l))) = osMsgInA h.c Sp l := by
    rw [hin, hSA]
    exact hE.S1
  have hmsg : MidW.msg ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
      (osPtrA h.c b (11 + l)) (midPtrs (Sp.mid l))) = W'.x0 :: W'.x1 :: W'.high := by
    show (h.L l).nw.x0 :: (h.L l).nw.x1 :: (h.L l).nw.high = _
    rw [hLnw]
  have hn1 : ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
      (osPtrA h.c b (11 + l)) (midPtrs (Sp.mid l))).n1 = W'.n1 := by
    show (h.L l).nw.n1 = _
    rw [hLnw]
  -- the memory
  have hmem := F.reads_mid (b := b) (cur := cur) hl
  rw [hLnw] at hmem
  intro x hx
  rw [hcs] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · refine ⟨fun n nonce hK ↦ ?_, fun n hK ↦ by rw [kom] at hK; cases hK⟩
    rw [kom] at hK
    obtain ⟨hn, -⟩ := OsKind.msg.inj (Option.some.inj hK)
    subst hn
    show OmHonA _ _ _ _ _ _ (List.map σ a1) (List.map σ r1)
    rw [hM]
    simp only [osMsgPtrA, osMsgRetA, hny, ↓reduceIte]
    refine ⟨by simp only [List.length_cons, hhl]; omega, _, _, ea1, ?_,
      fun rd hrd ↦ ⟨(hmem rd hrd).1, (hmem rd hrd).2.1⟩⟩
    rw [er1, hS1, hmsg, hn1, hin]
    rfl
  · rw [List.mem_singleton] at hx
    subst hx
    refine ⟨fun n nonce hK ↦ (by rw [kspf] at hK; cases hK), fun n hK ↦ ?_⟩
    rw [kspf] at hK
    obtain rfl := OsKind.spf.inj (Option.some.inj hK)
    show SpfHonA _ _ _ _ _ (List.map σ a2) (List.map σ r2)
    refine ⟨_, _, ea2, er2, fun rd hrd ↦ ?_⟩
    have := (hmem rd hrd).2.2
    rw [osMsgOutA, hin, hM]
    simp only [hS1, hmsg, hn1, hin] at this ⊢
    exact this

/-- **The final level's message at its honest values.** -/
theorem named_fin {b : ℕ} {cur tabs : E} {σ : Val}
    (hcv : cvOf (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) (osStAt h.c h.c.yrLevel)).1 σ =
      h.cvLv Sp b tabs cur xs h.c.yrLevel (σ (.n osRate))) :
    ∀ x ∈ (osPreA h.c h.c.yrLevel).filterMap Main.Stmt.callS,
      (∀ n nonce, osKindOf x.2.1 = some (.msg n nonce) →
        OmHonA (OsMemC h.c b h.own cur xs) (osMsgInA h.c Sp h.c.yrLevel) (osMsgA h.c Sp h.c.yrLevel) n
          (osMsgPtrA h.c Sp h.c.yrLevel) (osMsgRetA h.c Sp h.c.yrLevel) (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
      ∀ n, osKindOf x.2.1 = some (.spf n) →
        SpfHonA (OsMemC h.c b h.own cur xs) (osMsgOutA h.c Sp h.c.yrLevel) n (Sp.mid h.c.yrLevel).t1
          (Sp.mid h.c.yrLevel).t2 (x.2.2.1.map σ) (x.2.2.2.map σ) := by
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
    (finPtrs Sp.fin)
  obtain ⟨hin, hM⟩ := G.msgFin F.lv
  rw [hLfw] at hM
  have hS1 : FinWD.S1 (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
      (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
        (osPtrA h.c b (11 + h.c.yrLevel)) (finPtrs Sp.fin)) = osMsgInA h.c Sp h.c.yrLevel := by
    have hSA : h.SAt h.c.yrLevel = h.Lf.S := by simp only [OsHD.SAt, le_refl, ↓reduceIte]
    rw [hin, hSA]
    exact hE.S1
  have hmem := F.reads_fin (b := b) (cur := cur)
  rw [hLfw] at hmem
  intro x hx
  rw [hcs, List.mem_singleton] at hx
  subst hx
  refine ⟨fun n nonce hK ↦ ?_, fun n hK ↦ by rw [kom] at hK; cases hK⟩
  rw [kom] at hK
  obtain ⟨hn, -⟩ := OsKind.msg.inj (Option.some.inj hK)
  subst hn
  show OmHonA _ _ _ _ _ _ (List.map σ a) (List.map σ r)
  rw [hM]
  simp only [osMsgPtrA, osMsgRetA, ↓reduceIte]
  have hla : (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b (11 + h.c.yrLevel)) (finPtrs Sp.fin)).lane = W'.fold := by
    show h.Lf.fw.fold = _
    rw [hLfw]
  have hnq : (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b (11 + h.c.yrLevel)) (finPtrs Sp.fin)).nq = W'.nn := by
    show h.Lf.fw.nn = _
    rw [hLfw]
  refine ⟨hfl, _, _, ea, ?_, hmem⟩
  rw [er, hS1, hla, hnq, hin]
  rfl

/-- **The closing rounds at their honest values.** -/
theorem named_tail {b : ℕ} {cur tabs : E} {σ : Val}
    (hcv : cvOf (osTail h.c (osLvsEnd h.c)).1 σ = tailCV tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
      (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts) :
    ∀ j < h.c.yrLog, ∀ x ∈ (osTlCallsA h.c)[j]?,
      OtrHonA (OsMemC h.c b h.own cur xs) (osTailStA h.c Sp j) (Sp.tw.getD j (0, 0))
        ((Sp.fin.tq :: Sp.ts).getD j 0) (Sp.ts.getD j 0) (x.2.2.1.map σ) (x.2.2.2.map σ) := by
  intro j hj x hx
  have hy := F.lv.yrE
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  have hxa : h.xsAt h.c.levels.length = tailWords h.Lf.fw.pairs := by simp only [OsHD.xsAt, hn, ↓reduceIte]
  obtain ⟨hlen, hfr, hcvs⟩ := osTlCallsA_spec h.c
  have hjp : j < h.Lf.fw.pairs.length := by rw [F.pl]; exact hj
  obtain ⟨cl', e⟩ := tailCV_getElem? tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
    (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts j hjp
  rw [← hcv, hcvs σ, List.getElem?_map, Option.mem_def.mp hx, Option.map_some, Option.some.injEq] at e
  obtain ⟨h1, -, la, lr⟩ := hfr x (List.mem_of_getElem? (Option.mem_def.mp hx))
  have hfv : frameVs x = x.2.2.1 ++ x.2.2.2 := by
    obtain ⟨cv, f, a', r'⟩ := x
    simp only at h1
    subst h1
    rfl
  rw [hfv, List.map_append] at e
  obtain ⟨ea, er⟩ := List.append_inj e (by simp [la])
  have hst : (h.Lf.fw.pairs.take j).foldl tailState (h.SAt h.c.levels.length) = osTailStA h.c Sp j := by
    rw [osTailStA, G.tw, G.S3]; rfl
  rw [G.tw]
  refine ⟨_, _, _, ea, ?_, fun rd hrd ↦ ?_⟩
  · rw [er, tailRets, hst]
  · exact F.reads_tail hj rd hrd

/-- **The named callees at their honest values**, from the blocks' calls' values. -/
theorem named_of {b : ℕ} {cur tabs : E} {σ : Val}
    (hlv : ∀ i < h.c.levels.length, cvOf (osLevel h.c i (h.c.levels.getD i default) (osStAt h.c i)).1 σ =
      h.cvLv Sp b tabs cur xs i (σ (.n osRate)))
    (htl : cvOf (osTail h.c (osLvsEnd h.c)).1 σ = tailCV tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
      (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts) :
    OsNamedA h.c b h.own cur xs Sp σ := by
  have hy := F.lv.yrE
  refine ⟨fun l hl ↦ ?_, F.named_tail G htl⟩
  by_cases hf : l = h.c.yrLevel
  · subst hf
    exact F.named_fin G (hlv _ hl)
  · exact F.named_mid G (by omega) (hlv l hl)

end BodyFacts

end
end LeanVM.Guest.Functions.Whir
