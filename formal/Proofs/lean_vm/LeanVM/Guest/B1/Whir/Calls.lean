/-
  LeanVM.Guest.B1.Whir.Calls

  `open_stacked`'s template's `level_queries` dispatches and the stream words it reads, from the
  templates alone: what `scripts/whir-tables.lean` reads before the proofs are built.
-/

module

public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Opening.QueriesLoops

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1

@[expose] public section

/-- The stream words level `lvl` reads: two a fold round, then the final polynomial and the query
nonce, or the next root's halves, the OOD value and the query nonce. -/
def lvWords (c : OsCfg) (lvl : ℕ) (lv : OsLv) : ℕ :=
  2 * lv.folds + if lvl = c.yrLevel then c.yrLen + 1 else 4

/-- The stream words candidate `c` reads. -/
def osWordsLen (c : OsCfg) : ℕ :=
  (c.levels.zipIdx.map fun (lv, l) ↦ lvWords c l lv).sum + 2 * c.yrLog

/-- The state before a level's queries. -/
def osPreQ (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : OsSt :=
  let fin := lvl = c.yrLevel
  let rt := osRates c lvl s
  let f := osRounds c lv.foldsOff lv.folds rt.2
  let m := if fin then osFinalMsg c f.2 else osCommit c lvl lv f.2
  let gr := osQGrind m.2
  let sq := osPositions c lvl gr.2
  let la := if fin then (([] : List Stmt), sq.2) else osLam sq.2
  let h := if fin then osHsFinal c lv la.2 else (([] : List Stmt), la.2)
  h.2

/-- The arguments and returns of `osQueries c lvl lv s`'s dispatch into `level_queries`. -/
def osQCallOf (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List V × List V :=
  let fin := lvl = c.yrLevel
  let li : List Stmt × ℕ × OsSt :=
    if fin then ([osCst s.k (word 0 0)], s.k, { s with k := s.k + 1 }) else ([], s.lam, s)
  let cf := osMatS c.plan (osFch c) lv.foldsOff li.2.2
  let hp : List Stmt × ℕ × OsSt :=
    if fin then ([], s.hs, cf.2.2)
    else ([osCst cf.2.2.k (word 0 0)], cf.2.2.k, { cf.2.2 with k := cf.2.2.k + 1 })
  ([li.2.1, cf.2.1, hp.2.1, s.lp, osZeros c, osTabs].map V.n, osRun hp.2.2.k 3)

/-- The cell of `g^squeezes`, the last level's second `level_rate` value. -/
def osSqCell (s : OsSt) : ℕ := (s.rts.getLast?.getD []).getD 1 0

/-- The arguments and returns of `osPositions c lvl s`'s dispatch into `level_positions`: the
sponge's pointer, materialized (`osPtr`). -/
def osPosCall (s : OsSt) : List V × List V :=
  ([s.word0, (osPtr s).2.sp, s.lp, osTabs, osSqCell s].map V.n, [.n (osPtr s).2.k])

/-- The base of level `lvl`'s rows: `1` at level `0`. -/
abbrev lvBase (lvl : ℕ) : ℕ := if lvl = 0 then 1 else 0

/-- The `opening_queries` specialization level `lvl`'s `level_queries` calls. -/
def osOqName (lvl : ℕ) (lv : OsLv) : FnId :=
  oqName (lvBase lvl) lv.folds lv.leafCells (lv.depth - lv.capDepth)

/-- `level_queries`' body at level `lvl`. -/
def osLqBody (c : OsCfg) (lvl : ℕ) (lv : OsLv) : List Stmt :=
  let fin := lvl = c.yrLevel
  lqBody lv.queries (lvBase lvl) lv.folds lv.leafCells lv.depth lv.capDepth
    (if fin then lv.logCols else 0) (if fin then 1 else 0)

/-- A deployed `opening_queries` specialization's entry `(name, loop, first, shape)`. -/
def oqEntry (name : FnId) : Option (FnId × FnId × FnId × OqShape) :=
  openingQueriesLoops.find? (·.1 == name)

/-- The loop helper of the specialization `name`. -/
def oqLoopOf (name : FnId) : FnId := ((oqEntry name).map (·.2.1)).getD 0

/-- The specialization `name`'s `opening_first`, its first position's function at level 0. -/
def oqFirstOf (name : FnId) : FnId := ((oqEntry name).map (·.2.2.1)).getD 0

/-- The shape of no specialization. -/
def oqShapeZero : OqShape := ⟨0, 0, 0, 0⟩

/-- The shape of the specialization `name`. -/
def oqShapeOf (name : FnId) : OqShape := ((oqEntry name).map (·.2.2.2)).getD oqShapeZero

/-- The shape of entry `i` of `openingQueriesLoops`. -/
def oqShapeAt (i : ℕ) : OqShape := (openingQueriesLoops[i]?.map (·.2.2.2)).getD oqShapeZero

end
end LeanVM.Guest.B1.Whir

namespace LeanVM.Guest.B1

open LeanVM.Guest.Core LeanVM.Guest.B1.Whir

@[expose] public section

/-- Level `l` of a configuration. -/
abbrev osLvA (c : OsCfg) (l : ℕ) : OsLv := c.levels.getD l default

/-- The state entering level `l`. -/
def osLvSt (c : OsCfg) (l : ℕ) : OsSt := (osLevels c 0 (c.levels.take l) (osHead c).2).2

/-- A non-final level's call of `level_residual_slow`: its arguments and returns. -/
def osSlowCall1 (c : OsCfg) (rts : List (List ℕ)) (tch bd lvl : ℕ) (lv : OsLv) (mats : List OsMat) (k : ℕ) :
    List V × List V :=
  let rt := rts.getD lvl []
  let bp := osMatP c.plan mats bd (lvl * ligColsCap) (k + 1)
  let m2 := osMatsAfter c.plan mats bd (lvl * ligColsCap) (k + 1)
  let j := bp.2.2
  let fp := osMatP c.plan m2 (osFch c) lv.resFoldOff (j + 5)
  ([.n k, .n fp.2.1, .n tch, .n fp.2.2, .n (j + 4), .n (rt.getD 2 0), .n (rt.getD 3 0)], osRun (fp.2.2 + 1) 1)

end
end LeanVM.Guest.B1
