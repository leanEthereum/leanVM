/-
  LeanVM.Guest.B1.Place.Lp

  `level_positions` complete placed, at every specialization of `lpTable`.
-/

module

public import LeanVM.Guest.B1.Place.HelperAt
public import LeanVM.Guest.B1.Place.OsSqGroup
public import LeanVM.Guest.B1.Whir.CSqLoop
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Whir.Squeezes

/-!
# `level_positions`, placed

`level_positions__L{d}_L{cd}(w0, fs0 .. fs4, queries, tabs, g^S)`
(`lpBody S d cd loop`) allocates its squeeze run `sqz` (`(S + 1)·5` words), stores the capacity
`cap` in its row `1`, decodes the first word `w0` (`decode_query_windows__L{d}_L{cd}`), runs its
loop (`lpLoopBody d cd loop`, the squeeze loop's template at offset `0`) over the squeezes
`1 .. S - 1`, each decoding the next squeeze's word and storing the next capacity, and returns
the last row's capacity, the capacity after `S - 1` squeezes. The decoders are a group of callees
placed after its frame and its run (`os_sq_groupE`): decoder `j`'s frame at `lpDecPos … fp j`,
its windows a run of that frame, which the records' window pointers name.

**The statement** (`LpAtDE`, `LpAtE.lean`): with the helper at `fp`, on every memory holding the caller's words
`Lin fp` (the window table at `tabs`, squeeze `j`'s positions `qwPosOf d (sqSample w0 cap j) i`
in the records at `queries`, offset `j·(128/d) + i`, and the pointers into decoder `j`'s run
`qWins` past them), the helper relates `w0 :: cap ++ [queries, tabs, g^S]` to the last capacity,
handing back the decoders' runs.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-! ## The statement -/

/-- The squeeze loop's row of a level of depth `d` and cap depth `cd` (`lpLoopBody`). -/
abbrev lpLvP (d cd : ℕ) : OsLv := lpLv d cd

/-- The decoders' group's base, `level_positions` entered at `fp`: past its frame and its squeeze
run. -/
def lpKidsAt (fs : FnId → ℕ) (name : FnId) (S fp : ℕ) : ℕ := fp + fs name + (S + 1) * 5

/-- Decoder `j`'s frame, `level_positions` entered at `fp`. -/
def lpDecPos (fs : FnId → ℕ) (name loop : FnId) (S d cd fp j : ℕ) : ℕ :=
  sqDecPos fs (lpLvP d cd) loop S (lpKidsAt fs name S fp) j

/-- The decoders' runs: decoder `j`'s windows of squeeze `j`'s word. -/
def lpRuns (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop : FnId) (S d cd : ℕ) (w0 : E)
    (cap : List E) (fp : ℕ) : Layout :=
  sqGroupRuns fs cert (lpLvP d cd) loop S (lpKidsAt fs name S fp) (sqSample w0 cap)

/-- The words of `level_positions`: its frame, its squeeze run and its decoders' group. -/
def lpN (fs : FnId → ℕ) (name loop : FnId) (S d cd : ℕ) : ℕ :=
  fs name + (S + 1) * 5 + (fs (dqwName d cd) + sqTot fs (lpLvP d cd) loop (S - 1) 0)

/-- The caller's words `level_positions` reads, on a memory: the window table at `tabs`, and in
the records at `queries`, at offset `j·(128/d) + i`, squeeze `j`'s position `i` and, `qWins` past
it, the pointer into decoder `j`'s run (its frame at `dfp j`). -/
def LpMem (cert : FnId → V → ℕ) (S d cd : ℕ) (dfp : ℕ → ℕ) (w0 : E) (cap : List E)
    (queries tabs : E) (rd : Reader) : Prop :=
  WinTabs rd tabs ∧ ∀ j < S, ∀ i < 128 / d,
    LoadHolds rd queries (j * (128 / d) + i) (eOfNat (qwPosOf d (sqSample w0 cap j) i)) ∧
    LoadHolds rd queries (qWins + (j * (128 / d) + i))
      (qwPtrAt cert (dqwName d cd) (dfp j) d cd i)

end
end LeanVM.Guest.B1
