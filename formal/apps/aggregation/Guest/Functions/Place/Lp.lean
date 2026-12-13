/-
  Guest.Functions.Place.Lp

  `level_positions` complete placed, at every specialization of `lpTable`.
-/

module

public import Guest.Functions.Place.OsSqGroup
public import Guest.Functions.Whir.HelperT
public import Guest.Functions.Whir.Squeezes

/-!
# `level_positions`, placed

`level_positions__L{d}_L{cd}(w0, fs0, queries, tabs, g^S)` (`lpBody d cd loop`) allocates its
squeeze run `sqz` (`S + 1` words), stores the sponge's pointer `fs0` in its row `1`, decodes the first word
`w0` (`decode_query_windows__L{d}_L{cd}`), runs its loop (`lpLoopBody d cd loop`, the squeeze
loop's template at offset `0`) over the squeezes `1 .. S - 1`, each permuting the state its row's pointer
names, decoding the challenge and storing the pointer to its output run in the next row, and returns the
last row's pointer. The decoders are a group of callees placed after its frame and its run (`os_sq_groupE`):
decoder `j`'s frame at `lpDecPos … fp j`, its windows a run of that frame, which the records' window pointers
name; the loop's iteration `t`'s output run in its frame (`sqStRuns`).

**The statement** (`LpAtDE`, `LpAtE.lean`): with the helper at `fp`, on every memory holding the caller's words
`Lin fp` (the sponge `S0` at `fs0`, the window table at `tabs`, squeeze `j`'s positions `qwPosOf d (w j) i` in
the records at `queries`, offset `j·(128/d) + i`, and the pointers into decoder `j`'s run `qWins` past them),
squeeze `j ≥ 1`'s word the challenge of the squeeze state `j` from `S0`, the helper relates
`[w 0, fs0, queries, tabs, g^S]` to the last row's pointer (`lpLast`), handing back the decoders' runs and the
loop's output runs.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open Common

@[expose] public section

/-! ## The statement -/

/-- The squeeze loop's row of a level of depth `d` and cap depth `cd` (`lpLoopBody`). -/
abbrev lpLvP (d cd : ℕ) : OsLv := lpLv d cd

/-- The decoders' group's base, `level_positions` entered at `fp`: past its frame and its squeeze
run. -/
def lpKidsAt (fs : FnId → ℕ) (name : FnId) (S fp : ℕ) : ℕ := fp + fs name + (S + 1)

/-- Decoder `j`'s frame, `level_positions` entered at `fp`. -/
def lpDecPos (fs : FnId → ℕ) (name loop : FnId) (S d cd fp j : ℕ) : ℕ :=
  sqDecPos fs (lpLvP d cd) loop S (lpKidsAt fs name S fp) j

/-- The loop's frame, `level_positions` entered at `fp`: past the first decoder's. -/
def lpLoopAt (fs : FnId → ℕ) (name : FnId) (S d cd fp : ℕ) : ℕ :=
  lpKidsAt fs name S fp + fs (dqwName d cd)

/-- The pointer in row `1 + t` of the squeeze run: `fs0`, then the loop's iteration `t - 1`'s output run. -/
def lpPtr (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop : FnId) (S d cd fp : ℕ) (t0 : E) (t : ℕ) : E :=
  sqPtr fs cert loop (lpLoopAt fs name S d cd fp) t0 t

/-- The pointer `level_positions` returns: its last row's. -/
def lpLast (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop : FnId) (S d cd fp : ℕ) (t0 : E) : E :=
  lpPtr fs cert name loop S d cd fp t0 (S - 1)

/-- The decoders' runs, decoder `j`'s windows of squeeze `j`'s word `w j`, and the loop's output runs, the
squeezes' states from `S0`. -/
def lpRuns (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop : FnId) (S d cd : ℕ) (S0 : KeccakState)
    (w : ℕ → E) (fp : ℕ) : Layout :=
  sqGroupRuns fs cert (lpLvP d cd) loop S (lpKidsAt fs name S fp) S0 w

/-- The words of `level_positions`: its frame, its squeeze run and its decoders' group. -/
def lpN (fs : FnId → ℕ) (name loop : FnId) (S d cd : ℕ) : ℕ :=
  fs name + (S + 1) + (fs (dqwName d cd) + sqTot fs (lpLvP d cd) loop (S - 1) 0)

/-- The caller's words `level_positions` reads, on a memory: the window table at `tabs`, and in
the records at `queries`, at offset `j·(128/d) + i`, squeeze `j`'s position `i` (of its word `w j`)
and, `qWins` past it, the pointer into decoder `j`'s run (its frame at `dfp j`). -/
def LpMem (cert : FnId → V → ℕ) (S d cd : ℕ) (dfp : ℕ → ℕ) (w : ℕ → E)
    (queries tabs : E) (rd : Reader) : Prop :=
  WinTabs rd tabs ∧ ∀ j < S, ∀ i < 128 / d,
    LoadHolds rd queries (j * (128 / d) + i) (eOfNat (qwPosOf d (w j) i)) ∧
    LoadHolds rd queries (qWins + (j * (128 / d) + i))
      (qwPtrAt cert (dqwName d cd) (dfp j) d cd i)

end
end LeanVM.Guest.Functions
