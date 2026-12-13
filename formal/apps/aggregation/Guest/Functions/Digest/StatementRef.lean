/-
  Guest.Functions.Digest.StatementRef

  `statement_digest`'s reference function and its meaning.
-/

module

public import Guest.Ref.Link
public import Guest.Ref.Keccak
public import Guest.Functions.Digest.Interface
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `statement_digest`, from its source

`sdRef` is `statement_digest(iv_0, …, da_1, defer)` of `guests/lean_ethereum.py` read line by
line (`Guest.Ref.Lang`): the header cells are the first eight parameters' names (a store of
a parameter into a cell is that parameter's word), the deferred cells are read at `defer`, and
`keccak_cells(cells, st)` into the two cells of `st` is `sponge`, its blocks' states the names
`state j`. `sdRef_sem` is its meaning; `Statement.lean` ties the compiled function to it.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref Common.Parameters
open Common.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- The names of `statement_digest`. -/
inductive SdName where
  /-- Parameter `i`: `iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, da_0, da_1, defer`. -/
  | arg (i : ℕ)
  /-- `defer[GEN ** i]`. -/
  | cell (i : ℕ)
  /-- Cell `j` of the hash's states: block `b`'s cell `c` is `state (13 b + c)`. -/
  | state (j : ℕ)
  /-- `st[j]`. -/
  | out (j : ℕ)
  deriving DecidableEq

instance : Coded SdName where
  code
    | .arg i => 4 * i
    | .cell i => 4 * i + 1
    | .state j => 4 * j + 2
    | .out j => 4 * j + 3

/-- The hashed cells: the eight header parameters, then the deferred cells. -/
def sdMsg : List (Tm SdName) :=
  (List.range 8).map (Tm.v <| .arg ·) ++ (List.range deferStmtCells).map (Tm.v <| .cell ·)

/-- **`statement_digest(iv_0, …, da_1, defer)`.** -/
def sdRef : Func SdName where
  params := [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5, .arg 6, .arg 7, .arg 8]
  body := unroll 0 deferStmtCells (fun i => [.load (.v (.cell i)) (.v (.arg 8)) i]) ++
    sponge (fun j => .v (.state j)) sdMsg 32 [.v (.out 0), .v (.out 1)]
  rets := [.v (.out 0), .v (.out 1)]

/-- The hashed cells, on the names. -/
private theorem sdMsg_eval (ρ : SdName → E) : sdMsg.map (Tm.eval ρ) =
    [ρ (.arg 0), ρ (.arg 1), ρ (.arg 2), ρ (.arg 3), ρ (.arg 4), ρ (.arg 5), ρ (.arg 6),
      ρ (.arg 7)] ++ (List.range deferStmtCells).map (ρ <| .cell ·) := by
  simp [sdMsg, List.range_succ, Tm.eval]

private theorem sdMsg_length : sdMsg.length = 32 := by simp [sdMsg, deferStmtCells]

/-- The statement's bytes are its cells'. -/
private theorem stmtBytes_eq (hdr defer : List E) :
    stmtBytes hdr defer = cellsBytes (hdr ++ defer) := by
  rw [stmtBytes, cellsBytes_append]
  rfl

/-- The names' words, from the arguments, the deferred cells, the returned words and the states'
words `f`. -/
private def sdVal (args cells : List E) (d0 d1 : E) (f : ℕ → E) : SdName → E
  | .arg i => args.getD i 0
  | .cell i => cells.getD i 0
  | .state j => f j
  | .out j => if j = 0 then d0 else d1

/-- **`statement_digest`'s reference function is its meaning.** -/
theorem sdRef_sem (rd : Reader) (args rets : List E) :
    sdRef.Sem rd args rets ↔ MeaningStatementDigest rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    rw [sdRef, Cmd.satList_append, Cmd.satList_unroll] at hb
    refine ⟨(List.range deferStmtCells).map (ρ <| .cell ·), by simp, fun k hk => ?_, ?_⟩
    · simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using hb.1 k (Nat.zero_le _) (by simpa using hk)
    · have := sponge_hashR sdMsg_length hb.2
      rw [sdMsg_eval] at this
      rw [stmtBytes_eq]
      exact HashR.sound2 this
  · intro hm
    obtain ⟨s0, s1, x0, x1, y0, y1, a0, a1, dp, d0, d1, rfl, rfl⟩ :
        ∃ s0 s1 x0 x1 y0 y1 a0 a1 dp d0 d1, args = [s0, s1, x0, x1, y0, y1, a0, a1, dp] ∧
          rets = [d0, d1] := by
      match args, rets, hm with
      | [s0, s1, x0, x1, y0, y1, a0, a1, dp], [d0, d1], _ =>
        exact ⟨s0, s1, x0, x1, y0, y1, a0, a1, dp, d0, d1, rfl, rfl⟩
    obtain ⟨cells, hlen, hr, hd⟩ := hm
    have hh : HashR ([s0, s1, x0, x1, y0, y1, a0, a1] ++ cells) [d0, d1] := by
      have := HashR.honest ([s0, s1, x0, x1, y0, y1, a0, a1] ++ cells) (m := 2) (.inr rfl)
      rwa [List.take_of_length_le (by simp [digestCells]), ← stmtBytes_eq, ← hd] at this
    obtain ⟨f, hf⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (.state j)) sdMsg_length
      (out := [.v (.out 0), .v (.out 1)]) hh
    have hmsg : sdMsg.map (Tm.eval (sdVal [s0, s1, x0, x1, y0, y1, a0, a1, dp] cells d0 d1 f)) =
        [s0, s1, x0, x1, y0, y1, a0, a1] ++ cells := by
      rw [sdMsg_eval]
      congr 1
      exact List.ext_getElem (by simp [hlen]) fun i _ h => by
        simp [sdVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    refine ⟨sdVal [s0, s1, x0, x1, y0, y1, a0, a1, dp] cells d0 d1 f, rfl, ?_, ?_⟩
    · rw [sdRef, Cmd.satList_append, Cmd.satList_unroll]
      refine ⟨fun i _ hi => ⟨?_, trivial⟩, hf _ hmsg (by simp [Tm.eval, sdVal]) fun _ => rfl⟩
      show LoadHolds rd dp i (cells.getD i 0)
      rw [List.getD_eq_getElem _ _ (hlen ▸ hi)]
      exact hr i (hlen ▸ hi)
    · simp [sdRef, Tm.eval, sdVal]

end
end LeanVM.Guest.Functions.Digest
