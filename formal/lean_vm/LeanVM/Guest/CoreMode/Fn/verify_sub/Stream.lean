/-
  LeanVM.Guest.CoreMode.Fn.verify_sub.Stream

  `verify_sub`'s proof stream family: its reads and its callees' runs placed in the stream `hint_stream` writes, made
  up from its residue runs. Sound given `EndExec.VsStreamQ` (`StreamA.lean`).
-/

module

public import LeanVM.Guest.CoreMode.CoreRes
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.CoreMode.Own.verify_sub

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The proof stream's run** `⟨stream, 1, g^0, stream_chunks^STREAM_CHUNK⟩` (values `55`, `42`): the cells
`stream·g^(256j + d)`, `j < e(stream_chunks)`, `d < 256`, `hint_stream`'s `256` residue runs, merged
(`callcres.merged_runs`). -/
def streamQ : CRun := ⟨⟨[(55, 1)], 0⟩, 1, .num 0, .mono ⟨[(42, 256)], 0⟩⟩

/-- Arm `j` of the selector `x` among the branch conditions, if any. -/
def armOf (g : List CCond) (x : ℕ) : Option ℕ :=
  g.findSome? fun
    | .arm y j => if y = x then some j else none
    | _ => none

/-- `open_stacked__L{m}`'s reads past `cursor@4` (value `2920`) under its arm `m` of `size_sel` (value `489`): the
last offset, by `m < 15` (`scripts/core-mode/fn/verify_sub.py`'s `OS_ROOM`: per WHIR level its fold rounds' four words
and nonce, a non-final level's root halves, high part, OOD nonce and value and query nonce, the final level's
coefficients, query nonce and tail rounds of three words). -/
def osRoom : List ℕ := [105, 112, 123, 142, 134, 141, 152, 171, 163, 170, 181, 200, 192, 199, 210]

/-- `link_row_side__L{6 + a}`'s arm `a` of its selector (value `1070`): its stride `S` (the cursor's advance a row,
`([115]·[412])^S`, a row round's words with its nonce) and the last offset of the reads past it (its six column rounds'
words from offset `17`). -/
def lrsRoom : List (ℕ × ℕ) := [(9, 64), (10, 70), (11, 76), (12, 82)]

/-- **A read it places in the stream** under the branch conditions `g`: the link's sent values and pointer slices
`cursor@3·g^j` (`1076`), `j < 144`; `open_stacked`'s nonce `cursor@4` (`2920`) and, under its arm `m`, its words
`cursor@4·g^j`, `1 ≤ j ≤ osRoom[m]`; `link_rounds`' returned cursor `stream·[108]^3·[460]^3·g^16` (three words an
index round, its nonce the third); under `link_row_side`'s arm `a`, the words past its rows,
`stream·[108]^3·[460]^3·([115]·[412])^S·g^j`, `17 ≤ j ≤ K`, `(S, K) = lrsRoom[a]`. -/
def streamCell (g : List CCond) (c : CCell) : Bool :=
  (decide (c.bases = [(1076, 1)]) && Nat.blt c.off 144) ||
  (decide (c.bases = [(2920, 1)]) && (Nat.beq c.off 0 || match armOf g 489 with
    | some m => Nat.ble 1 c.off && Nat.ble c.off (osRoom.getD m 0) && Nat.blt m 15
    | none => false)) ||
  decide (c = ⟨[(55, 1), (108, 3), (460, 3)], 16⟩) ||
  (match armOf g 1070 with
    | some a => Nat.blt a 4 && decide (c.bases = [(55, 1), (108, 3), (115, (lrsRoom.getD a (0, 0)).1),
        (412, (lrsRoom.getD a (0, 0)).1), (460, 3)]) && Nat.ble 17 c.off && Nat.ble c.off (lrsRoom.getD a (0, 0)).2
    | none => false)

/-- **A callee's run it places in the stream** under the branch conditions `g`: `link_rounds`' words
`stream·g^(o + 3i)`, `13 ≤ o < 16`, `i < e([108]·[460]·g)` (three words an index round); `verify_keccak`'s, its `36`
residue runs `cursor@3·g^(o + 36i)`, `144 ≤ o < 180`, `i < e(kb[7]) + 33` (value `120`); under `link_row_side`'s arm
`a`, its rows' residues `stream·[108]^3·[460]^3·g^(o + S·i)`, `17 ≤ o < 17 + S`, `i < e([115]·[412])`,
`S = lrsRoom[a].1`. -/
def streamRun (g : List CCond) (q : CRun) : Bool :=
  (decide (q.base.bases = [(55, 1)]) && Nat.ble 13 q.base.off && Nat.blt q.base.off 16 && Nat.beq q.stride 3 &&
    decide (q.lo = .num 0) && decide (q.hi = .mono ⟨[(108, 1), (460, 1)], 1⟩)) ||
  (decide (q.base.bases = [(1076, 1)]) && Nat.ble 144 q.base.off && Nat.blt q.base.off 180 && Nat.beq q.stride 36 &&
    decide (q.lo = .num 0) && decide (q.hi = .mono ⟨[(120, 1)], 33⟩)) ||
  (match armOf g 1070 with
    | some a => Nat.blt a 4 && decide (q.base.bases = [(55, 1), (108, 3), (460, 3)]) &&
        Nat.beq q.stride (lrsRoom.getD a (0, 0)).1 && Nat.ble 17 q.base.off &&
        Nat.blt q.base.off (17 + q.stride) && decide (q.lo = .num 0) && decide (q.hi = .mono ⟨[(115, 1), (412, 1)], 0⟩)
    | none => false)

/-- **The stream family** under the branch conditions `g`: also `0 < e(stream_chunks)`, the stream not empty (a read
at its first cell lies before the end, so the end is past it). -/
def streamFamU (g : List CCond) : CRes → Bool
  | .sub c q => decide (q = streamQ) && streamCell g c
  | .subR q r => decide (r = streamQ) && streamRun g q
  | .under g' r => streamFamU (g ++ g') r
  | .lt a b => decide (a = .num 0) && decide (b = .val 42)
  | _ => false

/-- **The stream family**: a read or a callee's run the solver places in the stream (`streamCell`, `streamRun`),
under its site's branch conditions. -/
def streamFam (r : CRes) : Bool := streamFamU [] r

end

end LeanVM.Guest.CoreMode.Own.verify_sub
