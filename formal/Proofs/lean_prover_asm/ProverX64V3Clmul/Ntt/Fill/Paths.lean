module

public import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Ntt.StageFill

/-!
# `Stage::fill`'s paths, by its padding count

The code (`ProverX64V3Clmul.Ntt.StageFill`, blocks `b0` to `b53`) tests each of the octet's lanes
against the padding (`cmpq %rdx, …`: RDX is `row_words - n_lanes`, the other operand `8 octet + k`) at
every row, so a walk forks 16 times a row. The padding lanes are a prefix of the octet: `p`, the
octet's padding count (`min 8 (pad - 8 octet)`, `0` when `pad ≤ 8 octet`), decides every test. Each
`p` is one path of blocks (`Calib.execPath`):

- the entry (`b0` to `b5`, the assertions; `b6` and `b7` choose the loop): `entryPath p`;
- `p = 0`: the loop without padding, `b48` (`.LStageFill_43`), then `b49` (`.LStageFill_44`), a row
  each;
- `0 < p`: the loop with padding, a row from `.LStageFill_10` (`b12`) to `.LStageFill_42` (`b11`):
  `rowPath p`, each lane `k` of each half a jump past its load (`k < p`) or the load;
- `b11` ends a row: back to `b12`, or `.LStageFill_45` (`b50`) after the last.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

@[expose] public section

/-- A lane test of the first four lanes: a jump past the load to `l` (the lane is padding), or the
load `ld`. -/
def lane03 (pad : Bool) (b : List Directive) (l : Label) (ld : List Directive) :
    List (List Directive × Option Label) :=
  if pad then [(b, some l)] else [(b, none), (ld, none)]

/-- The first four lanes of a half, `p` of them padding: the tests `t0` to `t3` with their labels
and loads. -/
def half03 (p : Nat) (t : List (List Directive × Label × List Directive)) :
    List (List Directive × Option Label) :=
  (t.zipIdx.map fun ((b, l, ld), k) ↦ lane03 (decide (k < p)) b l ld).flatten

/-- Lanes 4 to 7 of the first half, `q` of them padding (`q ≤ 4`), from `.LStageFill_26` to
`.LStageFill_34`. -/
def half47a : Nat → List (List Directive × Option Label)
  | 0 => [(b28, some ".LStageFill_27"), (b39, none), (b40, none), (b41, some ".LStageFill_33"), (b32, none)]
  | 1 => [(b28, none), (b29, some ".LStageFill_29"), (b40, none), (b41, some ".LStageFill_33"), (b32, none)]
  | 2 => [(b28, none), (b29, none), (b30, some ".LStageFill_31"), (b41, some ".LStageFill_33"), (b32, none)]
  | 3 => [(b28, none), (b29, none), (b30, none), (b31, none), (b32, none)]
  | _ => [(b28, none), (b29, none), (b30, none), (b31, some ".LStageFill_34")]

/-- Lanes 4 to 7 of the second half, `q` of them padding, from `.LStageFill_34` to `.LStageFill_42`. -/
def half47b : Nat → List (List Directive × Option Label)
  | 0 => [(b33, some ".LStageFill_35"), (b44, none), (b45, none), (b46, none), (b47, some ".LStageFill_42")]
  | 1 => [(b33, none), (b34, some ".LStageFill_37"), (b45, none), (b46, none), (b47, some ".LStageFill_42")]
  | 2 => [(b33, none), (b34, none), (b35, some ".LStageFill_39"), (b46, none), (b47, some ".LStageFill_42")]
  | 3 => [(b33, none), (b34, none), (b35, none), (b36, none), (b37, some ".LStageFill_41"),
      (b47, some ".LStageFill_42")]
  | _ => [(b33, none), (b34, none), (b35, none), (b36, some ".LStageFill_42")]

/-- **A row of the loop with padding**, `p` lanes of the octet padding: from `.LStageFill_10` to
`.LStageFill_42`. -/
def rowPath (p : Nat) : List (List Directive × Option Label) :=
  half03 p [(b12, ".LStageFill_12", b13), (b14, ".LStageFill_14", b15), (b16, ".LStageFill_16", b17),
      (b18, ".LStageFill_18", b19)] ++
    half03 p [(b20, ".LStageFill_20", b21), (b22, ".LStageFill_22", b23), (b24, ".LStageFill_24", b25),
      (b26, ".LStageFill_26", b27)] ++
    half47a (p - 4) ++ half47b (p - 4)

/-- **The entry**, at least one row: the assertions (`b1` to `b5` fall through), then the loop by the
padding count `p`: all eight lanes padding (`b6` to `.LStageFill_9`), none (`b7` to `.LStageFill_43`),
some (`b7`, `b8`, `b9` to `.LStageFill_10`). -/
def entryPath (p : Nat) : List (List Directive × Option Label) :=
  chain [b0, b1, b2, b3, b4, b5] ++
    if p = 8 then [(b6, some ".LStageFill_9"), (b9, some ".LStageFill_10")]
    else if p = 0 then [(b6, none), (b7, some ".LStageFill_43")]
    else [(b6, none), (b7, none), (b8, none), (b9, some ".LStageFill_10")]

end

end ProverX64V3Clmul.Ntt.Fill
