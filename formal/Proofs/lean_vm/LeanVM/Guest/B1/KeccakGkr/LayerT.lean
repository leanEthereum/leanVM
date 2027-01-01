/-
  LeanVM.Guest.B1.KeccakGkr.LayerT

  `keccak_layer`'s two specializations as one template (`layerT first`), section by section.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Prod
public import LeanVM.Guest.B1.KeccakGkr.LayerRmfe
public import LeanVM.Guest.B1.KeccakGkr.EqFrame
public import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.ValRef
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.KernelLit
import LeanVM.Guest.LitRef
public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
public import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Core.Value.Bits
import LeanVM.Guest.Data.ValNames.«keccak_layer__L0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# `keccak_layer` as a template

The specializations `keccak_layer__L{first}` compile to one statement list up to
the head (`first = 1` copies the waiting word's two cells), the product's table (`prodTab first`,
whose first permutation follows the four loads of the state's cells through `fs0`), the squeeze of
`s`'s challenge (`sqT first`: at `first = 1` a full queue's permutation, at `first = 0` three scalars waiting)
and the first layer's weight section. From the squeeze of `s` on the values are at one of two offsets:
`o = layOff first` up to the first local round's loads, `q = locOff first` from its run on. Sections:

* `headT`: (first) the waiting word's cells copied, the claim's sixteen
  instance weights read (`KC_MU`), and the readers, a straight line of sums over them
  (`KECCAK_PROJ_A`, `KECCAK_PROJ_B`);
* `prodT` (`Prod`): the product's 47 coefficients read and absorbed, and their projection, each
  coefficient times its reader (`KECCAK_PROJ_OUT`);
* `checkT`: the projection plus `ι·κ` against the claim's value;
* `sqT`: the squeeze of `s`'s challenge `t`; `pointT`: `s = keccakLayerPoint t`; `rmfeBlockT`
  (`LayerRmfe`): the instance weights at `s`;
* `hornerT`: the product at `s`;
* `packSetupT`: the pack rounds' first record and the two loops;
* `lastT`, `localRoundsT`, `tReadsT`: the last record read, the eleven position rounds, `t`;
* `eqfT` (`EqFrame`): the lane weights of the local point;
* `weightT`: the claim's weights at the local point (first: `lanesEqT`, the output windows from
  `KECCAK_OWIN_*`; later: `shiftsT` and
  `formAll`, `keccak_shifts_eq` and `keccak_form`);
* `tailT`: the final check, the squeeze of `β`, the next claim's record, and its weights where
  `ι` can flip (`lflipT`, `slice_weight`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Helpers -/

variable {C : CallRel} {rd : Reader} {σ : Val}

theorem holdsList_map_atoms (n : ℕ) (A : ℕ → Atom) : ∀ (next : Prop) (kret : List E → Prop),
    Stmt.HoldsList C rd σ ((List.range n).map fun i ↦ .atom (A i)) next kret ↔
      (∀ i < n, (A i).Holds rd σ) ∧ next := by
  induction n with
  | zero => intro next kret; simp [Stmt.HoldsList]
  | succ n ih =>
    intro next kret
    rw [List.range_succ, List.map_append, holdsList_append, ih]
    simp only [List.map_cons, List.map_nil, Stmt.HoldsList, Stmt.Holds]
    constructor
    · rintro ⟨h, h', hn⟩
      refine ⟨fun i hi ↦ ?_, hn⟩
      rcases Nat.lt_or_ge i n with hin | hin
      · exact h i hin
      · obtain rfl : i = n := by omega
        exact h'
    · rintro ⟨h, hn⟩
      exact ⟨fun i hi ↦ h i (by omega), h n (by omega), hn⟩

theorem eq_of_add_eq_zero' {a b : E} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, e_add_self] using this

/-! ## The readers -/

/-- `KECCAK_PROJ_A`: reader `16 + t` is reader `projA t` plus reader `projB t`. -/
kernel_lit compiled projA : List ℕ := Data.arr_KECCAK_PROJ_A.map (·.1)

/-- `KECCAK_PROJ_B`. -/
kernel_lit compiled projB : List ℕ := Data.arr_KECCAK_PROJ_B.map (·.1)

/-- `KECCAK_PROJ_OUT`: coefficient `k`'s reader. -/
kernel_lit compiled projOut : List ℕ := Data.arr_KECCAK_PROJ_OUT.map (·.1)

/-- The instance weights' base value. -/
def muB (first : ℕ) : ℕ := 11 + 2 * first

/-- The waiting cells copied (first), the instance weights read, the readers. -/
def headT (first : ℕ) : List Stmt :=
  (List.range (2 * first)).map (fun i ↦ .atom (.copy (.n (11 + i)) (.n (1 + i)))) ⧺
    (List.range 16).map (fun i ↦ .atom (.load (.n (muB first + i)) (.n v% "claim") (6 + i))) ⧺
    (List.range 111).map fun t ↦ .atom (.add (.n (muB first + 16 + t))
      (.n (muB first + projA.getD t 0)) (.n (muB first + projB.getD t 0)))

/-! ## The product's tables -/

/-- The product section's positions at the first layer, where the waiting word's two cells wait. -/
kernel_lit compiled prodTab1 : List PPos := prodPositions projOut (muB 1 + Data.const_KECCAK_PROJ_CELLS) [11, 12] none
    none

/-- The product section's positions at a later layer, nothing waiting. -/
kernel_lit compiled prodTab0 : List PPos := prodPositions projOut (muB 0 + Data.const_KECCAK_PROJ_CELLS) [] none none

/-- The product section's positions. -/
def prodTab (first : ℕ) : List PPos := if first = 1 then prodTab1 else prodTab0

/-- The last running sum. -/
def accL (first : ℕ) : ℕ :=
  if first = 1 then lit% ((accLast none prodTab1).getD 0) else lit% ((accLast none prodTab0).getD 0)

/-- The waiting cells of a layer's start: the committed outputs' word's (`p0`, `p1`, copied to `11`, `12`) for the
first. -/
def pend0 (first : ℕ) : List (V × V) := if first = 1 then [(.n 11, .n 12)] else []

/-- The first value of the four loads through `fs0` before the product's first permutation. -/
def ldV (first : ℕ) : ℕ :=
  if first = 1 then lit% ((prodTab1.findSome? (·.ld)).getD 0) else lit% ((prodTab0.findSome? (·.ld)).getD 0)

/-- The sponge the product leaves (`spChain`), its capacity values and its waiting cells: the first layer's. -/
kernel_lit compiled prodEnd1 : List V × List (V × V) :=
  (spChain (vRun (ldV 1) 4, pend0 1) prodTab1).getD ([], [])

/-- A later layer's. -/
kernel_lit compiled prodEnd0 : List V × List (V × V) :=
  (spChain (vRun (ldV 0) 4, pend0 0) prodTab0).getD ([], [])

/-- The capacity values the product leaves: the cells `8..11` of its last permutation's run. -/
def capF (first : ℕ) : List V := if first = 1 then prodEnd1.1 else prodEnd0.1

/-- The waiting cells the product leaves. -/
def pendF (first : ℕ) : List (V × V) := if first = 1 then prodEnd1.2 else prodEnd0.2

/-- The offset of the values from the squeeze of `s` to the first local round's loads: `__L0`'s are `__L1`'s plus
`3`, the padding run it sets at that squeeze less the two cells `__L1` copies. -/
def layOff (first : ℕ) : ℕ := 3 - 3 * first

/-- The offset of the values from the first local round's run on: `__L1`'s, which sets the padding run at that
round's permutation, are `__L0`'s plus the two cells it copies. -/
def locOff (first : ℕ) : ℕ := 2 * first

/-- The padding run's first value: the run is set at the first permutation with a missing cell, the squeeze of
`s` at `first = 0` (its queue holds three scalars), the first local round's at `first = 1`. -/
def padV (first : ℕ) : ℕ := if first = 1 then v% "pad[0]" else val% «keccak_layer__L0» "pad[0]"

/-- The padding run's zero, which every missing rate cell reads. -/
def zeroV (first : ℕ) : ℕ := padV first + 1

/-! ## Head, check, squeeze, Horner -/

/-- The projection plus `ι·κ` against the claim's value. -/
def checkT (a : ℕ) : List Stmt :=
  [.atom (.load (.n (a + 1)) (.n v% "claim") 1), .atom (.mul (.n (a + 2)) (.n v% "iota") (.n (a + 1))),
    .atom (.add (.n (a + 3)) (.n a) (.n (a + 2))), .atom (.load (.n (a + 4)) (.n v% "claim") 0),
    .atom (.assertEq (.n (a + 3)) (.n (a + 4)))]

/-- The squeeze of `s`'s challenge: at `first = 1` the full queue's permutation, at `first = 0` the
padding run and the three waiting scalars', its run from `s_run`; the challenge
(`challengeT`) at `s_t`. -/
def sqT (first : ℕ) : List Stmt :=
  if first = 1 then
    [permA (pendCellsV (pendF 1) ++ capF 1) (vRun v% "s_run" 12)] ⧺
      challengeT (.n v% "s_run") (.n v% "s_run[1]") v% "s_t~0"
  else
    padRunT (padV 0) ⧺
      [permA (rateIns 3 (pendCellsV (pendF 0)) (zeroV 0) ++ capF 0) (vRun val% «keccak_layer__L0» "s_run" 12)] ⧺
        challengeT (.n val% «keccak_layer__L0» "s_run") (.n val% «keccak_layer__L0» "s_run[1]")
          val% «keccak_layer__L0» "s_t~0"

/-- The point `s = (t^2 + t + x^61)·y⁻¹` (`keccakLayerPoint`) from the challenge `t` at `s_t`,
at `s`. -/
def pointT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + v% "s~0")) (.n (o + v% "s_t")) (.n (o + v% "s_t"))),
    .atom (.add (.n (o + v% "s~1")) (.n (o + v% "s~0")) (.n (o + v% "s_t"))),
    .atom (.const (.n (o + v% "s~2")) (word 2305843009213693952 0)),
    .atom (.add (.n (o + v% "s~3")) (.n (o + v% "s~1")) (.n (o + v% "s~2"))),
    .atom (.const (.n (o + v% "s~4")) (word 1 0 1)),
    .atom (.mul (.n (o + v% "s")) (.n (o + v% "s~3")) (.n (o + v% "s~4")))]

/-- The product at `s`, Horner from the top coefficient `a 46`, from the value `b`. -/
def hornerT (a : ℕ → ℕ) (s b : ℕ) : List Stmt :=
  ((List.range 46).map fun j ↦
    [.atom (.mul (.n (b + 2 * j)) (.n (if j = 0 then a 46 else b + 2 * j - 1)) (.n s)),
      .atom (.add (.n (b + 2 * j + 1)) (.n (b + 2 * j)) (.n (a (45 - j))))]).flatten

/-! ## The pack rounds and the local rounds -/

/-- The pack rounds' first record (`rounds`, `rounds`: the address of `s`'s run, the cursor past
the product, the product at `s`), the eight-round loop on `step_g`, and the remainder loop on
`rem_g` from `rounds·step_g`, `prev_point·step_g⁸`, `point·step_g⁸`. -/
def packSetupT (o first : ℕ) : List Stmt :=
  [.atom (.load (.n (o + v% "prev_point")) (.n v% "claim") 2),
    .atom (.hint (.allocDyn (.n (o + v% "points")) (.n v% "y_g"))),
    .atom (.hint (.alloc (.n (o + v% "rounds")) 33)),
    addrT (o + v% "s_addr") (vRun (o + v% "s_run") 12),
    .atom (.load (.n (o + v% "s_addr")) (.n (o + v% "rounds")) 0),
    .atom (.const (.n (o + v% "rec_cursor~0")) (word 140737488355328 0)),
    .atom (.mul (.n (o + v% "rec_cursor")) (.n v% "cursor@1") (.n (o + v% "rec_cursor~0"))),
    .atom (.load (.n (o + v% "rec_cursor")) (.n (o + v% "rounds")) 11),
    .atom (.load (.n (o + v% "prod_s")) (.n (o + v% "rounds")) 22),
    .atom (.const (.n (o + v% "pack_more~0")) (word 1 0)),
    .atom (.add (.n (o + v% "pack_more")) (.n (o + v% "pack_more~0")) (.n v% "step_g")),
    .atom (.const (.n (o + v% "pack_one")) (word 1 0)),
    .callIf (.n (o + v% "pack_more")) (packLoopName first)
      [.n (o + v% "pack_one"), .n v% "step_g", .n (o + v% "rounds"), .n (o + v% "prev_point"), .n (o + v% "points")],
    .atom (.mul (.n (o + v% "rem_rounds")) (.n (o + v% "rounds")) (.n v% "step_g")),
    .atom (.mul (.n (o + v% "rem_prev~0")) (.n v% "step_g") (.n v% "step_g")),
    .atom (.mul (.n (o + v% "rem_prev~1")) (.n (o + v% "rem_prev~0")) (.n (o + v% "rem_prev~0"))),
    .atom (.mul (.n (o + v% "rem_prev~2")) (.n (o + v% "rem_prev~1")) (.n (o + v% "rem_prev~1"))),
    .atom (.mul (.n (o + v% "rem_prev")) (.n (o + v% "prev_point")) (.n (o + v% "rem_prev~2"))),
    .atom (.mul (.n (o + v% "rem_point~0")) (.n v% "step_g") (.n v% "step_g")),
    .atom (.mul (.n (o + v% "rem_point~1")) (.n (o + v% "rem_point~0")) (.n (o + v% "rem_point~0"))),
    .atom (.mul (.n (o + v% "rem_point~2")) (.n (o + v% "rem_point~1")) (.n (o + v% "rem_point~1"))),
    .atom (.mul (.n (o + v% "rem_point")) (.n (o + v% "points")) (.n (o + v% "rem_point~2"))),
    .atom (.const (.n (o + v% "rem_more~0")) (word 1 0)),
    .atom (.add (.n (o + v% "rem_more")) (.n (o + v% "rem_more~0")) (.n v% "rem_g")),
    .atom (.const (.n (o + v% "rem_one")) (word 1 0)),
    .callIf (.n (o + v% "rem_more")) (remLoopName first)
      [.n (o + v% "rem_one"), .n v% "rem_g", .n (o + v% "rem_rounds"), .n (o + v% "rem_prev"), .n (o + v% "rem_point")]]

/-- The last record (`rounds·step_g·rem_g`) read, the local point allocated. -/
def lastT (o : ℕ) : List Stmt :=
  [.atom (.mul (.n (o + v% "last_rec")) (.n (o + v% "rem_rounds")) (.n v% "rem_g"))] ⧺
    (List.range 3).map (fun j ↦ .atom (.load (.n (o + v% "last_fs" + j)) (.n (o + v% "last_rec")) (11 * j))) ⧺
    [.atom (.hint (.alloc (.n (o + v% "local_point")) 11))]

/-- Before the first local round's permutation: the loads of the state's cells through the last
record's pointer and, at `first = 1`, the padding run. -/
def loc0Pre (first : ℕ) : List Stmt :=
  stLoadT (.n (layOff first + v% "last_fs")) (layOff first + v% "local_cap") ⧺
      if first = 1 then padRunT (padV 1) else []

/-- The eleven local rounds. -/
def layerLocalT (first : ℕ) : List Stmt :=
  localRoundsT (.n (layOff first + v% "last_cursor")) (.n (layOff first + v% "local_point"))
      (.n (layOff first + v% "last_value"))
    (loc0Pre first) (vRun (layOff first + v% "local_cap") 4) (zeroV first) (layOff first + v% "round")
    (locOff first + val% «keccak_layer__L0» "round_run[0]") 11

/-- `t`'s three words, from the cursor `last_cursor`. -/
def tReadsT (o q : ℕ) : List Stmt :=
  fsNextT (.n (o + v% "last_cursor")) 33 (q + val% «keccak_layer__L0» "t[0]") ⧺
      fsNextT (.n (o + v% "last_cursor")) 34 (q + val% «keccak_layer__L0» "t[1]") ⧺
    fsNextT (.n (o + v% "last_cursor")) 35 (q + val% «keccak_layer__L0» "t[2]")

/-- The cells of `t`'s three words, two each, past `locOff first`. -/
def layTCells : List ℕ :=
  [val% «keccak_layer__L0» "t_cell[0]", val% «keccak_layer__L0» "t_cell[1]", val% «keccak_layer__L0» "t_cell[2]",
    val% «keccak_layer__L0» "t_cell[3]", val% «keccak_layer__L0» "t_cell[4]", val% «keccak_layer__L0» "t_cell[5]"]

/-- The lane weights of the local point (`f_lanes[LANE_OFF + i]`). -/
def laneW (q i : ℕ) : ℕ := eqfVal (q + val% «keccak_layer__L0» "lane_w") 5 25 4 i

/-! ## The first claim's weight -/

/-- The low four slice coordinates' factor from `B` (at `B + 22`): `1 + local_0 (1 + g)`, times
`1 + local_t (1 + g^(2^t))` for `t = 1, 2, 3`. -/
def lowT (loc : V) (B : ℕ) : List Stmt :=
  [.atom (.const (.n B) (word 1 0)), .atom (.load (.n (B + 1)) loc 0),
    .atom (.const (.n (B + 2)) (word 3 0)), .atom (.mul (.n (B + 3)) (.n (B + 1)) (.n (B + 2))),
    .atom (.add (.n (B + 4)) (.n B) (.n (B + 3)))] ⧺
  ((List.range 3).map fun t ↦
    [.atom (.const (.n (B + 5 + 6 * t)) (word 1 0)),
      .atom (.load (.n (B + 6 + 6 * t)) loc (t + 1)),
      .atom (.const (.n (B + 7 + 6 * t)) (word (2 ^ (2 ^ (t + 1)) + 1) 0)),
      .atom (.mul (.n (B + 8 + 6 * t)) (.n (B + 6 + 6 * t)) (.n (B + 7 + 6 * t))),
      .atom (.add (.n (B + 9 + 6 * t)) (.n (B + 5 + 6 * t)) (.n (B + 8 + 6 * t))),
      .atom (.mul (.n (B + 10 + 6 * t)) (.n (B + 4 + 6 * t)) (.n (B + 9 + 6 * t)))]).flatten

/-- The blocks from `B` (`z4`, `z5` at `B`, `B + 1`): `Q_0 = 0` at `B + 6`, `Q_k` at
`blkV B k = B + 3 + 4k`, `k = 1 … 4`. -/
def blocksT (loc : V) (B : ℕ) : List Stmt :=
  [.atom (.load (.n B) loc 4), .atom (.load (.n (B + 1)) loc 5),
    .atom (.const (.n (B + 2)) (word 1 0)), .atom (.add (.n (B + 3)) (.n (B + 2)) (.n B)),
    .atom (.const (.n (B + 4)) (word 1 0)), .atom (.add (.n (B + 5)) (.n (B + 4)) (.n (B + 1))),
    .atom (.const (.n (B + 6)) 0),
    .atom (.mul (.n (B + 7)) (.n (B + 3)) (.n (B + 5))),
    .atom (.const (.n (B + 8)) (word (2 ^ 16) 0)), .atom (.mul (.n (B + 9)) (.n B) (.n (B + 5))),
    .atom (.mul (.n (B + 10)) (.n (B + 8)) (.n (B + 9))), .atom (.add (.n (B + 11)) (.n (B + 7)) (.n (B + 10))),
    .atom (.const (.n (B + 12)) (word (2 ^ 32) 0)), .atom (.mul (.n (B + 13)) (.n (B + 3)) (.n (B + 1))),
    .atom (.mul (.n (B + 14)) (.n (B + 12)) (.n (B + 13))),
    .atom (.add (.n (B + 15)) (.n (B + 11)) (.n (B + 14))),
    .atom (.const (.n (B + 16)) (word (2 ^ 48) 0)), .atom (.mul (.n (B + 17)) (.n B) (.n (B + 1))),
    .atom (.mul (.n (B + 18)) (.n (B + 16)) (.n (B + 17))),
    .atom (.add (.n (B + 19)) (.n (B + 15)) (.n (B + 18)))]

/-- Where `blocksT B` writes `Q_k`, `k ≤ 4`. -/
def blkV (B k : ℕ) : ℕ := if k = 0 then B + 6 else B + 3 + 4 * k

/-- `Σ_lane f[lane]·words[lane]` from `B` (at `B + 73`). -/
def lanesSumT (lp : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  [.atom (.load (.n B) lp 0), .atom (.mul (.n (B + 1)) (.n (f 0)) (.n B))] ⧺
  ((List.range 24).map fun i ↦
    [.atom (.load (.n (B + 2 + 3 * i)) lp (i + 1)),
      .atom (.mul (.n (B + 3 + 3 * i)) (.n (f (i + 1))) (.n (B + 2 + 3 * i))),
      .atom (.add (.n (B + 4 + 3 * i)) (.n (B + 1 + 3 * i)) (.n (B + 3 + 3 * i)))]).flatten

/-- Output window `k` from `b`: its word read at `lp` times `SCALE` (no product when
`SCALE = 1`), times its blocks `Q_END + Q_FROM`. Returns the statements and the product's value,
the last. -/
def owinCore (lp : V) (blk : ℕ → ℕ) (k b : ℕ) : List Stmt × ℕ :=
  let sv := if owScaleW k = (1, 0, 0) then b else b + 2
  ((if owScaleW k = (1, 0, 0) then [.atom (.load (.n b) lp (owWord k))] else
      [.atom (.load (.n b) lp (owWord k)), .atom (.const (.n (b + 1)) (owScale k)),
        .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))]) ++
    [.atom (.add (.n (sv + 1)) (.n (blk (owEnd k / 16))) (.n (blk (owFrom k / 16)))),
      .atom (.mul (.n (sv + 2)) (.n sv) (.n (sv + 1)))],
    sv + 2)

/-- Window `k` from `b` onto the lane's running sum `acc`: the statements, the next value and the
sum's value. -/
def owinT (lp : V) (blk : ℕ → ℕ) (k b : ℕ) : Option ℕ → List Stmt × ℕ × ℕ
  | none => ((owinCore lp blk k b).1, (owinCore lp blk k b).2 + 1, (owinCore lp blk k b).2)
  | some t => ((owinCore lp blk k b).1 ++
      [.atom (.add (.n ((owinCore lp blk k b).2 + 1)) (.n t) (.n (owinCore lp blk k b).2))],
      (owinCore lp blk k b).2 + 2, (owinCore lp blk k b).2 + 1)

/-- The windows `ks` of a lane from `b`, onto `acc`. -/
def owinsT (lp : V) (blk : ℕ → ℕ) : List ℕ → ℕ → Option ℕ → List Stmt × ℕ × Option ℕ
  | [], b, acc => ([], b, acc)
  | k :: ks, b, acc =>
      let r := owinT lp blk k b acc
      let s := owinsT lp blk ks r.2.1 (some r.2.2)
      (r.1 ++ s.1, s.2.1, s.2.2)

/-- The lanes `ls` from `b`, onto the total `tot`: a lane with windows adds `f[lane]` times their
sum. Returns the statements, the next value and the total's value. -/
def lanesWinT (lp : V) (blk f : ℕ → ℕ) : List ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], b, tot => ([], b, tot)
  | l :: ls, b, tot =>
      match owinsT lp blk (owLanes l) b none with
      | (_, _, none) => lanesWinT lp blk f ls b tot
      | (s, b', some w) =>
          let r := lanesWinT lp blk f ls (b' + 2) (b' + 1)
          (s ++ [.atom (.mul (.n b') (.n (f l)) (.n w)), .atom (.add (.n (b' + 1)) (.n tot) (.n b'))] ++ r.1,
            r.2.1, r.2.2)

/-- The lanes' windows of the first weight section from `B`. -/
def firstWins (lp : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt × ℕ × ℕ :=
  lanesWinT lp (blkV (B + 23)) f (List.range 25) (B + 118) (B + 117)

/-- **The first claim's weight** from `B` (`verifier::keccak::output_weights` at the local point):
`low` (`lowT`), the blocks (`blocksT`), `Σ_lane f[lane]·words[lane]` times `Q_4` (`B + 117`),
the lanes' windows (`lanesWinT`), and `low` times the total. -/
def lanesEqT (lp loc : V) (f : ℕ → ℕ) (B : ℕ) : List Stmt :=
  lowT loc B ⧺ blocksT loc (B + 23) ⧺ lanesSumT lp f (B + 43) ⧺
    [.atom (.mul (.n (B + 117)) (.n (B + 116)) (.n (blkV (B + 23) 4)))] ⧺ (firstWins lp f B).1 ⧺
    [.atom (.mul (.n (firstWins lp f B).2.1) (.n (B + 22)) (.n (firstWins lp f B).2.2))]

/-! ## A later claim's weight: `keccak_shifts_eq` -/

/-- Bit `t` of the two points from `B`: `a_t`, `b_t`, `1`, `1 + a_t`, `1`, `1 + b_t`,
`(1 + a_t)(1 + b_t)`, `a_t b_t`, then the weights `e_t = (1 + a_t)(1 + b_t) + a_t b_t`, and below
the top bit `u_t = a_t (1 + b_t)`, `v_t = (1 + a_t) b_t`, at the top bit `s_t = a_t + b_t`
. -/
def bitT (aP bP : V) (t B : ℕ) : List Stmt :=
  [.atom (.load (.n B) aP t), .atom (.load (.n (B + 1)) bP t),
    .atom (.const (.n (B + 2)) (word 1 0)), .atom (.add (.n (B + 3)) (.n (B + 2)) (.n B)),
    .atom (.const (.n (B + 4)) (word 1 0)), .atom (.add (.n (B + 5)) (.n (B + 4)) (.n (B + 1))),
    .atom (.mul (.n (B + 6)) (.n (B + 3)) (.n (B + 5))), .atom (.mul (.n (B + 7)) (.n B) (.n (B + 1))),
    .atom (.add (.n (B + 8)) (.n (B + 6)) (.n (B + 7)))] ⧺
  if t = 5 then [.atom (.add (.n (B + 9)) (.n B) (.n (B + 1)))]
  else [.atom (.mul (.n (B + 9)) (.n B) (.n (B + 5))), .atom (.mul (.n (B + 10)) (.n (B + 3)) (.n (B + 1)))]

/-- `carry_step(c0, c1, n0, n1, e, u, v, t)` from `B`. -/
def carryT (c0 c1 : ℕ → ℕ) (e u v : ℕ) (t B : ℕ) : List Stmt :=
  [.atom (.mul (.n B) (.n (c0 0)) (.n e)), .atom (.mul (.n (B + 1)) (.n (c0 0)) (.n u)),
    .atom (.mul (.n (B + 2)) (.n (c0 0)) (.n v))] ⧺
  ((List.range (2 ^ t - 1)).map fun i ↦
    [.atom (.mul (.n (B + 3 + 8 * i)) (.n (c0 (i + 1))) (.n e)),
      .atom (.mul (.n (B + 4 + 8 * i)) (.n (c1 (i + 1))) (.n u)),
      .atom (.add (.n (B + 5 + 8 * i)) (.n (B + 3 + 8 * i)) (.n (B + 4 + 8 * i))),
      .atom (.mul (.n (B + 6 + 8 * i)) (.n (c1 (i + 1))) (.n v)),
      .atom (.mul (.n (B + 7 + 8 * i)) (.n (c0 (i + 1))) (.n u)),
      .atom (.mul (.n (B + 8 + 8 * i)) (.n (c0 (i + 1))) (.n v)),
      .atom (.mul (.n (B + 9 + 8 * i)) (.n (c1 (i + 1))) (.n e)),
      .atom (.add (.n (B + 10 + 8 * i)) (.n (B + 8 + 8 * i)) (.n (B + 9 + 8 * i)))]).flatten

/-- Where `carryT` writes `n0[q]`. -/
def carryN0 (t B q : ℕ) : ℕ :=
  if q = 0 then B else if q = 2 ^ t then B + 1 else if q < 2 ^ t then B + 5 + 8 * (q - 1)
  else B + 7 + 8 * (q - 2 ^ t - 1)

/-- Where `carryT` writes `n1[q]` (`q ≠ 0`). -/
def carryN1 (t B q : ℕ) : ℕ :=
  if q = 2 ^ t then B + 2 else if q < 2 ^ t then B + 6 + 8 * (q - 1)
  else B + 10 + 8 * (q - 2 ^ t - 1)

/-- `carry_wrap(c0, c1, out, e, s, t)` from `B`. -/
def carryWrapT (c0 c1 : ℕ → ℕ) (e s : ℕ) (t B : ℕ) : List Stmt :=
  [.atom (.mul (.n B) (.n (c0 0)) (.n e)), .atom (.mul (.n (B + 1)) (.n (c0 0)) (.n s))] ⧺
  ((List.range (2 ^ t - 1)).map fun i ↦
    [.atom (.mul (.n (B + 2 + 6 * i)) (.n (c0 (i + 1))) (.n e)),
      .atom (.mul (.n (B + 3 + 6 * i)) (.n (c1 (i + 1))) (.n s)),
      .atom (.add (.n (B + 4 + 6 * i)) (.n (B + 2 + 6 * i)) (.n (B + 3 + 6 * i))),
      .atom (.mul (.n (B + 5 + 6 * i)) (.n (c0 (i + 1))) (.n s)),
      .atom (.mul (.n (B + 6 + 6 * i)) (.n (c1 (i + 1))) (.n e)),
      .atom (.add (.n (B + 7 + 6 * i)) (.n (B + 5 + 6 * i)) (.n (B + 6 + 6 * i)))]).flatten

/-- Where `carryWrapT` writes `out[q]`. -/
def wrapOut (t B q : ℕ) : ℕ :=
  if q = 0 then B else if q = 2 ^ t then B + 1 else if q < 2 ^ t then B + 4 + 6 * (q - 1)
  else B + 7 + 6 * (q - 2 ^ t - 1)

/-- The shifts `keccak_form` uses: `ρ` and `ρ + 1`, ascending (`KECCAK_SHIFT_USED`). -/
def shiftUsed : List ℕ :=
  ((List.range 64).filter fun r ↦ keccakRho.contains r || keccakRho.contains ((r + 63) % 64))

/-- `shifts[r]` for the used `r` from `b`: `low0[r % 8]·high[r / 8]`, plus
`low1[r % 8]·high[r / 8 + 1]` unless `r % 8 = 0`. -/
def shOutT (low0 low1 high : ℕ → ℕ) : List ℕ → ℕ → List Stmt
  | [], _ => []
  | r :: rs, b =>
      if r % 8 = 0 then
        .atom (.mul (.n b) (.n (low0 0)) (.n (high (r / 8)))) :: shOutT low0 low1 high rs (b + 1)
      else
        [.atom (.mul (.n b) (.n (low0 (r % 8))) (.n (high (r / 8)))),
          .atom (.mul (.n (b + 1)) (.n (low1 (r % 8))) (.n (high ((r / 8 + 1) % 8)))),
          .atom (.add (.n (b + 2)) (.n b) (.n (b + 1)))] ⧺ shOutT low0 low1 high rs (b + 3)

/-- Where `shOutT` writes `shifts[r]`. -/
def shOutV : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: rs, b, q =>
      if r % 8 = 0 then (if q = r then b else shOutV rs (b + 1) q)
      else (if q = r then b + 2 else shOutV rs (b + 3) q)

/-- The bit weights' values from `B0`. -/
def bitEv (B0 t : ℕ) : ℕ := B0 + 11 * t + 8
def bitUv (B0 t : ℕ) : ℕ := B0 + 11 * t + 9
def bitVv (B0 t : ℕ) : ℕ := B0 + 11 * t + 10
def bitSv (B0 t : ℕ) : ℕ := B0 + 11 * t + 9

/-- `keccak_shifts_eq(a, b, shifts)` from `B0`: the six bits, the low carries (bits `1`, `2` on
bit `0`), the high ones (bit `4` on bit `3`, bit `5` wrapping), the used shifts. -/
def shiftsT (aP bP : V) (B0 : ℕ) : List Stmt :=
  ((List.range 6).map fun t ↦ bitT aP bP t (B0 + 11 * t)).flatten ⧺
  carryT (fun p ↦ if p = 0 then bitEv B0 0 else bitUv B0 0) (fun _ ↦ bitVv B0 0)
    (bitEv B0 1) (bitUv B0 1) (bitVv B0 1) 1 (B0 + 65) ⧺
  carryT (carryN0 1 (B0 + 65)) (carryN1 1 (B0 + 65)) (bitEv B0 2) (bitUv B0 2) (bitVv B0 2) 2
    (B0 + 76) ⧺
  carryT (fun p ↦ if p = 0 then bitEv B0 3 else bitUv B0 3) (fun _ ↦ bitVv B0 3)
    (bitEv B0 4) (bitUv B0 4) (bitVv B0 4) 1 (B0 + 103) ⧺
  carryWrapT (carryN0 1 (B0 + 103)) (carryN1 1 (B0 + 103)) (bitEv B0 5) (bitSv B0 5) 2 (B0 + 114) ⧺
  shOutT (carryN0 2 (B0 + 76)) (carryN1 2 (B0 + 76)) (wrapOut 2 (B0 + 114)) shiftUsed (B0 + 134)

/-- Where `shiftsT` writes `shifts[r]`. -/
def shiftsV (B0 r : ℕ) : ℕ := shOutV shiftUsed (B0 + 134) r

/-- The value after `shiftsT`. -/
def shiftsEnd (B0 : ℕ) : ℕ := B0 + 244

/-! ## A later claim's weight: `keccak_form` -/

/-- An addition onto a running sum (none: the first term, no statement). -/
def addOpt (o : Option ℕ) (v b : ℕ) : List Stmt × ℕ × ℕ :=
  match o with
  | none => ([], b, v)
  | some t => ([.atom (.add (.n b) (.n t) (.n v))], b + 1, b)

/-- The running sums of `keccak_form`: the total, a column's sums and its `f` sum. -/
structure FAcc where
  tot : Option ℕ
  acc : Option ℕ
  accn : Option ℕ
  facc : Option ℕ

/-- Lane `lane` from `b`: its weight read, `moved`, `f·moved` onto the total, `moved` and the
next shift's product onto the column, `f` onto the column's. -/
def formEnt (lp : V) (sh f : ℕ → ℕ) (lane b : ℕ) (st : FAcc) : List Stmt × ℕ × FAcc :=
  let r1 := addOpt st.tot (b + 2) (b + 3)
  let r2 := addOpt st.acc (b + 1) r1.2.1
  let r3 := addOpt st.accn r2.2.1 (r2.2.1 + 1)
  let r4 := addOpt st.facc (f lane) r3.2.1
  ([.atom (.load (.n b) lp (keccakPi lane)),
    .atom (.mul (.n (b + 1)) (.n b) (.n (sh (keccakRho.getD lane 0)))),
    .atom (.mul (.n (b + 2)) (.n (f lane)) (.n (b + 1)))] ⧺ r1.1 ++ r2.1 ⧺
    [.atom (.mul (.n r2.2.1) (.n b) (.n (sh ((keccakRho.getD lane 0 + 1) % 64))))] ⧺ r3.1 ++ r4.1,
    r4.2.1, ⟨some r1.2.2, some r2.2.2, some r3.2.2, some r4.2.2⟩)

/-- The lanes `x + 5y` of a column, `y ∈ ys`. -/
def formEnts (lp : V) (sh f : ℕ → ℕ) (x : ℕ) : List ℕ → ℕ → FAcc → List Stmt × ℕ × FAcc
  | [], b, st => ([], b, st)
  | y :: ys, b, st =>
      let e := formEnt lp sh f (x + 5 * y) b st
      let r := formEnts lp sh f x ys e.2.1 e.2.2
      (e.1 ++ r.1, r.2.1, r.2.2)

/-- The columns `x ∈ xs`: each one's lanes, then its sums copied (`column`, `column_next`,
`f_column`). Returns the statements, the next value, the total and the copies. -/
def formCols (lp : V) (sh f : ℕ → ℕ) : List ℕ → ℕ → Option ℕ →
    List Stmt × ℕ × Option ℕ × List (ℕ × ℕ × ℕ)
  | [], b, tot => ([], b, tot, [])
  | x :: xs, b, tot =>
      let e := formEnts lp sh f x [0, 1, 2, 3, 4] b ⟨tot, none, none, none⟩
      let b1 := e.2.1
      let r := formCols lp sh f xs (b1 + 3) e.2.2.tot
      (e.1 ⧺ [.atom (.copy (.n b1) (.n (e.2.2.acc.getD 0))),
          .atom (.copy (.n (b1 + 1)) (.n (e.2.2.accn.getD 0))),
          .atom (.copy (.n (b1 + 2)) (.n (e.2.2.facc.getD 0)))] ⧺ r.1,
        r.2.1, r.2.2.1, (b1, b1 + 1, b1 + 2) :: r.2.2.2)

/-- The final loop: `total += f_column[x]·(column[x + 1] + column_next[x - 1])`. -/
def formFin (cols : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], b, tot => ([], b, tot)
  | x :: xs, b, tot =>
      let r := formFin cols xs (b + 3) (b + 2)
      ([.atom (.add (.n b) (.n (cols.getD ((x + 1) % 5) default).1)
          (.n (cols.getD ((x + 4) % 5) default).2.1)),
        .atom (.mul (.n (b + 1)) (.n (cols.getD x default).2.2) (.n b)),
        .atom (.add (.n (b + 2)) (.n tot) (.n (b + 1)))] ⧺ r.1, r.2.1, r.2.2)

/-- `keccak_form(lanes, shifts, f_lanes, LANE_OFF)` from `B`: the statements, the next value and
the total's value. -/
def formAll (lp : V) (sh f : ℕ → ℕ) (B : ℕ) : List Stmt × ℕ × ℕ :=
  let c := formCols lp sh f [0, 1, 2, 3, 4] B none
  let r := formFin c.2.2.2 [0, 1, 2, 3, 4] c.2.1 (c.2.2.1.getD 0)
  (c.1 ++ r.1, r.2.1, r.2.2)

/-! ## The weight section and the tail -/

/-- The weight section; a later claim's weight copied out of `keccak_form`'s total. -/
def weightT (first o q : ℕ) : List Stmt :=
  if first = 1 then
    .atom (.load (.n (q + val% «keccak_layer__L0» "claim_lanes")) (.n v% "claim") 3) ::
      lanesEqT (.n (q + val% «keccak_layer__L0» "claim_lanes")) (.n (o + v% "local_point")) (laneW q)
          (q + val% «keccak_layer__L0» "claim_local")
  else
    [.atom (.load (.n (q + val% «keccak_layer__L0» "claim_lanes")) (.n v% "claim") 3),
      .atom (.load (.n (q + val% «keccak_layer__L0» "claim_local")) (.n v% "claim") 4)] ⧺
      shiftsT (.n (q + val% «keccak_layer__L0» "claim_local")) (.n (o + v% "local_point"))
          (q + val% «keccak_layer__L0» "shifts") ⧺
      (formAll (.n (q + val% «keccak_layer__L0» "claim_lanes")) (shiftsV (q + val% «keccak_layer__L0» "shifts"))
          (laneW q) (shiftsEnd (q + val% «keccak_layer__L0» "shifts"))).1 ⧺
      [.atom (.copy (.n (formAll (.n (q + val% «keccak_layer__L0» "claim_lanes"))
          (shiftsV (q + val% «keccak_layer__L0» "shifts")) (laneW q)
        (shiftsEnd (q + val% «keccak_layer__L0» "shifts"))).2.1)
        (.n (formAll (.n (q + val% «keccak_layer__L0» "claim_lanes")) (shiftsV (q + val% «keccak_layer__L0» "shifts"))
            (laneW q) (shiftsEnd (q + val% «keccak_layer__L0» "shifts"))).2.2))]

/-- The weight's value. -/
def weightVal (first q : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (q + val% «keccak_layer__L0» "claim_lanes")) (laneW q)
      (q + val% «keccak_layer__L0» "claim_local")).2.1
  else (formAll (.n (q + val% «keccak_layer__L0» "claim_lanes")) (shiftsV (q + val% «keccak_layer__L0» "shifts"))
      (laneW q) (shiftsEnd (q + val% «keccak_layer__L0» "shifts"))).2.1

/-- The value after the weight section. -/
def weightEnd (first q : ℕ) : ℕ :=
  if first = 1 then (firstWins (.n (q + val% «keccak_layer__L0» "claim_lanes")) (laneW q)
      (q + val% «keccak_layer__L0» "claim_local")).2.1 + 1
  else (formAll (.n (q + val% «keccak_layer__L0» "claim_lanes")) (shiftsV (q + val% «keccak_layer__L0» "shifts"))
      (laneW q) (shiftsEnd (q + val% «keccak_layer__L0» "shifts"))).2.1 + 1

/-- The next claim's lanes: `f[x] + β (f[x - 1] + β f[x - 2])` in each row, from `B`. -/
def lanesOutT (beta : ℕ) (f : ℕ → ℕ) (lp B : ℕ) : List Stmt :=
  ((List.range 25).map fun i ↦
    [.atom (.mul (.n (B + 4 * i)) (.n beta) (.n (f ((i % 5 + 3) % 5 + 5 * (i / 5))))),
      .atom (.add (.n (B + 4 * i + 1)) (.n (f ((i % 5 + 4) % 5 + 5 * (i / 5)))) (.n (B + 4 * i))),
      .atom (.mul (.n (B + 4 * i + 2)) (.n beta) (.n (B + 4 * i + 1))),
      .atom (.add (.n (B + 4 * i + 3)) (.n (f i)) (.n (B + 4 * i + 2))),
      .atom (.load (.n (B + 4 * i + 3)) (.n lp) i)]).flatten

/-- The value after `eqfT pt off n count b`. -/
def eqfEnd (n count b : ℕ) : ℕ := eqfBase b (n - 1) + 3 + 2 ^ (n - 1) + eqfK n count (n - 1)

/-- The lane and slice offsets of a later claim's weight at position `2^i - 1` of lane `0`: `θ`'s
transpose through `ρ`, `π`. -/
def flipOffs (i : ℕ) : List (ℕ × ℕ) :=
  (keccakPi 0, (2 ^ i - 1 + keccakRho.getD 0 0) % 64) ::
    (List.range 5).flatMap fun y ↦
      [(keccakPi (1 + 5 * y), (2 ^ i - 1 + keccakRho.getD (1 + 5 * y) 0) % 64),
        (keccakPi (4 + 5 * y), (2 ^ i + keccakRho.getD (4 + 5 * y) 0) % 64)]

/-- `slice_weight`'s factor for slice `z`: the top coordinate's (`top`) when `z ≥ 32`, else
`1 + top` (`top1`). -/
def topOf (top top1 z : ℕ) : ℕ := if z / 32 = 1 then top else top1

/-- Flip `i` from `b`: over `flipOffs i`, the lane weight read at `lp`, the slice
weight `slices[z % 32]·top(z)`, their product, summed; the flip at `b + 42`. -/
def lflipT (lp : V) (sl : ℕ → ℕ) (top top1 i b : ℕ) : List Stmt :=
  match flipOffs i with
  | [] => []
  | o :: os =>
      [.atom (.load (.n b) lp o.1), .atom (.mul (.n (b + 1)) (.n (sl (o.2 % 32))) (.n (topOf top top1 o.2))),
        .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))] ⧺
      ((List.range os.length).map fun k ↦
        [.atom (.load (.n (b + 3 + 4 * k)) lp (os.getD k default).1),
          .atom (.mul (.n (b + 4 + 4 * k)) (.n (sl ((os.getD k default).2 % 32)))
            (.n (topOf top top1 (os.getD k default).2))),
          .atom (.mul (.n (b + 5 + 4 * k)) (.n (b + 3 + 4 * k)) (.n (b + 4 + 4 * k))),
          .atom (.add (.n (b + 6 + 4 * k)) (.n (b + 2 + 4 * k))
            (.n (b + 5 + 4 * k)))]).flatten

/-- The slice tree of the local point's first five coordinates. -/
def sliceB (W : ℕ) : ℕ := W + 113

/-- The top coordinate, `top`; `top1 = 1 + top` at `+ 2`; the flips' buffer at `+ 3`. -/
def topV (W : ℕ) : ℕ := eqfEnd 5 32 (sliceB W)

/-- The flips, from `topV W + 4`, each `43` values; then their stores and the flips' pointer. -/
def lflipsT (W : ℕ) : List Stmt :=
  ((List.range 7).map fun i ↦
    lflipT (.n (W + 12)) (eqfVal (sliceB W) 5 32 4) (topV W) (topV W + 2) i (topV W + 4 + 43 * i) ⧺
      [.atom (.load (.n (topV W + 4 + 43 * i + 42)) (.n (topV W + 3)) i)]).flatten

/-- The final check, the squeeze of `β` (continuing the last local round's run, its missing cells the
padding run's zero `z`) into the run from `W + 5`, `β` its challenge at `W + 19` (`challengeT`), the
next claim's record, its flips, the return (the address of `β`'s run and the cursor); `W` the first
value, `wv` the weight's, `o` and `q` the offsets. -/
def tailT (o q W wv z : ℕ) : List Stmt :=
  [.atom (.mul (.n W) (.n (o + v% "kappa_out")) (.n (q + val% «keccak_layer__L0» "t[0]"))),
    .atom (.add (.n (W + 1)) (.n (o + v% "kappa_out")) (.n (q + val% «keccak_layer__L0» "t[1]"))),
    .atom (.mul (.n (W + 2)) (.n (W + 1)) (.n (q + val% «keccak_layer__L0» "t[2]"))),
    .atom (.add (.n (W + 3)) (.n W) (.n (W + 2))),
    .atom (.mul (.n (W + 4)) (.n wv) (.n (W + 3))),
    .atom (.assertEq (.n (W + 4)) (.n (q + val% «keccak_layer__L0» "local_value")))] ⧺
  [permA (rate3 (q + val% «keccak_layer__L0» "t[0]") z ++ vRun (q + val% «keccak_layer__L0» "round_cap[10]") 4)
      (vRun (W + 5) 12)] ⧺
  challengeT (.n (W + 5)) (.n (W + 6)) (W + 17) ⧺
  [.atom (.mul (.n (W + 20)) (.n (W + 19)) (.n (q + val% «keccak_layer__L0» "t[2]"))),
    .atom (.add (.n (W + 21)) (.n (q + val% «keccak_layer__L0» "t[1]")) (.n (W + 20))),
    .atom (.mul (.n (W + 22)) (.n (W + 19)) (.n (W + 21))),
    .atom (.add (.n (W + 23)) (.n (q + val% «keccak_layer__L0» "t[0]")) (.n (W + 22))),
    .atom (.load (.n (W + 23)) (.n v% "out") 0),
    .atom (.load (.n (o + v% "points")) (.n v% "out") 2),
    .atom (.load (.n (o + v% "local_point")) (.n v% "out") 4),
    .atom (.hint (.alloc (.n (W + 24)) 25))] ⧺
  lanesOutT (W + 19) (laneW q) (W + 24) (W + 25) ⧺
  [.atom (.load (.n (W + 24)) (.n v% "out") 3)] ⧺
  eqfT (.n (o + v% "local_point")) 0 5 32 (sliceB (W + 12)) ⧺
  [.atom (.load (.n (topV (W + 12))) (.n (o + v% "local_point")) 5),
    .atom (.const (.n (topV (W + 12) + 1)) (word 1 0)),
    .atom (.add (.n (topV (W + 12) + 2)) (.n (topV (W + 12) + 1)) (.n (topV (W + 12)))),
    .atom (.hint (.alloc (.n (topV (W + 12) + 3)) 7))] ⧺
  lflipsT (W + 12) ⧺
  [.atom (.load (.n (topV (W + 12) + 3)) (.n v% "out") 5),
    addrT (topV (W + 12) + 305) (vRun (W + 5) 12),
    .atom (.copy (.n (topV (W + 12) + 306)) (.n (topV (W + 12) + 305))),
    .atom (.const (.n (topV (W + 12) + 307)) (word 68719476736 0)),
    .atom (.mul (.n (topV (W + 12) + 308)) (.n (o + v% "last_cursor")) (.n (topV (W + 12) + 307))),
    .atom (.copy (.n (topV (W + 12) + 309)) (.n (topV (W + 12) + 308))),
    .ret [.n (topV (W + 12) + 306), .n (topV (W + 12) + 309)]]

/-! ## The template -/

/-- **`keccak_layer__L{first}`'s body.** -/
def layerT (first : ℕ) : List Stmt :=
  headT first ⧺
    prodT (.n v% "sp@1") (.n v% "cursor@1") (muB first)
      (prodTab first) ⧺
    checkT (accL first) ⧺ sqT first ⧺ pointT (layOff first) ⧺ rmfeBlockT (layOff first + v% "s") ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + v% "s") (layOff first + v% "prod_s~0") ⧺
    packSetupT (layOff first) first ⧺ lastT (layOff first) ⧺ layerLocalT first ⧺
    tReadsT (layOff first) (locOff first) ⧺ eqfT (.n (layOff first + v% "local_point")) 6 5 25
        (locOff first + val% «keccak_layer__L0» "lane_w") ⧺
    weightT first (layOff first) (locOff first) ⧺
    tailT (layOff first) (locOff first) (weightEnd first (locOff first)) (weightVal first (locOff first))
      (zeroV first)

end
end LeanVM.Guest.B1.VerifySub
