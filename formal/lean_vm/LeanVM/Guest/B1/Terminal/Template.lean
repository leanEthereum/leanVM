/-
  LeanVM.Guest.B1.Terminal.Template

  `check_opening_terminal`'s body as a template: its head, the committed columns' selectors, one block
  per claim the opening batches, and the tail.
-/

module

public import LeanVM.Guest.B1.Terminal.InterfaceP
public import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Bridge.AlignDefs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«check_opening_terminal»
import LeanVM.Guest.StmtsAppend

/-!
# `check_opening_terminal`, as a template

The guest unrolls the selectors' loop and the claims' loop at compile
time on its tables `COL_KAPPA_SRC`, `COL_KAPPA_ADJ` (`Tables.colKappaSrc`, `Tables.colKappaAdj`),
`CLAIM_POINT_BUF`, `CLAIM_COMMITTED_COL`, `CLAIM_KAPPA_SRC`, `CLAIM_KAPPA_ADJ` and
`CLAIM_QKECCAK_SLOT_BITS`; here they are `termKind`, `termCol`, `claimKappaSrc`, `claimKappaAdj` and
the slot `termSlot j`, read from the source's arrays (`Data.arr_*`). A claim's kind is its point's
buffer: `0` the bus point at `zeta`, `1` the table point at `chi`, `2` the public input's
`(rm, 0, …, 0)`, `3` a `q_keccak` lane (the table point and its slot's bits), `4` a `KECCAK` output
lane, which the opening skips.

Every claim's source and adjustment are its column's, so the guest emits no length check
, nor `q_keccak`'s; a low length `kb[s]·g^a` is `kb[s]` itself at `a = 0`
(`kapT`). The running power of `λ` starts at `lam_cl` itself and is multiplied by it after each kept
claim; the tail adds the ring switch's and the outputs' claims, at `q_keccak`'s selector, then the
out-of-domain claim's chain seeded with the next power.

`termT` is the body (`termFound`, by kernel evaluation in `Terminal/Body`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1

@[expose] public section

-- The claims' arrays are read by `Bridge.getR` (`getD`, by `Bridge.getR_eq`): the kernel's walk to
-- entry `j + 1` continues its cached walk to entry `j`.

/-- The kind of claim `j`'s low point (`CLAIM_POINT_BUF`): `0` the bus point, `1` the table point,
`2` the public input's, `3` a `q_keccak` lane, `4` a `KECCAK` output lane. -/
def termKind (j : ℕ) : ℕ := (Bridge.getR Data.arr_CLAIM_POINT_BUF j (0, 0)).1

/-- Claim `j`'s committed column (`CLAIM_COMMITTED_COL`). -/
def termCol (j : ℕ) : ℕ := (Bridge.getR Data.arr_CLAIM_COMMITTED_COL j (0, 0)).1

/-- Claim `j`'s low length's `kappa_base` source (`CLAIM_KAPPA_SRC`). -/
def claimKappaSrc (j : ℕ) : ℕ := (Bridge.getR Data.arr_CLAIM_KAPPA_SRC j (0, 0)).1

/-- Claim `j`'s low length's adjustment (`CLAIM_KAPPA_ADJ`). -/
def claimKappaAdj (j : ℕ) : ℕ := (Bridge.getR Data.arr_CLAIM_KAPPA_ADJ j (0, 0)).1

/-- Bit `k` of claim `j`'s `q_keccak` slot (`CLAIM_QKECCAK_SLOT_BITS[6·j + k]`). -/
def slotBit (j k : ℕ) : Bool := (Bridge.getR Data.arr_CLAIM_QKECCAK_SLOT_BITS (6 * j + k) (0, 0)).1 == 1

/-- The `q_keccak` slot of claim `j` of kind `3`. -/
def termSlot (j : ℕ) : ℕ := ((List.range 6).map fun k ↦ if slotBit j k then 2 ^ k else 0).sum

/-- The selectors' specializations, `column_selector__L{κ}`, `κ < 31`. -/
def colSelNames : List FnId := (List.range 31).map (Tables.lName columnSelectorS)

/-- The value holding `kappa_base[i]`, read in the head. -/
abbrev kbV (i : ℕ) : ℕ := 35 + i

/-- `kb[src]·g^adj` from value `r`: the statements, the value holding it and the next value; at
`adj = 0` the compiler uses `kb[src]` itself. -/
def kapT (src adj r : ℕ) : List Stmt × ℕ × ℕ :=
  if adj = 0 then ([], kbV src, r) else
    ([.atom (.const (.n r) (word (2 ^ adj) 0)), .atom (.mul (.n (r + 1)) (.n (kbV src)) (.n r))],
      r + 1, r + 2)

/-- The first value of committed column `c`'s selector block. -/
def selStart (c : ℕ) : ℕ := 44 + 4 * c + (if 3 < c then 2 else 0) + (if 4 < c then 2 else 0)

/-- Committed column `c`'s `g^κ`, from its block's second value. -/
def selKap (c : ℕ) : List Stmt × ℕ × ℕ :=
  kapT (Tables.colKappaSrc c) (Tables.colKappaAdj c) (selStart c + 1)

/-- The value of committed column `c`'s selector. -/
def selV (c : ℕ) : ℕ := (selKap c).2.2 + 2

/-- The head: the chains at `zeta` (`20`) and `chi` (`22`), the slot points (`24`,
`25`), the public input's chain (`26`, its loop `check_opening_terminal_loop0`) and its value
(`34`), the base
`kappa_base` (`35 .. 42`), the selector tables (`43`). -/
def termHeadT : List Stmt :=
  [.atom (.hint (.alloc (.n (val% «check_opening_terminal» "zeta_eq_chain")) 35)), .atom (.const (.n (val% «check_opening_terminal» "s1#0")) (word 1 0)),
    .call fn_idx% «eq_prefix_chain» [.n (val% «check_opening_terminal» "zeta_eq_chain"), .n (val% «check_opening_terminal» "s1#0"), .n (val% «check_opening_terminal» "zeta"), .n (val% «check_opening_terminal» "point1"), .n (val% «check_opening_terminal» "g_bus_mu")] [],
    .atom (.hint (.alloc (.n (val% «check_opening_terminal» "chi_eq_chain")) 35)), .atom (.const (.n (val% «check_opening_terminal» "s3#0")) (word 1 0)),
    .call fn_idx% «eq_prefix_chain» [.n (val% «check_opening_terminal» "chi_eq_chain"), .n (val% «check_opening_terminal» "s3#0"), .n (val% «check_opening_terminal» "chi"), .n (val% «check_opening_terminal» "point1"), .n (val% «check_opening_terminal» "g_zc_n")] [],
    .atom (.mul (.n (val% «check_opening_terminal» "slot_point")) (.n (val% «check_opening_terminal» "point")) (.n (val% «check_opening_terminal» "tau_keccak_g"))), .atom (.mul (.n (val% «check_opening_terminal» "slot_point1")) (.n (val% «check_opening_terminal» "point1")) (.n (val% «check_opening_terminal» "tau_keccak_g"))),
    .atom (.hint (.alloc (.n (val% «check_opening_terminal» "pi_chain")) 35)), .atom (.const (.n (val% «check_opening_terminal» "s7#0")) (word 1 0)),
    .atom (.load (.n (val% «check_opening_terminal» "s7#0")) (.n (val% «check_opening_terminal» "pi_chain")) 0), .atom (.load (.n (val% «check_opening_terminal» "s8#0")) (.n (val% «check_opening_terminal» "point1")) 0),
    .atom (.add (.n (val% «check_opening_terminal» "s8#1")) (.n (val% «check_opening_terminal» "rm")) (.n (val% «check_opening_terminal» "s8#0"))), .atom (.load (.n (val% «check_opening_terminal» "s8#1")) (.n (val% «check_opening_terminal» "pi_chain")) 1),
    .atom (.const (.n (val% «check_opening_terminal» "s9#0")) (word 2 0)), .atom (.add (.n (val% «check_opening_terminal» "s9#1")) (.n (val% «check_opening_terminal» "s9#0")) (.n (val% «check_opening_terminal» "g_log_mem"))),
    .atom (.const (.n (val% «check_opening_terminal» "s9#2")) (word 2 0)),
    .callIf (.n (val% «check_opening_terminal» "s9#1")) fn_idx% «check_opening_terminal_loop0» [.n (val% «check_opening_terminal» "s9#2"), .n (val% «check_opening_terminal» "g_log_mem"), .n (val% «check_opening_terminal» "pi_chain"), .n (val% «check_opening_terminal» "point1")],
    .atom (.mul (.n (val% «check_opening_terminal» "pi_eq~0")) (.n (val% «check_opening_terminal» "pi_chain")) (.n (val% «check_opening_terminal» "g_log_mem"))), .atom (.load (.n (val% «check_opening_terminal» "pi_eq")) (.n (val% «check_opening_terminal» "pi_eq~0")) 0),
    .atom (.load (.n (val% «check_opening_terminal» "kb[0]")) (.n (val% «check_opening_terminal» "kappa_base")) 0), .atom (.load (.n (val% «check_opening_terminal» "kb[1]")) (.n (val% «check_opening_terminal» "kappa_base")) 1),
    .atom (.load (.n (val% «check_opening_terminal» "kb[2]")) (.n (val% «check_opening_terminal» "kappa_base")) 2), .atom (.load (.n (val% «check_opening_terminal» "kb[3]")) (.n (val% «check_opening_terminal» "kappa_base")) 3),
    .atom (.load (.n (val% «check_opening_terminal» "kb[4]")) (.n (val% «check_opening_terminal» "kappa_base")) 4), .atom (.load (.n (val% «check_opening_terminal» "kb[5]")) (.n (val% «check_opening_terminal» "kappa_base")) 5),
    .atom (.load (.n (val% «check_opening_terminal» "kb[6]")) (.n (val% «check_opening_terminal» "kappa_base")) 6), .atom (.load (.n (val% «check_opening_terminal» "kb[7]")) (.n (val% «check_opening_terminal» "kappa_base")) 7),
    .call fn_idx% «selector_tables» [.n (val% «check_opening_terminal» "point"), .n (val% «check_opening_terminal» "point1")] [.n (val% «check_opening_terminal» "sel_eq")]]

/-- Committed column `c`'s selector: its offset, its `g^κ`, `sel_g = g_squares·g^34`
and the dispatch on `κ`. -/
def selBlockT (c : ℕ) : List Stmt :=
  [.atom (.load (.n (selStart c)) (.n (val% «check_opening_terminal» "col_offsets")) c)] ⧺ (selKap c).1 ⧺
    [.atom (.const (.n (selKap c).2.2) (word 17179869184 0)),
      .atom (.mul (.n ((selKap c).2.2 + 1)) (.n (val% «check_opening_terminal» "g_squares")) (.n (selKap c).2.2)),
      .dispatch (.n (selKap c).2.1) colSelNames
        [.n (selStart c), .n (val% «check_opening_terminal» "sel_eq"), .n ((selKap c).2.2 + 1)] [.n (selV c)]]

/-- The selectors, one per committed column. -/
def selsT : List Stmt := (List.range Tables.nCommittedCols).flatMap selBlockT

/-- The claims' first value: past the selectors. -/
abbrev claimsStart : ℕ := 424

/-- A claim on a prefix chain at `ch` (kinds `0`, `1`), its length's `g`-power at `kr`, its
column's selector at `sel`, the running power at `lr`, from value `r`, the sum so far at `acc`. -/
def zrT (ch kr sel lr r acc : ℕ) : List Stmt :=
  [.atom (.mul (.n r) (.n ch) (.n kr)), .atom (.load (.n (r + 1)) (.n r) 0),
    .atom (.mul (.n (r + 2)) (.n lr) (.n (r + 1))),
    .atom (.mul (.n (r + 3)) (.n (r + 2)) (.n sel)),
    .atom (.add (.n (r + 4)) (.n acc) (.n (r + 3))), .atom (.mul (.n (r + 5)) (.n lr) (.n (val% «check_opening_terminal» "lam_cl")))]

/-- Slot bit `k` of `s`'s point: `slot_point` (`24`) at a one, `slot_point1` (`25`) at a zero. -/
def slotPt (s k : ℕ) : ℕ := if s.testBit k then 24 else 25

/-- A `q_keccak` lane's claim (kind `3`) at slot `s`, top bit first. -/
def qT (s kr lr r acc : ℕ) : List Stmt :=
  [.atom (.load (.n r) (.n (slotPt s 5)) 5), .atom (.load (.n (r + 1)) (.n (slotPt s 4)) 4),
    .atom (.mul (.n (r + 2)) (.n r) (.n (r + 1))),
    .atom (.load (.n (r + 3)) (.n (slotPt s 3)) 3),
    .atom (.mul (.n (r + 4)) (.n (r + 2)) (.n (r + 3))),
    .atom (.load (.n (r + 5)) (.n (slotPt s 2)) 2),
    .atom (.mul (.n (r + 6)) (.n (r + 4)) (.n (r + 5))),
    .atom (.load (.n (r + 7)) (.n (slotPt s 1)) 1),
    .atom (.mul (.n (r + 8)) (.n (r + 6)) (.n (r + 7))),
    .atom (.load (.n (r + 9)) (.n (slotPt s 0)) 0),
    .atom (.mul (.n (r + 10)) (.n (r + 8)) (.n (r + 9))),
    .atom (.mul (.n (r + 11)) (.n (val% «check_opening_terminal» "chi_eq_chain")) (.n kr)), .atom (.load (.n (r + 12)) (.n (r + 11)) 0),
    .atom (.mul (.n (r + 13)) (.n (r + 10)) (.n (r + 12))),
    .atom (.mul (.n (r + 14)) (.n lr) (.n (r + 13))),
    .atom (.mul (.n (r + 15)) (.n (r + 14)) (.n (selV 4))),
    .atom (.add (.n (r + 16)) (.n acc) (.n (r + 15))), .atom (.mul (.n (r + 17)) (.n lr) (.n (val% «check_opening_terminal» "lam_cl")))]

/-- A public input's claim (kind `2`). -/
def pT (sel lr r acc : ℕ) : List Stmt :=
  [.atom (.mul (.n r) (.n lr) (.n (val% «check_opening_terminal» "pi_eq"))), .atom (.mul (.n (r + 1)) (.n r) (.n sel)),
    .atom (.add (.n (r + 2)) (.n acc) (.n (r + 1))), .atom (.mul (.n (r + 3)) (.n lr) (.n (val% «check_opening_terminal» "lam_cl")))]

/-- Claim `j`'s low length's `g`-power, from value `r`. -/
def claimKap (j r : ℕ) : List Stmt × ℕ × ℕ := kapT (claimKappaSrc j) (claimKappaAdj j) r

/-- Claim `j`'s block from value `r`, the sum so far at `acc`, the running power at `lr`: the
statements, the next value, the sum's value and the next power's. -/
def claimT (j r acc lr : ℕ) : List Stmt × ℕ × ℕ × ℕ :=
  match termKind j with
  | 0 => ((claimKap j r).1 ++
        zrT 20 (claimKap j r).2.1 (selV (termCol j)) lr (claimKap j r).2.2 acc,
      (claimKap j r).2.2 + 6, (claimKap j r).2.2 + 4, (claimKap j r).2.2 + 5)
  | 1 => ((claimKap j r).1 ++
        zrT 22 (claimKap j r).2.1 (selV (termCol j)) lr (claimKap j r).2.2 acc,
      (claimKap j r).2.2 + 6, (claimKap j r).2.2 + 4, (claimKap j r).2.2 + 5)
  | 2 => (pT (selV (termCol j)) lr r acc, r + 4, r + 2, r + 3)
  | 3 => ((claimKap j r).1 ++ qT (termSlot j) (claimKap j r).2.1 lr (claimKap j r).2.2 acc,
      (claimKap j r).2.2 + 18, (claimKap j r).2.2 + 16, (claimKap j r).2.2 + 17)
  | _ => ([], r, acc, lr)

/-- The claims `js` from value `r`, the sum so far at `acc`, the running power at `lr`: the
statements, the next value, the sum's value and the power's. -/
def claimsT : List ℕ → ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ × ℕ
  | [], r, acc, lr => ([], r, acc, lr)
  | j :: js, r, acc, lr =>
      let b := claimT j r acc lr
      let rest := claimsT js b.2.1 b.2.2.1 b.2.2.2
      (b.1 ++ rest.1, rest.2)

/-- The tail from value `b`, the claims' sum at `acc`, `lam_out` at `lo`: the
outputs' chain, the ring switch's weight, both at `q_keccak`'s selector, the out-of-domain claim's
chain seeded with `lam_out·lam_cl`, the terminal check. -/
def termTailT (b acc lo : ℕ) : List Stmt :=
  [.atom (.hint (.alloc (.n b) 41)), .atom (.const (.n (b + 1)) (word 1 0)),
    .atom (.const (.n (b + 2)) (word 64 0)), .atom (.mul (.n (b + 3)) (.n (val% «check_opening_terminal» "tau_keccak_g")) (.n (b + 2))),
    .call fn_idx% «eq_prefix_chain» [.n b, .n (b + 1), .n (val% «check_opening_terminal» "z_vals"), .n (val% «check_opening_terminal» "point1"), .n (b + 3)] [],
    .atom (.const (.n (b + 4)) (word 549755813888 0)),
    .atom (.mul (.n (b + 5)) (.n (val% «check_opening_terminal» "z_vals")) (.n (b + 4))),
    .atom (.const (.n (b + 6)) (word 64 0)), .atom (.mul (.n (b + 7)) (.n (val% «check_opening_terminal» "tau_keccak_g")) (.n (b + 6))),
    .call fn_idx% «ring_switch_weight» [.n (b + 5), .n (val% «check_opening_terminal» "point1"), .n (val% «check_opening_terminal» "c_table"), .n (b + 7)] [.n (b + 8)],
    .atom (.mul (.n (b + 9)) (.n b) (.n (val% «check_opening_terminal» "tau_keccak_g"))), .atom (.load (.n (b + 10)) (.n (b + 9)) 6),
    .atom (.mul (.n (b + 11)) (.n lo) (.n (b + 10))),
    .atom (.add (.n (b + 12)) (.n (b + 8)) (.n (b + 11))),
    .atom (.mul (.n (b + 13)) (.n (b + 12)) (.n (selV 4))),
    .atom (.add (.n (b + 14)) (.n acc) (.n (b + 13))),
    .atom (.hint (.alloc (.n (b + 15)) 31)), .atom (.mul (.n (b + 16)) (.n lo) (.n (val% «check_opening_terminal» "lam_cl"))),
    .call fn_idx% «eq_prefix_chain» [.n (b + 15), .n (b + 16), .n (val% «check_opening_terminal» "ood_z"), .n (val% «check_opening_terminal» "point1"), .n (val% «check_opening_terminal» "gmv")] [],
    .atom (.mul (.n (b + 17)) (.n (b + 15)) (.n (val% «check_opening_terminal» "gmv"))), .atom (.load (.n (b + 18)) (.n (b + 17)) 0),
    .atom (.add (.n (b + 19)) (.n (b + 14)) (.n (b + 18))),
    .atom (.mul (.n (b + 20)) (.n (b + 19)) (.n (val% «check_opening_terminal» "yr_at_tail"))), .atom (.assertEq (.n (b + 20)) (.n (val% «check_opening_terminal» "sumcheck_target"))),
    .ret []]

/-- The claims' blocks, from the first claim value, the sum at `inner_total` (`15`) and the power
at `lam_cl` (`9`). -/
def termClaims : List Stmt × ℕ × ℕ × ℕ := claimsT (List.range Tables.nClaims) claimsStart 15 9

/-- **`check_opening_terminal`'s body.** -/
def termT : List Stmt :=
  termHeadT ⧺ selsT ⧺ termClaims.1 ⧺
    termTailT termClaims.2.1 termClaims.2.2.1 termClaims.2.2.2

end
end LeanVM.Guest.B1.VerifySub
