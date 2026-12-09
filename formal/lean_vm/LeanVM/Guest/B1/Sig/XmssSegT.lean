/-
  LeanVM.Guest.B1.Sig.XmssSegT

  `verify_lean_xmss` (`lean_ethereum.py`), inline in `main`'s raw-leanXMSS loop
  `main_loop2`, as a template: statements `pp ..< s5#0` of `main_loop2`'s body, with the values numbered
  as the renumbered expansion numbers them.
-/

module

public import LeanVM.Guest.B1.Sig.XmssT
public import LeanVM.Guest.B1.Sig.XmssWindows
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Sig.WotsT

/-!
# The leanXMSS check in `main_loop2`, as a template

`main_loop2`'s parameters are the counter, `n`, `lx_slots`, `cover` and `lx_table`; its body checks
the raw index and its cover word (statements `0` to `8`, the claim's pointer `sSigner`), then the
leanXMSS check (`xSeg`, statements `pp ..< s5#0`), then steps the counter and calls itself
(statements `s5#0` to `ret`).

* `sPrologue`: `pp`, the index's shifts (`sHis`) and windows (`sWin`) hinted, the powers `g^s`
  (`sPower`, `s < 13`);
* `sWots`: the chain step, its chain index the zero cell (chain `0`) or a constant of its own;
* `sGroupsT`, `sCodewordT`: the `16` hints, their range checks, the hoisted `2^63` and the `16`
  dispatches back to back, each over the `4^4` arms of `groupArmsT`;
* `lxLevelT`, `lxArmT`, `lxWindowT`: a window of the path, arm `k`'s eight levels (`at`, the hinted
  sibling, the `KECCAK` in the order of `k`'s bit) and its pin `his[w] = his[w + 1] · g^8 + k`
  (`his[3] = k` at the top); `lxWindowsT`: windows back to back;
* `sDigest`, `xBody`, `xSeg`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Parameters

@[expose] public section

/-! ## Values -/

/-- The padding run of the check, set by the message digest. -/
def sLxPad : Nat := val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6"

/-- Where the check ends: the signer's load (`xPath_snd`). -/
abbrev xEnd : Nat := val% «main_loop2» "s3.i3:verify_lean_xmss.s26#0"
/-- The root the path reaches (`xPath_snd`). -/
abbrev xRoot : Nat := val% «main_loop2» "out[0]@4"
/-- The claim's pointer, `lx_table · idx^4`. -/
def sSigner : V := .n (val% «main_loop2» "s3#2")
def sLxPP : V := .n (val% «main_loop2» "pp")
/-- `his[w] = leaf_index >> 8w`, hinted. -/
def sHis (w : Nat) : V := .n ((val% «main_loop2» "his[0]") + w)
/-- Window `w` in the exponent, hinted. -/
def sWin (w : Nat) : V := .n ((val% «main_loop2» "windows[0]") + w)
/-- `powers[s] = g^s`. -/
def sPower (s : Nat) : V := .n ((val% «main_loop2» "powers[0]") + s)

/-- The range bound `g^255` of an `8`-bit dispatch, a reduced word. -/
def bound255 : E := word 9223372036854810629 0

/-- The fresh values of a step of chain `i` before its output: the closing lane, after the chain
index unless it is `0`. -/
def sSize (i : Nat) : Nat := if i = 0 then 1 else 2

/-- leanXMSS's chain step: `keccak([P, steps s], [v, i], walks[o:o + 1])` (`walk`,
`lean_ethereum.py`): chain `0`'s index is the zero cell of the padding run, another chain's a
constant at `c`, the hash's own constant after it. -/
def sWots (steps : Nat → V) : WotsT where
  step i s v c o := if i = 0 then k64 sLxPad sLxPP (steps s) v (.n (sLxPad + 1)) c o
    else cst c (word i 0) :: k64 sLxPad sLxPP (steps s) v (.n c) (c + 1) o
  size := sSize
  power := sPower

/-- The prologue (`lean_ethereum.py`). -/
def sPrologue : List Stmt :=
  [loadS sLxPP sSigner 1, hintW "lx_index" (runV (val% «main_loop2» "his[0]") 4),
    hintW "lx_windows" (runV (val% «main_loop2» "windows[0]") 4)] ⧺
    (List.range 13).map (fun s => cst ((val% «main_loop2» "powers[0]") + s) (word (2 ^ s) 0))

/-! ## The codeword -/

/-- Groups `p ..< p + m`, back to back, their digit words from `dg`, after the running product
and encoding, group `p`'s `4^4` arms laid out from `vb + 6` (`vb` its base in `slotsT`'s sense): the
statements, the next base, the chains' tips, the product and the encoding. -/
def sGroupsT (W : WotsT) (dg : Nat) : Nat → Nat → V → V → Nat → List Stmt × Nat × List V × V × V
  | 0, _, prod, enc, vb => ([], vb, [], prod, enc)
  | m + 1, p, prod, enc, vb =>
      let a := groupArmsT W (4 * p) 4 (p == 0) prod enc vb
      let rest := sGroupsT W dg m (p + 1) (prodT W (4 * p) (p == 0) 4 vb) (encT W (4 * p) (p == 0) 4 vb)
        (a.2 - 6)
      (.match_ (.n (dg + p)) a.1 :: rest.1, rest.2.1,
        (List.range 4).map (fun r => V.n (slotsT W (4 * p) (p == 0) vb r 2)) ++ rest.2.2.1,
        rest.2.2.2.1, rest.2.2.2.2)

/-- The range checks of the `16` digit words from `dg`. -/
def sDigitChecks (dg : Nat) : List Stmt :=
  (List.range 16).flatMap fun p => rangeS (.n (dg + p)) bound255 (dg + 16 + 4 * p)

/-- The codeword of `64` chains, its digit words from `dg` (`lean_ethereum.py`): the
hint, the range checks, the hoisted `2^63`, the `16` dispatches, the digits stored where the
digest's first cell `d0` is and the target sum `g^T` asserted. The statements, the next base and
the chains' tips. -/
def sCodewordT (W : WotsT) (target : E) (d0 : V) (dg : Nat) : List Stmt × Nat × List V :=
  let gs := sGroupsT W dg 16 0 (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "xi")) (dg + 75)
  let c := gs.2.1 + 6
  ([hintW "lx_digits" (runV dg 16)] ++ sDigitChecks dg ++ [cst (dg + 80) closeLane] ++ gs.1 ++
    [copyS d0 gs.2.2.2.2, cst c target, .atom (.assertEq gs.2.2.2.1 (.n c))], c + 1, gs.2.2.1)

/-! ## The path, a window at a time -/

/-- Level `r` of window `w` in arm `k` from base `b`, from the node `cur` (`lx_levels`,
`lean_ethereum.py`): the address (`his[w + 1] · g^(7 - r)` plus the constant, `his[w + 1]`
plus it at `r = 7`, the constant alone in the top window), the hinted sibling and the `KECCAK` of
the pair in the order of `k`'s bit `r`. The last level writes `out`, numbered in arm `0`
(`outO = none`). The statements, the next base and the parent. -/
def lxLevelT (w k r : Nat) (cur : V) (outO : Option Nat) (b : Nat) : List Stmt × Nat × V :=
  let c := word (lxNodeConst w r + k / 2 ^ (r + 1)) 0
  let ord := fun (sib : V) => if k / 2 ^ r % 2 = 0 then (cur, sib) else (sib, cur)
  if w + 1 = 4 then
    let o := if r + 1 = 8 then outO.getD (b + 3) else b + 3
    let nb := if r + 1 = 8 ∧ outO.isSome then b + 3 else b + 4
    ([hintW "lx_path" [.n b], cst (b + 1) c] ++
      k64 sLxPad sLxPP (.n (b + 1)) (ord (.n b)).1 (ord (.n b)).2 (b + 2) o, nb, .n o)
  else if r + 1 = 8 then
    let o := outO.getD (b + 4)
    let nb := if outO.isSome then b + 4 else b + 5
    ([cst b c, addS (.n (b + 1)) (sHis (w + 1)) (.n b), hintW "lx_path" [.n (b + 2)]] ++
      k64 sLxPad sLxPP (.n (b + 1)) (ord (.n (b + 2))).1 (ord (.n (b + 2))).2 (b + 3) o, nb, .n o)
  else
    ([mulS (.n b) (sHis (w + 1)) (sPower (7 - r)), cst (b + 1) c, addS (.n (b + 2)) (.n b) (.n (b + 1)),
      hintW "lx_path" [.n (b + 3)]] ++
      k64 sLxPad sLxPP (.n (b + 2)) (ord (.n (b + 3))).1 (ord (.n (b + 3))).2 (b + 4) (b + 5),
      b + 6, .n (b + 5))

/-- Levels `r ..< r + m` of window `w` in arm `k`. -/
def lxLevelsT (w k : Nat) (outO : Option Nat) : Nat → Nat → V → Nat → List Stmt × Nat × V
  | 0, _, cur, b => ([], b, cur)
  | m + 1, r, cur, b =>
      let l := lxLevelT w k r cur outO b
      let rest := lxLevelsT w k outO m (r + 1) l.2.2 l.2.1
      (l.1 ++ rest.1, rest.2.1, rest.2.2)

/-- Arm `k` of window `w` from base `b` (`lx_window`, `lx_top_window`): the eight levels, then the
pin `his[w] = his[w + 1] · g^8 + k` (`k` alone at the top). -/
def lxArmT (w k : Nat) (cur : V) (outO : Option Nat) (b : Nat) : List Stmt × Nat :=
  let lv := lxLevelsT w k outO 8 0 cur b
  if w + 1 = 4 then (lv.1 ++ [cst ((val% «main_loop2» "his[0]") + w) (word k 0)], lv.2.1)
  else if k = 0 then (lv.1 ++ [mulS (sHis w) (sHis (w + 1)) (sPower 8)], lv.2.1)
  else (lv.1 ++ [mulS (.n lv.2.1) (sHis (w + 1)) (sPower 8), cst (lv.2.1 + 1) (word k 0),
    addS (sHis w) (.n lv.2.1) (.n (lv.2.1 + 1))], lv.2.1 + 2)

/-- Arms `k ..< k + m` of window `w`, `out` at `o` once arm `0` has numbered it. -/
def lxArmsT (w : Nat) (cur : V) (o : Nat) : Nat → Nat → Nat → List (List Stmt) × Nat
  | 0, _, b => ([], b)
  | m + 1, k, b =>
      let a := lxArmT w k cur (if k = 0 then none else some o) b
      let rest := lxArmsT w cur o m (k + 1) a.2
      (a.1 :: rest.1, rest.2)

/-- Where arm `0` of window `w` from base `b` numbers `out`. -/
def lxOut0 (w b : Nat) : Nat := if w + 1 = 4 then b + 31 else b + 46

/-- Window `w` from base `b`, from the node `cur` (`lean_ethereum.py`): the range check,
the hoisted `2^63` and the dispatch over `256` arms. The statements, the next base and `out`. -/
def lxWindowT (w : Nat) (cur : V) (b : Nat) : List Stmt × Nat × Nat :=
  let arms := lxArmsT w cur (lxOut0 w (b + 5)) 256 0 (b + 5)
  (rangeS (sWin w) bound255 b ++ [cst (b + 4) closeLane, .match_ (sWin w) arms.1], arms.2,
    lxOut0 w (b + 5))

/-- Windows `w ..< w + m` of the path, back to back from base `b`, from the node `cur`: the
statements, the next base and the last `out` (`cur` for no window). -/
def lxWindowsT : Nat → Nat → V → Nat → List Stmt × Nat × V
  | 0, _, cur, b => ([], b, cur)
  | m + 1, w, cur, b =>
      let win := lxWindowT w cur b
      let rest := lxWindowsT m (w + 1) (.n win.2.2) win.2.1
      (win.1 ++ rest.1, rest.2.1, rest.2.2)

/-- Window `w + j`'s base and node, the windows from `w` at base `b` on the node `cur`: the end and
the `out` of the window before. -/
def lxWinIn : Nat → Nat → V → Nat → Nat × V
  | 0, _, cur, b => (b, cur)
  | j + 1, w, cur, b => lxWinIn j (w + 1) (.n (lxWindowT w cur b).2.2) (lxWindowT w cur b).2.1

/-! ## The check -/

/-- The message digest from base `b`: `D = Th(P, A_msg, M | ρ)`, 80 bytes, one block; it sets the
padding run at `b + 10`. -/
def sDigest (b : Nat) : List Stmt :=
  [hintW "randomizer" [.n b], cst (b + 1) (word (tw 12) 0), addS (.n (b + 2)) (sHis 0) (.n (b + 1)),
    loadS (.n (b + 3)) sSigner 2, loadS (.n (b + 4)) sSigner 3, copyS (.n (b + 5)) (.n b),
    cst (b + 6) (word 1 0), cst (b + 7) (word 0 0), cst (b + 8) (word 0 0),
    cst (b + 9) (word (2 ^ 63) 0)] ⧺
  (List.range 5).map (fun k => cst (b + 10 + k) (word (if k = 0 then 1 else 0) 0)) ⧺
  [kecS [sLxPP, .n (b + 2), .n (b + 3), .n (b + 4), .n (b + 5), .n (b + 6), .n (b + 7), .n (b + 8),
    .n (b + 9), .n (b + 11), .n (b + 12), .n (b + 13), .n (b + 14)] (runV (b + 15) 1) false false]

/-- Where the step addresses start, the check from base `b`. -/
def sA (b : Nat) : Nat := b + 16
/-- The digest's first cell. -/
def sD0 (b : Nat) : V := .n (b + 15)
/-- The randomizer. -/
def sRho (b : Nat) : V := .n b
def sW (b : Nat) : WotsT := sWots fun s => .n (sA b + 2 * s + 1)
def sCw (b : Nat) : List Stmt × Nat × List V := sCodewordT (sW b) xTarget (sD0 b) (sA b + 6)
/-- The leaf's address: its constant, then the cell. -/
def sLeafAddr (b : Nat) : List Stmt :=
  [cst (sCw b).2.1 (word (tw 2) 0), addS (.n ((sCw b).2.1 + 1)) (sHis 0) (.n (sCw b).2.1)]
def sLeafCells (b : Nat) : List V := sLxPP :: V.n ((sCw b).2.1 + 1) :: (sCw b).2.2
def sLeafK (b : Nat) : List Stmt × Nat × Nat :=
  kMsg sLxPad ((sLeafCells b).map KC.cell) 1056 false none ((sCw b).2.1 + 2)
/-- The path: its four windows on the leaf. -/
def xPath (b : Nat) : List Stmt × Nat × V := lxWindowsT 4 0 (.n (sLeafK b).2.2) (sLeafK b).2.1
/-- Window `w`'s base and node, after the leaf. -/
def sWinIn (b w : Nat) : Nat × V := lxWinIn w 0 (.n (sLeafK b).2.2) (sLeafK b).2.1

/-- The check from base `b`, after the prologue: its message digest, its step addresses, its
codeword, its one-time leaf and its path, which ends at `(xPath b).2.1` with the root at
`(xPath b).2.2`. -/
def xBody (b : Nat) : List Stmt :=
  sDigest b ++ xStepAddrs (sHis 0) (sA b) ++ (sCw b).1 ++ sLeafAddr b ++ (sLeafK b).1 ++ (xPath b).1

/-- **The leanXMSS check in `main_loop2`** (statements `pp ..< s5#0` of its body). -/
def xSeg : List Stmt :=
  let p := xPath (val% «main_loop2» "rho")
  sPrologue ⧺ xBody (val% «main_loop2» "rho") ⧺
    [loadS (.n p.2.1) sSigner 0, .atom (.assertEq p.2.2 (.n p.2.1))]

/-- `main_loop2`'s statements before the check (`lean_ethereum.py`): the raw index, its
range
check, the cover word, the claim's pointer `lx_table · idx^4`. -/
def l2Pre : List Stmt :=
  [hintW "raw_index" [.n (val% «main_loop2» "idx")], cst (val% «main_loop2» "s1#0") (word 9223372036854775821 0), mulS (.n (val% «main_loop2» "s1#1")) (.n (val% «main_loop2» "lx_slots_g")) (.n (val% «main_loop2» "s1#0")),
    .atom (.rangeCheck (.n (val% «main_loop2» "idx")) (.n (val% «main_loop2» "s1#2")) (.n (val% «main_loop2» "s1#3")) (.n (val% «main_loop2» "s1#4")) (.n (val% «main_loop2» "s1#1"))), mulS (.n (val% «main_loop2» "s2#0")) (.n (val% «main_loop2» "cover")) (.n (val% «main_loop2» "idx")),
    loadS (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "s2#0")) 0, mulS (.n (val% «main_loop2» "s3#0")) (.n (val% «main_loop2» "idx")) (.n (val% «main_loop2» "idx")), mulS (.n (val% «main_loop2» "s3#1")) (.n (val% «main_loop2» "s3#0")) (.n (val% «main_loop2» "s3#0")),
    mulS (.n (val% «main_loop2» "s3#2")) (.n (val% «main_loop2» "lx_table")) (.n (val% «main_loop2» "s3#1"))]

/-- `main_loop2`'s statements after the check: the next counter and the self-call. -/
def l2Post : List Stmt :=
  [cst (xEnd + 1) (word 2 0), mulS (.n (xEnd + 2)) (.n (val% «main_loop2» "xi")) (.n (xEnd + 1)),
    addS (.n (xEnd + 3)) (.n (xEnd + 2)) (.n (val% «main_loop2» "bound")), cst (xEnd + 4) (word 2 0),
    mulS (.n (xEnd + 5)) (.n (val% «main_loop2» "xi")) (.n (xEnd + 4)),
    .callIf (.n (xEnd + 3)) fn_idx% «main_loop2» (.n (xEnd + 5) :: (List.range 4).map fun j => V.n (j + (val% «main_loop2» "bound"))),
        .ret []]

end
end LeanVM.Guest.B1.Sig
