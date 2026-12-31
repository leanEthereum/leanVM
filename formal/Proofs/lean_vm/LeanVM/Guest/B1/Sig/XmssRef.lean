/-
  LeanVM.Guest.B1.Sig.XmssRef

  `verify_lean_xmss`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`, from its source

`xmssRef` is `verify_lean_xmss(signer)` of `LeanVM/Guest/Program/LeanXmss.lean`, inline in
`main_loop3`, with its `inline_fn` helpers (`claim_cells`, `range_row`, `lx_group`, `wots_chain`,
`stream_hash`, `lx_window`, `lx_top_window`, `lx_levels`, `th_node`) expanded, as commands on named
words (`LeanVM.Guest.Ref.Lang`). A hint is a name. A word the guest computes into a fresh cell (the
index's bytes, the hashes' words `0` and `1`, the cells `dg[1]` to `dg[7]`, the root, a key block's
XORed words, a node's address word) is a term, as the compiler's definitions are invisible to the
link; a store into a cell already written (the digest, a pinned `q`, `his[w]` in its window's arm, a
group's product and encoding in every arm) is a `Cmd.eq`, a store into memory (the claim's cells at
`signer`) a `Cmd.load`. Each `keccak_row` is one `Cmd.keccak`; the path's last writes the root, a
term. Terms follow the compiled operand order.

The commands are not trusted: the link (`B1/Sig/XmssLinks*.lean`) ties `main_loop3`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

/-! ## Constants -/

/-- `GEN ** s`, `s < 64`, as a word: `x^s`. -/
abbrev xPow (s : ℕ) : Tm XName := kn (2 ^ s)

/-- `g^160` (`GEN ** LX_TARGET_SUM`), the codeword's digit sum in the exponent. -/
def xTargetW : E := ofK (addressOfIndex (guest_const% LX_TARGET_SUM))

/-- The range checks' bound `g^255`, as a word. -/
def xBound : E := ofK (addressOfIndex 255)

/-! ## The terms -/

/-- `h[i]`, `rnd[j]`, `his[w]`, `stream[k]`. -/
abbrev xh (i : ℕ) : Tm XName := .v (.h i)
abbrev xRnd (j : ℕ) : Tm XName := .v (.rnd j)
abbrev xHis (w : ℕ) : Tm XName := .v (.his w)
abbrev xSt (k : ℕ) : Tm XName := .v (.st k)

/-- The index's byte `b_k = his[k] + x^8 his[k + 1]`, `b_3 = his[3]`. -/
def xB (k : ℕ) : Tm XName :=
  if k = 3 then xHis 3 else .add (xHis k) (.mul (xPow 8) (xHis (k + 1)))

/-- `kp = b1 + GEN ** 8 * b0`: the key pair's last two bytes, the compiler's `b0 * x^8` (a
variable's product with a constant puts the variable first, but for the constants the index's bytes
are written with). -/
def xKp : Tm XName := .add (xB 1) (.mul (xB 0) (xPow 8))

/-- The digest input's last cell's high limb: the index's bytes and the padding's first byte. The
compiler writes `GEN ** 24 * b0` as `(b0 * x^8) * x^16`, the `b0 * x^8` of `kp`. -/
def xTail : Tm XName :=
  .add (.add (.add (.add (xB 3) (.mul (xB 2) (xPow 8))) (.mul (xB 1) (xPow 16)))
    (.mul (.mul (xB 0) (xPow 8)) (xPow 16))) (xPow 32)

/-- The chain steps' word `1`, `tc`: `P`'s last four bytes, the type `CHAIN` and the key pair, its last
two bytes the top limb. `GEN ** 56 * b2` is `(b2 * x^8) * x^48`, the `b2 * x^8` of `tail`. -/
def xTc : Tm XName :=
  .add (.add (xh 4)
    (.mul yT (.add (.mul (xB 3) (xPow 48)) (.mul (.mul (xB 2) (xPow 8)) (xPow 48))))) (.mul y2T xKp)

/-- The one-time key's word `1`, `tpk`: type `WOTS_PK`. -/
def xTpk : Tm XName := .add xTc (cn (guest_const% LX_LEAF_TYPE))

/-- The nodes' word `1`, `tt`: type `TREE`, key pair `0`. -/
def xTt : Tm XName := .add (xh 4) (cn (guest_const% LX_NODE_TYPE))

/-- `claim_cells`'s return: the hashes' word `0`, `P[0..16]`. -/
def xC0 : Tm XName :=
  .add (.add (xh 0) (.mul (xPow 32) (xh 1))) (.mul yT (.add (xh 2) (.mul (xPow 32) (xh 3))))

/-- `q`, `P[12..20]`. -/
def xQ : Tm XName := .add (xh 3) (.mul (xPow 32) (xh 4))

/-- `root_low`, the root's first sixteen bytes. -/
def xRootLow : Tm XName := .add (xh 6) (.mul yT (xh 7))

/-- `root[0]`, the root as one word. -/
def xRoot : Tm XName := .add xRootLow (.mul y2T (xh 5))

/-- The digest input's cells written by `claim_cells`. -/
def xDg1 : Tm XName :=
  .add (.add (xRnd 1) (.mul (xPow 32) (xh 0))) (.mul yT (.add (xh 1) (.mul (xPow 32) (xh 2))))
def xDg2 : Tm XName := .add xQ (.mul yT (xh 6))
def xDg3 : Tm XName := .add (xh 7) (.mul yT (.add (xh 5) (cn (guest_const% LX_FRAME0))))
def xDg5 : Tm XName := .add (xh 8) (.mul yT (xh 9))
def xDg6 : Tm XName := .add (xh 10) (.mul yT (xh 11))
def xDg7 : Tm XName := .add (xh 12) (.mul yT xTail)

/-! ## The prologue -/

/-- The claim's hint and `R`'s last four bytes, in `K`. -/
def xInK : List (Cmd XName) :=
  unroll 0 6 (fun k => [.inK (xh (2 * k)) (xh (2 * k + 1))]) ++ [.inK (xh 12) (xRnd 1)]

/-- The `range_row`: `P`'s five words and `R`'s last four bytes below `2^32`. -/
def xRange : Cmd XName := rangeRow [xh 0, xh 1, xh 2, xh 3, xh 4, xRnd 1] (.v .spare)

/-- The claim's five cells written at `signer` (`claim_cells`). -/
def xClaim : List (Cmd XName) :=
  [.load xRootLow (.v .signer) 0,
    .load (.add (.add xDg1 (xRnd 1)) (xh 5)) (.v .signer) 1,
    .load (.add xQ (.mul yT (xh 8))) (.v .signer) 2,
    .load (.add (xh 9) (.mul yT (xh 10))) (.v .signer) 3,
    .load (.add (xh 11) (.mul yT (xh 12))) (.v .signer) 4]

/-- The digest's row: `R[0..16]`, `dg[1..8]`, a fresh even row, its value into `digest`. -/
def xDigCmd : Cmd XName :=
  .keccak ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] ++
      zeroRun) [.v .dig] ⟨.even, .value⟩

/-- `assert log groups[g] < 256`. -/
def xGroupRange (g : ℕ) : Cmd XName :=
  .range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)

/-! ## The codeword -/

/-- Chain `i`'s value after `u` steps in arm `v`: its hinted start at `u = 0`. -/
def xCv (i v u : ℕ) : Tm XName := if u = 0 then .v (.start i) else .v (.cv i v u)

/-- Chain `i` in arm `v` of its group, from its digit `d` (`wots_chain`, three steps). -/
def xChain (i v d : ℕ) : List (Cmd XName) := wotsChain xC0 xTc (xCv i v) xSt i d 3

/-- The digit sum of a byte's four base-4 digits (`DIGIT_SUMS`). -/
def digSum (v : ℕ) : ℕ := v % 4 + v / 4 % 4 + v / 16 % 4 + v / 64 % 4

/-- The encoding's constant for byte `v` of group `g`: `v` at byte `g` of the digest's word. -/
def encConst (g v : ℕ) : ℕ := v * 2 ^ (8 * g)

/-- The encoding after group `g` at the byte `v`: the first group's is its constant. -/
def encTerm (g v : ℕ) : Tm XName :=
  if g = 0 then cn (encConst g v)
  else if v = 0 then .v (.encd (g - 1))
  else .add (.v (.encd (g - 1))) (cn (encConst g v))

/-- The product after group `g` at the byte `v`: the first group's is `powers[s]` alone. -/
def prodTerm (g v : ℕ) : Tm XName :=
  if g = 0 then xPow (digSum v) else .mul (.v (.prod (g - 1))) (xPow (digSum v))

/-- Arm `v` of group `g` (`lx_group`): the four chains of byte `v`'s digits, most significant
first, then the product and the encoding. -/
def lxGroup (g v : ℕ) : List (Cmd XName) :=
  unroll 0 4 (fun j => xChain (4 * g + j) v (v / 4 ^ (3 - j) % 4)) ++
    [.eq (.v (.prod g)) (prodTerm g v), .eq (.v (.encd g)) (encTerm g v)]

/-- The groups' dispatches, then the digest and the digit sum pinned. -/
def xGroups : List (Cmd XName) :=
  unroll 0 20 (fun g => [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) ++
  [.eq (.v .dig) (.v (.encd 19)), .eq (.v (.prod 19)) (.const xTargetW)]

/-! ## The one-time key -/

/-- **The one-time key's blocks** (`stream_hash`) over the eighty chain ends: the leaf, `cur[0]`. -/
def xKey : List (Cmd XName) :=
  streamHash xC0 xTpk xSt (fun j => .v (.state j)) (.v (.cur 0)) (guest_const% V_CHAINS)

/-! ## The path -/

/-- Node `z = 8 w + s`'s address word in arm `b` of window `w`: the arm's constants (`z` and `b`'s
bits from `s`, one constant: `adrs_words`), plus the `q` cells of the windows above. -/
def xNodeAddr (w b s : ℕ) : Tm XName :=
  (List.range' (w + 1) (4 - (w + 1))).foldl
    (fun a u => .add a (.v (.q (4 * u * (u - 1) + (8 * w + s) - 1))))
    (cn (adrsW (8 * w + s) (b / 2 ^ s)))

/-- Node `z` of the path: `cur[z]`, or the claim's root at `z = 32`. -/
def xNode (z : ℕ) : Tm XName := if z = 32 then xRoot else .v (.cur z)

/-- `th_node`: node `z = 8 w + s` over node `z - 1` and its sibling, the left by bit `s - 1` of
`b`. -/
def xNodeCmd (w b s : ℕ) : Cmd XName :=
  let z := 8 * w + s
  let cur : Tm XName := .v (.cur (z - 1))
  let sib : Tm XName := .v (.sib (z - 1))
  if b / 2 ^ (s - 1) % 2 = 0 then thNode xC0 xTt (xNodeAddr w b s) cur sib [xNode z] 0
  else thNode xC0 xTt (xNodeAddr w b s) sib cur [xNode z] 0

/-- `lx_levels`: window `w`'s eight nodes in arm `b`, then, but for window `0`, the pins of the `q`
cells of window `w`, its part of the address words of the nodes below it. -/
def lxLevels (w b : ℕ) : List (Cmd XName) :=
  unroll 1 9 (fun s => [xNodeCmd w b s]) ++
    (if w = 0 then [] else
      unroll 1 (8 * w + 1) fun z =>
        [.eq (.v (.q (4 * w * (w - 1) + z - 1))) (cn (adrsW 0 (b * 2 ^ (8 * w - z))))])

/-- `his[w]` as arm `b` writes it: `his[w + 1] x^8 + b`, the top window's `b`. -/
def hisTerm (w b : ℕ) : Tm XName :=
  if w = 3 then kn b
  else if b = 0 then .mul (xHis (w + 1)) (xPow 8)
  else .add (.mul (xHis (w + 1)) (xPow 8)) (kn b)

/-- Arm `b` of window `w` (`lx_window`, `lx_top_window`). -/
def xWindowArm (w b : ℕ) : List (Cmd XName) := lxLevels w b ++ [.eq (xHis w) (hisTerm w b)]

/-- Window `w`: its range check and its dispatch. -/
def xWindow (w : ℕ) : List (Cmd XName) :=
  [.range (.v (.win w)) (.v (.rcw w 0)) (.v (.rcw w 1)) (.v (.rcw w 2)) (.const xBound),
    .match_ (.v (.win w)) ((List.range 256).map (xWindowArm w))]

/-! ## The function -/

/-- The names the commands start from: the claim's pointer, and the hints a definition reads before
any command names them (the index's `his`, the windows' `q`, the hint's 48 cells). -/
def xPreNames : List XName :=
  [.signer] ++ (List.range 4).map .his ++ (List.range 48).map .q

/-- **`verify_lean_xmss(signer)`'s commands.** -/
def xmssRef : List (Cmd XName) :=
  xInK ++ [xRange] ++ xClaim ++ [xDigCmd] ++ unroll 0 20 (fun g => [xGroupRange g]) ++ xGroups ++
    xKey ++ unroll 0 4 xWindow

end
end LeanVM.Guest.B1.Sig
