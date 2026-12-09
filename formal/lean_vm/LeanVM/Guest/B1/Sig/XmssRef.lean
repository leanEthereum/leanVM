/-
  LeanVM.Guest.B1.Sig.XmssRef

  `verify_lean_xmss`'s reference function, read from the guest's source.
-/

module

public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.B1.Sig.SpSponge
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.B1.Sig.Shapes
meta import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2

/-!
# `verify_lean_xmss`, from its source

`lxRef` is `verify_lean_xmss(signer)` of `guests/lean_ethereum.py` as `main_loop2`
inlines it, with its helpers inline (`LeanVM.Guest.Ref.Lang`): a hint is a name, a `StackBuf` cell
a name, `keccak` and `keccak_place` one `KECCAK` in their modes, `keccak_cells` with `len=` the
windowed sponge of its padded cells (`spongeW`, `B1/Sig/SpSponge.lean`), each `match` a `match`. Its parameters are the values
`main_loop2` defines before the check (`LxName.pre k`, `k < lxPreN`), the last of them the claim's
pointer `signer` (`lxSignerV`). What the compiler folds is folded here: `x + const(0)`, `1 * x` and
`0 + c`. The values the commands read more than once (`keyed`, `steps[s]`) are named by an
equation right after the statement that computes them.

* `lxPrologue`: `P`'s two cells `p_lo` and `p_tail`, `keyed`, the message's halves and the randomizer placed,
  the message digest `D` from byte `ENC_AT`, the step addresses, the digit words range checked;
* `lxGroup p k`: arm `k` of digit group `p` (`lx_group`): its three chains walked from the digits of
  `k` (`lx_walk`), the digit sum folded into the product, the digits into the encoding;
* `lxLeaf b`: the one-time leaf (`lx_leaf`) at side `b`, the sponge of its `82 + 2` cells;
* `lxArm w k`: arm `k` of path window `w` (`lx_levels`, `lx_node`);
* `lxRef`: the whole check, ending with the root's two cells loaded from `signer[g^2]`, `signer[g^3]`.

The reference function is not trusted: the link (`B1/Sig/XmssLinks*.lean`) ties the compiled
segment to it.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The names -/

/-- The names of `verify_lean_xmss`, as `main_loop2` inlines it. -/
inductive LxName where
  /-- `main_loop2`'s value `k`, defined before the check (`k < lxPreN`). -/
  | pre (k : ℕ)
  /-- `p_lo = signer[1]`, `P`'s first 16 bytes. -/
  | plo
  /-- `p_tail = signer[g]`: the cell of `P`'s last two bytes. -/
  | ptail
  /-- `his[w]`, the leaf index's shift for window `w`. -/
  | his (w : ℕ)
  /-- `windows[w]`, hinted in the exponent: window `w`'s bits (`w < 5`), the leaf's side (`w = 5`). -/
  | win (w : ℕ)
  /-- `windows[w]`'s range check. -/
  | wrc (w c : ℕ)
  /-- `keyed`: `P`'s last two bytes and the index's low field of an address cell. -/
  | keyed
  /-- `signer[g^(4 + j)]`, the message's half `j`. -/
  | msg (j : ℕ)
  /-- `m[j]`: the message's halves placed from byte `2`. -/
  | mw (j : ℕ)
  /-- `rho[j]`, the hinted randomizer. -/
  | rho (j : ℕ)
  /-- `r[j]`: the randomizer placed from byte `2`. -/
  | rw (j : ℕ)
  /-- `digest[j]`. -/
  | dig (j : ℕ)
  /-- `steps[s]`: a step's address cell but for the chain. -/
  | step (s : ℕ)
  /-- `groups[p]`, digit group `p` hinted in the exponent. -/
  | grp (p : ℕ)
  /-- Group `p`'s range check. -/
  | grc (p c : ℕ)
  /-- `digit_product` after the first `p` groups. -/
  | prod (p : ℕ)
  /-- `encoded_lo` (`p ≤ 16`) or `encoded_hi` (`p > 16`) after the first `p` groups. -/
  | enc (p : ℕ)
  /-- `sides[w]`. -/
  | side (w : ℕ)
  /-- `path[2 z + c]`, the node at height `z`. -/
  | node (z c : ℕ)
  /-- `tips[2 i + c]`, chain `i`'s end in its leaf window. -/
  | tip (i c : ℕ)
  /-- Chain `i`'s hinted start in arm `k` of its group. -/
  | start (i k c : ℕ)
  /-- `run[2 s + c]` of chain `i` in arm `k`: its value at position `s < 3`. -/
  | run (i k s c : ℕ)
  /-- Cell `c` of leaf arm `b`'s state before block `blk`. -/
  | lst (b blk c : ℕ)
  /-- The hinted sibling of level `r` in arm `k` of window `w`. -/
  | sib (w k r c : ℕ)
  /-- That sibling placed (`sw`). -/
  | sw (w k r c : ℕ)
  deriving DecidableEq

/-- A name's number: the small names below `435`, then each family in a dense block, so the bit sets
of owned names stay short. Equal names have equal numbers, which is all the link asks. -/
def LxName.code : LxName → ℕ
  | .pre k => k
  | .plo => 17
  | .ptail => 28
  | .his w => 29 + w
  | .win w => 34 + w
  | .wrc w c => 40 + 3 * w + c
  | .keyed => 58
  | .msg j => 59 + j
  | .mw j => 61 + j
  | .rho j => 65 + j
  | .rw j => 67 + j
  | .dig j => 69 + j
  | .step s => 71 + s
  | .grp p => 74 + p
  | .grc p c => 98 + 3 * p + c
  | .prod p => 170 + p
  | .enc p => 195 + p
  | .side w => 220 + w
  | .node z c => 225 + 2 * z + c
  | .tip i c => 291 + 2 * i + c
  | .start i k c => 2048 + 2 * (64 * i + k) + c
  | .run i k s c => 11264 + 2 * (3 * (64 * i + k) + s) + c
  | .lst b blk c => 38912 + 13 * (10 * b + blk) + c
  | .sib w k r c => 39172 + 2 * (7 * (256 * w + k) + r) + c
  | .sw w k r c => 57092 + 2 * (7 * (256 * w + k) + r) + c

instance : Coded LxName := ⟨LxName.code⟩

/-! ## Constants -/

/-- The values `main_loop2` defines before the check: those below `p_lo`'s. -/
def lxPreN : ℕ := val% «main_loop2» "p_lo"

/-- The claim's pointer `signer`, the value `main_loop2` passes. -/
def lxSignerV : ℕ := lxPreN - 1

/-- The zero word. -/
def tz : Tm LxName := .const (word 0 0)

/-- A literal word of a number below `2^128`. -/
def tl (n : ℕ) : Tm LxName := .const (lit n)

/-- `g^s` for `s < 64`, as the guest writes it. -/
def tpow (s : ℕ) : Tm LxName := .const (word (2 ^ s) 0)

/-- `TW_CHAIN`, `TW_LEAF`, `TW_NODE`, `TW_MSG`: an address's type at its cell's bits. -/
def lxTwChain : ℕ := guest_const% TW_CHAIN
def lxTwLeaf : ℕ := guest_const% TW_LEAF
def lxTwNode : ℕ := guest_const% TW_NODE
def lxTwMsg : ℕ := guest_const% TW_MSG
/-- `LX_LO_MUL`, `LX_HI_MUL`, `LX_STEP_MUL`: the address fields' places in their cell. -/
def lxLoMul : ℕ := guest_const% LX_LO_MUL
def lxHiMul : ℕ := guest_const% LX_HI_MUL
def lxStepMul : ℕ := guest_const% LX_STEP_MUL
/-- `PAD_LAST`, the padding's last byte `0x80` at a block's last cell. -/
def lxPadLast : ℕ := guest_const% PAD_LAST
/-- `ENC_AT`: the byte of the digest's cell its digits start at. -/
def lxEncAt : ℕ := guest_const% ENC_AT
/-- `LX_LEAF_LEN`, the leaf's input bytes. -/
def lxLeafLen : ℕ := guest_const% LX_LEAF_LEN
/-- `LX_NODE_PAD`: the padding's `0x01` after a node's input. -/
def lxNodePad : ℕ := guest_const% LX_NODE_PAD

/-- `g^255`, reduced: the bound of an 8-bit range check. -/
def lxBound255 : E := word 9223372036854810629 0

/-- `g^147`, reduced: the codeword's target sum in the exponent. -/
def lxTarget : E := word 170393600 0

/-- The capacity and the last rate cell of a one-block hash: `PAD_LAST`, then four zeros. -/
def lxCap : List (Tm LxName) := [tl lxPadLast, tz, tz, tz, tz]

/-- Thirteen read cells of `keccak_place` of the given cells: they, then zeros. -/
def lxPlaceIn (cs : List (Tm LxName)) : List (Tm LxName) := cs ++ List.replicate (13 - cs.length) tz

/-- `keccak_place(v, out, window=2k)` of the cells `vs` into the two names `o`. -/
def lxPlace (vs : List (Tm LxName)) (o : ℕ → LxName) (k : Fin 8) : Cmd LxName :=
  .keccakM (lxPlaceIn vs) [.v (o 0), .v (o 1)] (.place k)

/-! ## The prologue -/

/-- The prologue: `p_lo` and `p_tail`, `keyed`, the digest and the step addresses, the digit words'
range checks. -/
def lxPrologue : List (Cmd LxName) :=
  [.load (.v .plo) (.v (.pre lxSignerV)) 0,
    .load (.v .ptail) (.v (.pre lxSignerV)) 1,
    .eq (.v .keyed) (.add (.mul (.v (.his 0)) (.const (word lxLoMul 0))) (.v .ptail)),
    .load (.v (.msg 0)) (.v (.pre lxSignerV)) 4,
    lxPlace [.v (.msg 0)] .mw 1,
    .load (.v (.msg 1)) (.v (.pre lxSignerV)) 5,
    lxPlace [.v (.msg 1)] (fun c => .mw (2 + c)) 1,
    lxPlace [.v (.rho 0), .v (.rho 1)] .rw 1,
    .keccakM ([.v .plo, .add (.v .keyed) (tl lxTwMsg), .v (.mw 0), .add (.v (.mw 1)) (.v (.mw 2)),
        .add (.v (.mw 3)) (.v (.rw 0)), .add (.v (.rw 1)) (.const (word (2 ^ 32) 0)), tz, tz] ++ lxCap)
      [.v (.dig 0), .v (.dig 1)] (.window false ⟨lxEncAt / 2, by decide⟩)] ++
  unroll 0 3 (fun s => [.eq (.v (.step s)) (.add (.v .keyed) (tl (lxTwChain + s * lxStepMul)))]) ++
  unroll 0 24 (fun p =>
    [.range (.v (.grp p)) (.v (.grc p 0)) (.v (.grc p 1)) (.v (.grc p 2)) (tpow 63)])

/-! ## The codeword -/

/-- The window, in two-byte units, chain `i`'s end has in the leaf's input. -/
def lxTipWin (i : ℕ) : Fin 8 := ⟨(1 + i) % 8, Nat.mod_lt _ (by decide)⟩

/-- `run[2 s : 2 s + 2]` of chain `i` in arm `k`, or its tip at `s = 3`. -/
def lxRunAt (i k s : ℕ) (c : ℕ) : LxName := if s = 3 then .tip i c else .run i k s c

/-- `lx_walk`: chain `i` from position `d` in arm `k` of its group: the hinted start placed where
the step leaving `d` reads it (the tip at `d = 3`), then the steps, the last into the tip's window. -/
def lxWalk (i d k : ℕ) : List (Cmd LxName) :=
  lxPlace [.v (.start i k 0), .v (.start i k 1)] (lxRunAt i k d)
      (if d = 3 then lxTipWin i else 1) ::
    unroll d 3 fun s =>
      [.keccakM ([.v .plo, if i = 0 then .v (.step s) else .add (.v (.step s)) (tl (i * lxHiMul)),
          .v (lxRunAt i k s 0), .add (.v (lxRunAt i k s 1)) (.const (word (2 ^ 32) 0)), tz, tz, tz, tz] ++
          lxCap)
        [.v (lxRunAt i k (s + 1) 0), .v (lxRunAt i k (s + 1) 1)]
        (.window false (if s = 2 then lxTipWin i else 1))]

/-- The encoding's literal of arm `k` of group `p`: its digits at the digest's bits, from byte
`ENC_AT` of the first cell for the first 16 groups, from byte `0` of the second for the others. -/
def lxDigitsC (p k : ℕ) : ℕ := if p < 16 then k * 2 ^ (8 * lxEncAt + 6 * p) else k * 2 ^ (6 * (p - 16))

/-- `lx_group`, arm `k` of group `p`: its three walks, then the product and the encoding. -/
def lxGroup (p k : ℕ) : List (Cmd LxName) :=
  unroll 0 3 (fun r => lxWalk (3 * p + r) (k / 4 ^ r % 4) k) ++
  [.eq (.v (.prod (p + 1)))
      (if p = 0 then tpow (digitSum k 3) else .mul (.v (.prod p)) (tpow (digitSum k 3))),
    .eq (.v (.enc (p + 1)))
      (if p = 0 ∨ p = 16 then tl (lxDigitsC p k) else .add (.v (.enc p)) (tl (lxDigitsC p k)))]

/-- The codeword: the 24 dispatches, the digits stored where the digest is, the target sum. -/
def lxCodeword : List (Cmd LxName) :=
  unroll 0 24 (fun p => [.match_ (.v (.grp p)) ((List.range 64).map (lxGroup p))]) ++
  [.eq (.v (.dig 0)) (.v (.enc 16)), .eq (.v (.dig 1)) (.v (.enc 24)),
    .eq (.v (.prod 24)) (.const lxTarget)]

/-! ## The leaf -/

/-- `value_cell(vals, n, r)`: payload cell `r` of `n` values laid end to end from byte `2`, value
`i`'s window the cells `val i 0` and `val i 1`: the end of the value before the first one starting in
the cell, then that one, if any. -/
def lxValueCellT (val : ℕ → ℕ → Tm LxName) (n r : ℕ) : Tm LxName :=
  if (16 * r + 15) / 18 = 0 then val 0 0
  else if n ≤ (16 * r + 15) / 18 then val ((16 * r + 15) / 18 - 1) 1
  else if (2 + 18 * ((16 * r + 15) / 18)) / 16 ≠ r then val ((16 * r + 15) / 18 - 1) 1
  else if 2 + 18 * ((16 * r + 15) / 18) = 16 * r then val ((16 * r + 15) / 18) 0
  else .add (val ((16 * r + 15) / 18 - 1) 1) (val ((16 * r + 15) / 18) 0)

/-- The tips' payload cell `r`. -/
def lxValueCell (r : ℕ) : Tm LxName := lxValueCellT (fun i j => .v (.tip i j)) 72 r

/-- The leaf's input cells: `p_lo`, its address, then the payload. -/
def lxLeafMsg : List (Tm LxName) :=
  .v .plo :: .add (.v .keyed) (tl lxTwLeaf) :: (List.range 82).map lxValueCell

/-- `lx_leaf`, arm `b`: the leaf, where the path's first level reads it, at side `b`. -/
def lxLeaf (b : ℕ) : List (Cmd LxName) :=
  spongeW (fun blk c => .v (.lst b blk c)) lxLeafMsg lxLeafLen ⟨(1 + b) % 8, Nat.mod_lt _ (by decide)⟩
      [.v (.node 0 0), .v (.node 0 1)] ++
    [.eq (.v (.side 0)) (.const (word b 0))]

/-! ## The path -/

/-- `lx_node`, level `r` of arm `k` of window `w` at height `z`, its side `b`, its address `at`,
written at byte `2 s2` of the next node's cells. -/
def lxNode (w k r z b : ℕ) (at_ : Tm LxName) (s2 : Fin 8) : List (Cmd LxName) :=
  if b = 0 then
    [lxPlace [.v (.sib w k r 0), .v (.sib w k r 1)] (.sw w k r) 2,
      .keccakM ([.v .plo, at_, .v (.node z 0), .add (.v (.node z 1)) (.v (.sw w k r 0)),
          .add (.v (.sw w k r 1)) (tl lxNodePad), tz, tz, tz] ++ lxCap)
        [.v (.node (z + 1) 0), .v (.node (z + 1) 1)] (.window false s2)]
  else
    [lxPlace [.v (.sib w k r 0), .v (.sib w k r 1)] (.sw w k r) 1,
      .keccakM ([.v .plo, at_, .v (.sw w k r 0), .add (.v (.sw w k r 1)) (.v (.node z 0)),
          .add (.v (.node z 1)) (tl lxNodePad), tz, tz, tz] ++ lxCap)
        [.v (.node (z + 1) 0), .v (.node (z + 1) 1)] (.window false s2)]

/-- The levels of window `w`: `7`, the top window's `4`. -/
def lxLevels (w : ℕ) : ℕ := if w = 4 then 4 else 7

/-- The address term of level `r` of arm `k` of window `w`: `high[w + 1]` shifted by what is left
of the window, `p_tail` and the constant of the type, the level and `k`'s higher bits; the top
window's without the shift. -/
def lxNodeAtTm (w k r : ℕ) : Tm LxName :=
  let tag := (k % 2 ^ lxLevels w) / 2 ^ (r + 1) * lxLoMul + lxTwNode + (7 * w + r + 1) * lxHiMul
  if w = 4 then .add (.v .ptail) (tl tag)
  else .add (.add (.mul (.mul (.v (.his (w + 1))) (.const (word lxLoMul 0))) (tpow (lxLevels w - 1 - r)))
    (.v .ptail)) (tl tag)

/-- The window, in two-byte units, level `r` of arm `k` of window `w` writes its parent at: the next
level's side, the next window's at the last level, the root's byte `0` at the top. -/
def lxOutWin (w k r : ℕ) : ℕ :=
  if r + 1 ≠ lxLevels w then 1 + k / 2 ^ (r + 1) % 2 else if w = 4 then 0 else 1 + k / 2 ^ lxLevels w

/-- `lxOutWin` as a window. -/
def lxOutW (w k r : ℕ) : Fin 8 := ⟨lxOutWin w k r % 8, Nat.mod_lt _ (by decide)⟩

/-- `lx_levels`, arm `k` of window `w`: the side of its first node, its levels, the next window's
side and the shift `his[w]` the arm spells. -/
def lxArm (w k : ℕ) : List (Cmd LxName) :=
  .eq (.v (.side w)) (.const (word (k % 2) 0)) ::
  unroll 0 (lxLevels w) (fun r => lxNode w k r (7 * w + r) (k / 2 ^ r % 2) (lxNodeAtTm w k r) (lxOutW w k r)) ++
  if w = 4 then [.eq (.v (.his w)) (tl k)]
  else [.eq (.v (.side (w + 1))) (.const (word (k / 2 ^ lxLevels w) 0)),
    .eq (.v (.his w))
      (if k % 2 ^ lxLevels w = 0 then .mul (.v (.his (w + 1))) (tpow (lxLevels w))
        else .add (.mul (.v (.his (w + 1))) (tpow (lxLevels w))) (tl (k % 2 ^ lxLevels w)))]

/-- Window `w`'s range check and dispatch. -/
def lxWindow (w : ℕ) : List (Cmd LxName) :=
  [.range (.v (.win w)) (.v (.wrc w 0)) (.v (.wrc w 1)) (.v (.wrc w 2))
      (if w = 4 then tpow 15 else .const lxBound255),
    .match_ (.v (.win w)) ((List.range (2 ^ (lxLevels w + if w = 4 then 0 else 1))).map (lxArm w))]

/-- The leaf's side range checked, the leaf, the windows, the root's cells loaded. -/
def lxPath : List (Cmd LxName) :=
  [.range (.v (.win 5)) (.v (.wrc 5 0)) (.v (.wrc 5 1)) (.v (.wrc 5 2)) (tpow 1),
    .match_ (.v (.win 5)) ((List.range 2).map lxLeaf)] ++
  unroll 0 5 lxWindow ++
  [.load (.v (.node 32 0)) (.v (.pre lxSignerV)) 2, .load (.v (.node 32 1)) (.v (.pre lxSignerV)) 3]

/-- **`verify_lean_xmss(signer)`**, inline in `main_loop2`. -/
def lxRef : Func LxName where
  params := (List.range lxPreN).map .pre
  body := lxPrologue ++ lxCodeword ++ lxPath
  rets := []

/-- The commands' pieces for the link (`B1/Sig/XmssLinks.lean`): the prologue, each digit dispatch,
the codeword's checks with the leaf, each window, the root's loads. -/
def lxRefCuts : List ℕ := 36 :: List.replicate 24 1 ++ 5 :: List.replicate 5 2

end
end LeanVM.Guest.B1.Sig
