/-
  LeanVM.Guest.B1.Sig.SpLayerRef

  `sp_layer`'s reference function, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef

/-!
# `sp_layer`, from its source

`spLayerRef` is `sp_layer(c0, c1, kc, cell, tok, win)` of `guests/lean_ethereum.py`, a function the
leanSPHINCS check calls once a layer, with its `@inline` helpers (`lx_group`, `lx_chain`,
`sp_nodes`) expanded, as commands on named words (`LeanVM.Guest.Ref.Lang`). Its one-time key is
leanXMSS's in shape: the same chain rows over the QP cells and a chain cell, the same digit groups,
the same packed stream and key rows. So its names are leanXMSS's (`XName`), and its commands reuse
`lxGroup` and `xLeaf`: the QP cells are `.c 0` and `.c 1`, the chain cell `kc` is `.his 0`, the
window cell `cell` is `.his 1`, the token `tok` of the row the key signs is `.dt 2`, the window
`win` is `.win 0`; the encoding's two cells are `.dig 0` and `.dig 1`, the window's byte the arm
returns is `.his 2`. The encoding is a `chain` row with `enc` from `tok`, its counter hinted.

The commands are not trusted: the link (`B1/Sig/SpLayerLinks*.lean`) ties `sp_layer`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- `g^142`, leanSPHINCS's target sum in the exponent, as a word (`SP_TARGET_SUM`). -/
def spTargetW : E := word 5324800 0

/-- A type at bit `32` of the big-endian lane `3`, as the address cell adds it (`SP_*_TYPE`). -/
def spType (t : ℕ) : ℕ := t * 2 ^ 32

/-- The encoding's row (`SP_ENC_TYPE`, the counter's padding `SP_ENC_PAD` in lane `7`): a `chain`
row from `tok` with `enc`, its counter hinted, writing the truncated output into the two cells. -/
def spEncCmd : Cmd XName :=
  .keccak [.v (.c 0), .v (.c 1), .add (.v (.his 0)) (kc (spType 7)), kc 0, kc (2 ^ 48), kc 0, kc 0, kc 0,
      kLast] (.v (.dt 2)) [.v (.dig 0), .v (.dig 1)] 0
    (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, chain := true, enc := true })

/-- The codeword's groups, then the encoding's cells and the digit sum pinned. -/
def spGroups : List (Cmd XName) :=
  unroll 0 18 (fun g => [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) ++
  [.eq (.v (.dig 0)) (.v (.enc 15)), .eq (.v (.dig 1)) (.v (.enc 17)),
    .eq (.v (.prod 17)) (.const spTargetW)]

/-- Node `z ∈ [1, 8]` of arm `b` (`sp_nodes`): the parent of the previous row's output and the
hinted sibling, in the order of `b`'s bit `z - 1`; its address the window cell under the shift
`8 - z` and the immediate `x^z (z x^32 + b / 2^z)`, lane `3` read big endian. -/
def spNode (b z : ℕ) : Cmd XName :=
  let t := 10 + z
  let sh : Option (Fin 8) := some ⟨7 - (z - 1), by omega⟩
  let l : Bool := b / 2 ^ (z - 1) % 2 == 0
  .keccak [.v (.c 0), .v (.c 1), .v (.his 1), kc 0, kc 0, kc (2 ^ 32), kc 0, kc 0, kLast] (.v (.tk t))
    [.v (.tk (t - 1)), .v (.tk t), .v (.tk (t + 1))] (nodeImm 0 b (z - 1))
    (.ofBits { odd := true, more := true, kp := true, nodeL := l, nodeR := !l, shift := sh })

/-- Arm `b` of the window: the eight nodes, then the byte it returns. -/
def spNodesArm (b : ℕ) : List (Cmd XName) :=
  unroll 1 9 (fun z => [spNode b z]) ++ [.eq (.v (.his 2)) (kc b)]

/-- The names the function's parameters are. -/
def spLayerParams : List XName := [.c 0, .c 1, .his 0, .his 1, .dt 2, .win 0]

/-- **`sp_layer(c0, c1, kc, cell, tok, win)`'s reference function**: the encoding, the digit groups'
range checks and dispatches, the key's rows over the stream, the window's dispatch; it returns the
last node's token and the window's byte. -/
def spLayerRef : Func XName where
  params := spLayerParams
  body := spEncCmd ::
    unroll 0 18 (fun g => [.range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)]) ++
    spGroups ++ xLeaf ++ [.match_ (.v (.win 0)) ((List.range 256).map spNodesArm)]
  rets := [.v (.tk 19), .v (.his 2)]

/-- `sp_layer`'s relation, for the call command. -/
def spLayerR (rd : Reader) (args rets : List E) : Prop := Func.Sem rd spLayerRef args rets

end
end LeanVM.Guest.B1.Sig
