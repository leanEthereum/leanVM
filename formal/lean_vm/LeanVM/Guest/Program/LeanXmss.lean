/-
  LeanVM.Guest.Program.LeanXmss

  The guest's section "leanXMSS signature verification".
-/

module

public import LeanVM.Guest.Program.WotsC

/-!
# LeanXMSS signature verification
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- The LX_WINDOW path levels from LX_WINDOW * w, whose index bits are k's, from `cur` into out. A node's order against its hinted sibling is k's bit, and a parent's address holds `leaf_index >> (level + 1)`: his[w + 1] shifted up by what is left of the window, k's higher bits added. Nothing is above the top window. -/
inline_fn lxLevels (cur pp : Word) (powers his out : List V) (w k : Nat) : Unit := do
  let mut cur := cur
  for r in [0:LX_WINDOW] do
    let level := LX_WINDOW * w + r
    let tag := TW_NODE + (level % LX_HEIGHT + 1) * HI_MUL + level / LX_HEIGHT * LX_TOP + k / 2 ^ (r + 1)
    let addr : FW ←
      if w + 1 = LX_WINDOWS then pure tag
      else if r + 1 = LX_WINDOW then fold (his[w + 1] + tag)
      else fold (his[w + 1] * powers[LX_WINDOW - 1 - r] + tag)
    let parent ← if r + 1 = LX_WINDOW then pure out else B.stackBuf 1
    let sibling ← hint_witness "lx_path"
    if k / 2 ^ r % 2 = 0 then
      keccak [pp, addr] [cur, sibling] parent
    else
      keccak [pp, addr] [sibling, cur] parent
    cur := parent[0]

/-- Window w of the path (`lx_levels`). Returns his[w] as his[w + 1] and k spell it, which the dispatch writes where the hinted his[w] already is: so the index the signature's addresses use is the one its path takes. -/
inline_fn lxWindow (cur pp : Word) (powers his out : List V) (w k : Nat) (dsts : List V) : Unit := do
  lxLevels cur pp powers his out w k
  dsts[0] := his[w + 1] * powers[LX_WINDOW] + k

/-- The top window, nothing above it: his[w] is k alone. -/
inline_fn lxTopWindow (cur pp : Word) (powers his out : List V) (w k : Nat) (dsts : List V) : Unit := do
  lxLevels cur pp powers his out w k
  dsts[0] := k

set_option maxHeartbeats 4000000 in
/-- Verifies one leanXMSS signature, all of it advice from the witness streams, and returns nothing: the run fails unless the signature verifies. `signer` is one 4-cell entry of the leanXMSS coverage table: the pubkey's merkle root and public parameter, then the message that pubkey signed. `tags` holds the tag words the chain walks read, set once by the caller. The bottom layer signs the message, the top layer the bottom root. -/
inline_fn verifyLeanXmss (signer : Word) (tags : List V) : Unit := do
  let pp ← val signer[GEN ^ 1]
  -- The leaf index rides the signature, so every address is derived here from it. It is advice: his[v] is `leaf_index >> (LX_WINDOW * v)`, a field's value, and each window of LX_WINDOW bits is hinted again in the exponent, range checked and dispatched on by the path (`lx_window`). Each arm pins his[w] to his[w + 1] and its own bits, and the top one has nothing above it, so his[0] is the index the windows spell. Any index is one some signature may carry; the digests and the root this signature must reach bind it.
  let his ← B.stackBuf LX_WINDOWS
  hint_witness his "lx_index"
  let windows ← B.stackBuf LX_WINDOWS
  hint_witness windows "lx_windows"
  let powers ← B.stackBuf 13
  for s in [0:LX_DIGIT_GROUP * CHAIN_STEPS + 1] do
    powers[s] := GEN ^ s
  let mut root : Word := default  -- the bottom layer's root, which the top layer signs
  for layer in [0:2] do
    let idx ← if layer = 0 then pure his[0] else val (his[LX_LAYER_WINDOWS] + LX_TOP)
    -- D = Th(P, A, M | R), one block: 80 bytes at the bottom, and 64 at the top, where M is the bottom root.
    let rho ← hint_witness "randomizer"
    let digest ← B.stackBuf 1
    if layer = 0 then
      keccak [pp, idx + TW_MSG] [signer[GEN ^ 2], signer[GEN ^ 3]] digest (tail := [rho, 0, 0, 0]) (len := 80)
    else
      keccak [pp, idx + TW_MSG] [root, rho] digest
    -- The codeword: LX_DIGIT_GROUP digits at a time, hinted in the exponent, range checked and dispatched once, the arm walking every chain's remaining steps and folding its digits in: their sums into a product that must be the target sum, and the digits, each where the digest holds it, into D, which also checks the digits past LX_V are zero.
    let steps ← B.stackBuf CHAIN_STEPS
    for st in [0:CHAIN_STEPS] do
      let tag := TW_CHAIN + st * STEP_MUL
      steps[st] := idx + tag
    let walks ← B.stackBuf 174
    let mut digitProduct : FW := 1
    let mut encoded : FW := 0
    let groups ← B.stackBuf LX_DIGIT_DISPATCHES
    hint_witness groups "lx_digits"
    for p in [0:LX_DIGIT_DISPATCHES - 1] do
      assert log groups[p] < LX_DIGIT_GROUPS
    assert log groups[LX_DIGIT_DISPATCHES - 1] < LX_TAIL_GROUPS
    -- Back to back, each arm entering the next dispatch (nothing is emitted between them, so they chain). The last group's table is as wide as the others, its range check what keeps it to LX_DIGIT_TAIL digits.
    for p in [0:LX_DIGIT_DISPATCHES] do
      -- Every arm writes sums: the digit product and the encoded digits so far.
      vm_match log groups[p] into sums = [_, _]
        for arm < LX_DIGIT_GROUPS =>
          walkGroup steps pp walks tags (LX_DIGIT_GROUP * p) (arrInt LX_GROUP_SIZES p) arm 1 powers digitProduct encoded sums
      digitProduct := sums[0]
      encoded := sums[1]
    digest[0] := encoded  -- the digits, stored where D already is
    assert digitProduct == GEN ^ LX_TARGET_SUM
    -- The one-time leaf, then the path to the layer's root, a window at a time.
    let leaf ← B.stackBuf 1
    wotsLeaf pp (← val (idx + TW_LEAF)) walks LX_V leaf
    let mut cur := leaf[0]
    for v in [0:LX_LAYER_WINDOWS] do
      let w := layer * LX_LAYER_WINDOWS + v
      let out ← B.stackBuf 1
      assert log windows[w] < LX_WINDOW_ARMS
      -- Every arm writes his[w] again, which asserts the hinted value against the arm's bits.
      vm_match log windows[w] into hisW = [his[w]]
        for arm < LX_WINDOW_ARMS =>
          if w + 1 = LX_WINDOWS then lxTopWindow cur pp powers his out w arm hisW
          else lxWindow cur pp powers his out w arm hisW
      cur := out[0]
    root := cur
  assert root == signer[GEN ^ 0]

end
end LeanVM.Guest.Program
