/-
  LeanVM.Guest.Program.FiatShamir

  The guest's section "Fiat-Shamir".
-/

module

public import LeanVM.Guest.Program.BitsLogsAndTheExponent

/-!
# Fiat-Shamir

A duplex sponge over Keccak-f in overwrite mode (fiat_shamir::FiatShamirState). The sponge is the 13-cell output `sp` of its last permutation, whose last FS_CELLS cells, the capacity, are all the next permutation keeps: between functions and loop frames those cells are all that travels, `fs0 .. fs4`. Scalars absorbed since wait in an eight-cell `rate` run, two cells a scalar, at most four. How many wait is a compile-time count at every call site, `k`. A fifth scalar, or a challenge, permutes; every challenge is a permutation of its own.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- Scalar x as lanes (c0, c1, 0, tag) over rate cells 2k and 2k + 1: x itself, then a constant. -/
inline_fn fsPack (rate : List V) (k : Nat) (x : FW) (tag : Nat) : Unit := do
  rate[2 * k] := x
  rate[2 * k + 1] := Y_TOWER * tag

/-- The permutation taking the k waiting scalars of `rate` over the capacity `sp`: they overwrite the rate, zero past them. Returns the permutation's output, KECCAK_STATE cells. -/
inline_fn fsPerm (sp rate : List V) (k : Nat) : List V := do
  let nxt ← B.stackBuf KECCAK_STATE
  if k = 0 then
    keccak_duplex [0, 0] [0, 0] nxt (cap := sp)
  else if k = 1 then
    keccak_duplex rate[0:2] [0, 0] nxt (cap := sp)
  else if k = 2 then
    keccak_duplex rate[0:2] rate[2:4] nxt (cap := sp)
  else if k = 3 then
    rate[6] := 0  -- the fourth scalar's lanes, zero
    rate[7] := 0
    keccak_duplex rate[0:2] rate[2:4] nxt (cap := sp) (tail := rate[4:8])
  else if k = 4 then
    keccak_duplex rate[0:2] rate[2:4] nxt (cap := sp) (tail := rate[4:8])
  return nxt

/-- A grinding nonce as waiting scalar k (k < 4), with its own tag, then the permutation that draws the next challenge, its first cell, and carries the proof of work, the first lane of its second cell (`grind_check`). Returns the permutation's output. -/
inline_fn fsAbsorbNonce (sp rate : List V) (k : Nat) (nonce : Word) : List V := do
  fsPack rate k nonce DS_POW_NONCE
  fsPerm sp rate (k + 1)

/-- A challenge after a grind of `bits`, k scalars waiting (k <= 4): the nonce under `cursor` joins them, a fifth permuting the four first, and its permutation draws the challenge. A grind of zero bits is no nonce, a plain squeeze. Returns the new sponge, the challenge and the cursor. -/
inline_fn fsGrindSqueeze (sp rate : List V) (k : Nat) (cursor tabs : Shifted) (bits : Nat) : List V × Word × Shifted := do
  if bits = 0 then
    let nxt ← fsPerm sp rate k
    return (nxt, nxt[0], cursor)
  -- The nonce is advice read off the proof stream; grind_check pins its permutation's proof of work.
  let nxt ← if k = 4 then do
      let full ← fsPerm sp rate 4
      let nonceRate ← B.stackBuf 8
      fsAbsorbNonce full nonceRate 0 (← val cursor[GEN ^ 0])
    else do
      fsAbsorbNonce sp rate k (← val cursor[GEN ^ 0])
  grindCheck nxt[1] tabs bits
  return (nxt, nxt[0], ⟨cursor.base, cursor.exp + 1⟩)

/-- The permutation taking a full rate held in the record cells off..off+8 of `record`, over the capacity `cap`. Returns the permutation's output. -/
inline_fn fsPermPending (cap : List V) (record : Word) (off : Nat) : List V := do
  let nxt ← B.stackBuf KECCAK_STATE
  keccak_duplex [record[GEN ^ off], record[GEN ^ (off + 1)]] [record[GEN ^ (off + 2)], record[GEN ^ (off + 3)]] nxt (tail := [record[GEN ^ (off + 4)], record[GEN ^ (off + 5)], record[GEN ^ (off + 6)], record[GEN ^ (off + 7)]]) (cap := cap)
  return nxt

/-- A carried capacity `fs0 .. fs4` as the run a permutation reads. -/
inline_fn fsCap (fs0 fs1 fs2 fs3 fs4 : Word) : List V := do
  let sp ← B.stackBuf FS_CELLS
  sp[0] := fs0
  sp[1] := fs1
  sp[2] := fs2
  sp[3] := fs3
  sp[4] := fs4
  return sp

/-- A record's carried capacity, its cells `stride` fields apart from `field` on, as the run a permutation reads. -/
inline_fn fsLoad (record : Word) (field stride : Nat) : List V := do
  let sp ← B.stackBuf FS_CELLS
  for j in [0:FS_CELLS] do
    sp[j] := record[GEN ^ ((field + j) * stride)]
  return sp

/-- Store the capacity of permutation output `sp` as fs_load reads it. -/
inline_fn fsStore (record : Shifted) (field stride : Nat) (sp : List V) : Unit := do
  for j in [0:FS_CELLS] do
    record[GEN ^ ((field + j) * stride)] := sp[KECCAK_STATE - FS_CELLS + j]

/-- Fetch and absorb in one act: the word under `cursor` becomes waiting scalar k (k < 4), and the cursor steps one word on. Reading and absorbing are inseparable, so no proof-stream word can enter the computation unbound: the soundness invariant the whole guest rests on. Returns the word and the new cursor. -/
inline_fn fsNext (rate : List V) (k : Nat) (cursor : Shifted) : Word × Shifted := do
  let x ← val cursor[GEN ^ 0]
  fsPack rate k x DS_OBSERVE
  return (x, ⟨cursor.base, cursor.exp + 1⟩)

/-- A challenge: the permutation taking the k waiting scalars, read off its first two lanes. Returns the new sponge and the challenge. -/
inline_fn squeeze (sp rate : List V) (k : Nat) : List V × Word := do
  let nxt ← fsPerm sp rate k
  let challenge ← challengeFromState nxt
  return (nxt, challenge)

end
end LeanVM.Guest.Program
