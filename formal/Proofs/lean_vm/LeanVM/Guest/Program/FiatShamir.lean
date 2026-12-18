/-
  LeanVM.Guest.Program.FiatShamir

  The guest's section "Fiat-Shamir".
-/

module

public import LeanVM.Guest.Program.BitsLogsAndTheExponent

/-!
# Fiat-Shamir

A duplex sponge over Keccak-f in overwrite mode (fiat_shamir_prover::FiatShamirState). The sponge is the state its last permutation wrote, KECCAK_STATE cells in the even layout, whose cells 8 to 12 the next permutation keeps, its rate the waiting scalars: between functions and loop frames a pointer to those cells is all that travels, `fs0` (`fs_ptr`). Scalars absorbed since wait in an eight-cell `rate` run, two cells a scalar, at most four. How many wait is a compile-time count at every call site, `k`. A fifth scalar, or a challenge, permutes; every challenge is a permutation of its own.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- A sponge as the guest holds it: a pointer to a state, as functions and loop frames carry it (`fsPtr`), or the
state a permutation wrote in this frame. -/
inductive Sponge where
  | ptr (p : Word)
  | state (s : List V)
  deriving Inhabited

instance : ToState Sponge := ⟨fun
  | .ptr p => .heap p.v 0 stateCells
  | .state s => .frame s⟩

/-- Scalar x as lanes (c0, c1, c2, tag) over rate cells 2k and 2k + 1: x less its top limb, then that limb and the tag (`topLimb`). -/
inline_fn fsPack (rate : List V) (k : Nat) (x : FW) (tag : Nat) : Unit := do
  let top ← topLimb x
  rate[2 * k] := x + Y_SQ * top
  rate[2 * k + 1] := top + Y_TOWER * tag

/-- `fsPack` of a word whose top limb is zero, a digest half or a K value: the cell x itself, whose top limb KECCAK pins, then the tag. -/
inline_fn fsPackCell (rate : List V) (k : Nat) (x : FW) (tag : Nat) : Unit := do
  rate[2 * k] := x
  rate[2 * k + 1] := Y_TOWER * tag

/-- The permutation taking the k waiting scalars over the rate, zeros past them. `sp` is a state or a pointer to one. Returns the permutation's output, KECCAK_STATE cells. -/
inline_fn fsPerm {σ : Type} [ToState σ] (sp : σ) (rate : List V) (k : Nat) : List V := do
  let nxt ← B.stackBuf KECCAK_STATE
  if k = 0 then
    keccak [0, 0] [0, 0] nxt (state := sp)
  else if k = 1 then
    keccak rate[0:2] [0, 0] nxt (state := sp)
  else if k = 2 then
    keccak rate[0:2] rate[2:4] nxt (state := sp)
  else if k = 3 then
    keccak rate[0:2] rate[2:4] nxt (tail := [rate[4], rate[5], 0, 0]) (state := sp)
  else if k = 4 then
    keccak rate[0:2] rate[2:4] nxt (tail := rate[4:8]) (state := sp)
  return nxt

/-- A grinding nonce as waiting scalar k (k < 4), with its own tag, then the permutation that draws the next challenge and carries the proof of work, its fourth lane (`challengeLanes`). Returns the permutation's output. -/
inline_fn fsAbsorbNonce {σ : Type} [ToState σ] (sp : σ) (rate : List V) (k : Nat) (nonce : Word) : List V := do
  fsPack rate k nonce DS_POW_NONCE
  fsPerm sp rate (k + 1)

/-- The permutation of a PEND_SLOTS record: its sponge, then the full rate waiting. Returns the permutation's output. -/
inline_fn fsPermPending (record : Word) : List V := do
  let sp ← val record[GEN ^ 0]
  let nxt ← B.stackBuf KECCAK_STATE
  keccak [record[GEN ^ 1], record[GEN ^ 2]] [record[GEN ^ 3], record[GEN ^ 4]] nxt (tail := [record[GEN ^ 5], record[GEN ^ 6], record[GEN ^ 7], record[GEN ^ 8]]) (state := sp)
  return nxt

/-- The carried sponge of permutation output `sp`: a pointer to its cells, pinned by the frame it lies in. -/
inline_fn fsPtr (sp : List V) : Word := do
  B.addr sp

/-- A sponge as a pointer, a value: a state's `fsPtr`, made a value (`B.matAddr`), or the pointer itself. -/
def Sponge.ptrVal : Sponge → B Word
  | .ptr p => pure p
  | .state s => do B.shifted (← fsPtr s) 0

/-- Store permutation output `sp`'s carried sponge, a pointer to its cells, at `field`. -/
inline_fn fsStore (record : Shifted) (field stride : Nat) (sp : List V) : Unit := do
  let p ← B.addr sp
  record[GEN ^ (field * stride)] := (← B.shifted p 0)

/-- Fetch and absorb in one act: the word under `cursor` becomes waiting scalar k (k < 4), and the cursor steps one word on. Reading and absorbing are inseparable, so no proof-stream word can enter the computation unbound: the soundness invariant the whole guest rests on. Returns the word and the new cursor. -/
inline_fn fsNext (rate : List V) (k : Nat) (cursor : Shifted) : Word × Shifted := do
  let x ← val cursor[GEN ^ 0]
  fsPack rate k x DS_OBSERVE
  return (x, ⟨cursor.base, cursor.exp + 1⟩)

/-- `fsNext` of a digest half, which the transcript reads as a word whose top limb is zero (`fsPackCell`). -/
inline_fn fsNextCell (rate : List V) (k : Nat) (cursor : Shifted) : Word × Shifted := do
  let x ← val cursor[GEN ^ 0]
  fsPackCell rate k x DS_OBSERVE
  return (x, ⟨cursor.base, cursor.exp + 1⟩)

/-- A challenge: the permutation taking the k waiting scalars, read off its first two cells (`challengeFromState`). Returns the new sponge and the challenge. -/
inline_fn squeeze {σ : Type} [ToState σ] (sp : σ) (rate : List V) (k : Nat) : List V × Word := do
  let nxt ← fsPerm sp rate k
  let challenge ← challengeFromState nxt
  return (nxt, challenge)

end
end LeanVM.Guest.Program
