module

public import LeanCircuitFormal.Xmss.Vocab
public import LeanCircuitFormal.Hash.Xmss

/-!
# What the bus links in the leaf circuit

`Links C pi`: the equalities between cells of different rows (`C t z col`, table `t`, row `z`) that
the bus balancing implies (wires, lookups, the public input), and the Keccak calls each row makes
(`KCall`). `Xmss/Lookups.lean` derives them from a satisfying witness; `Xmss/Sem/*` turn them into
the leanXMSS layers and the statement digest.

Tables: `0` chains, `1` leaf, `2` sig, `3` path, `4` claim list, `5` statement.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss
open LeanVM.Semantics (KeccakState keccakF1600)

/-- **A Keccak call**: its input lanes are a state's, its first `n` output lanes the permuted
state's. -/
def KCall (I O : Nat → K) (n : Nat) : Prop :=
  ∃ s : KeccakState, (∀ l < 25, I l = word (LeanVM.Semantics.Keccak.lane s l)) ∧
    ∀ l < n, O l = word (LeanVM.Semantics.Keccak.lane (keccakF1600 s) l)

/-- The word of a field element. -/
def unw (x : K) : UInt64 := K.toUInt64 x

theorem word_unw (x : K) : word (unw x) = x := rfl

theorem unw_word (a : UInt64) : unw (word a) = a := rfl

/-- **The bus's links** on a witness's cells `C` and public input `pi`. -/
structure Links (C : Nat → Nat → Nat → K) (pi : LeanVM.Protocol.Digest256) : Prop where
  chainsRow : ∀ z < 2048, ChainsRow z (C 0 z)
  chainFirst : ∀ j < 16, ∀ θ < 2,
    C 0 (64 * (2 * j + θ)) 14 = 1 ∧ C 0 (64 * (2 * j + θ)) 15 = 0 ∧ C 0 (64 * (2 * j + θ)) 16 = 0 ∧
      C 0 (64 * (2 * j + θ)) 0 = C 2 j 2 ∧ C 0 (64 * (2 * j + θ)) 1 = C 2 j 3 ∧
      C 0 (64 * (2 * j + θ)) 2 = sigChainKey θ (C 2 j)
  chainNext : ∀ z < 2048, z % 64 ≠ 63 →
    C 0 (z + 1) 14 = C 0 z 14 * gDigitK (C 0 z 3) (C 0 z 4) (C 0 z 5) ∧
      C 0 (z + 1) 15 = accLowK z (C 0 z) ∧ C 0 (z + 1) 16 = accHighK z (C 0 z) ∧
      ∀ i < 3, C 0 (z + 1) i = C 0 z i
  chainLast : ∀ j < 16, ∀ θ < 2,
    C 0 (64 * (2 * j + θ) + 63) 14 * gDigitK (C 0 (64 * (2 * j + θ) + 63) 3)
        (C 0 (64 * (2 * j + θ) + 63) 4) (C 0 (64 * (2 * j + θ) + 63) 5) = word (gpowWord 124) ∧
      accLowK (64 * (2 * j + θ) + 63) (C 0 (64 * (2 * j + θ) + 63)) = C 2 j (14 + 2 * θ) ∧
      accHighK (64 * (2 * j + θ) + 63) (C 0 (64 * (2 * j + θ) + 63)) = C 2 j (15 + 2 * θ) ∧
      C 0 (64 * (2 * j + θ) + 63) 0 = C 2 j 2 ∧ C 0 (64 * (2 * j + θ) + 63) 1 = C 2 j 3 ∧
      C 0 (64 * (2 * j + θ) + 63) 2 = sigChainKey θ (C 2 j)
  chainStep : ∀ z < 2048, ∀ s < 3, C 0 z (3 + s) = 1 →
    KCall (oneBlockLanes (chainMsg z (C 0 z) s)) (fun i ↦ C 0 z (8 + 2 * s + i)) 2
  leafRow : ∀ z < 128, LeafRow z (C 1 z)
  leafHeader : ∀ j < 16, ∀ θ < 2,
    C 1 (4 * (2 * j + θ)) 0 = C 2 j 2 ∧ C 1 (4 * (2 * j + θ)) 1 = C 2 j 3 ∧
      C 1 (4 * (2 * j + θ)) 2 = C 2 j (8 + θ) + word (address TWEAK_LEAF 0 (layerHi θ) 0)
  leafItems : ∀ z < 128, ∀ k < 17, ∀ i, leafItem (z % 4) k = some i →
    C 1 z (2 * k) = C 0 (64 * (z / 4) + (63 - i)) 12 ∧
      C 1 z (2 * k + 1) = C 0 (64 * (z / 4) + (63 - i)) 13
  leafA : ∀ z < 128, KCall (leafInA (C 1 z)) (fun i ↦ C 1 z (59 + i)) 25
  leafB : ∀ z < 128, z % 4 ≠ 0 → KCall (leafInB (C 1 (z - 1))) (fun i ↦ C 1 z (34 + i)) 25
  sigClaim : ∀ j < 16, ∀ i < 8, C 2 j i = C 4 ((8 * j + i) / 17) ((8 * j + i) % 17)
  sigMsgCall : ∀ j < 16, ∀ θ < 2,
    KCall (oneBlockLanes (sigMsg θ (C 2 j))) (fun i ↦ C 2 j (14 + 2 * θ + i)) 2
  sigPathEnd : ∀ j < 16, ∀ θ < 2,
    C 3 (16 * (2 * j + θ) + 15) 1 = (if θ = 0 then C 2 j 9 else 0) ∧
      C 3 (16 * (2 * j + θ) + 15) 6 = (if θ = 0 then C 2 j 18 else C 2 j 0) ∧
      C 3 (16 * (2 * j + θ) + 15) 7 = (if θ = 0 then C 2 j 19 else C 2 j 1) ∧
      C 3 (16 * (2 * j + θ) + 15) 8 = C 2 j 2 ∧ C 3 (16 * (2 * j + θ) + 15) 9 = C 2 j 3
  pathRow : ∀ z < 512, PathRow (C 3 z)
  pathStart : ∀ j < 16, ∀ θ < 2,
    pathIndex (C 3 (16 * (2 * j + θ))) = C 2 j (8 + θ) ∧ C 3 (16 * (2 * j + θ)) 8 = C 2 j 2 ∧
      C 3 (16 * (2 * j + θ)) 9 = C 2 j 3
  pathLeaf : ∀ g < 32, KCall (leafInB (C 1 (4 * g + 3))) (fun i ↦ C 3 (16 * g) (2 + i)) 2
  pathUp : ∀ z < 512, z % 16 ≠ 0 →
    pathIndex (C 3 z) = C 3 (z - 1) 1 ∧ C 3 z 2 = C 3 (z - 1) 6 ∧ C 3 z 3 = C 3 (z - 1) 7 ∧
      C 3 z 8 = C 3 (z - 1) 8 ∧ C 3 z 9 = C 3 (z - 1) 9
  pathNode : ∀ z < 512, KCall (oneBlockLanes (pathMsg z (C 3 z))) (fun i ↦ C 3 z (6 + i)) 2
  claimsRow : ∀ z < 8, ClaimsRow z (C 4 z)
  claimsCall : ∀ z < 8, 0 < z → KCall (claimsIn (C 4 (z - 1))) (fun i ↦ C 4 z (24 + i)) 25
  stmtPublic : ∀ i (hi : i < 4), C 5 0 i = word pi[i]
  stmtDigest : KCall (claimsIn (C 4 7)) (fun i ↦ C 5 0 (16 + i)) 16
  stmtCall : KCall (oneBlockLanes (stmtMsg (C 5 0))) (fun i ↦ C 5 0 i) 16

/-! ## The layers' data, read from the cells -/

/-- The digit a chain row's thermometer code opens: `3` minus its ones. -/
def codeDigit (r : Row) : Fin 4 :=
  if r 3 = 1 then 0 else if r 4 = 1 then 1 else if r 5 = 1 then 2 else 3

/-- The row of chain `i` in layer `g` (`g = 2j + θ`, signature `j`, layer `θ`). -/
abbrev chainRow (g i : Nat) : Nat := 64 * g + (63 - i)

/-- The digits of layer `g`'s codeword. -/
def layerDigits (C : Nat → Nat → Nat → K) (g : Nat) : Fin 58 → Fin 4 :=
  fun i ↦ codeDigit (C 0 (chainRow g i))

/-- Chain `i`'s value at position `s` in layer `g`. -/
def layerValues (C : Nat → Nat → Nat → K) (g : Nat) : Fin 58 → Nat → UInt64 × UInt64 :=
  fun i s ↦ (unw (C 0 (chainRow g i) (6 + 2 * s)), unw (C 0 (chainRow g i) (7 + 2 * s)))

/-- Signature `j`'s public parameter. -/
def sigPP (C : Nat → Nat → Nat → K) (j : Nat) : UInt64 × UInt64 := (unw (C 2 j 2), unw (C 2 j 3))

/-- Signature `j`'s key index on layer `θ`. -/
def sigKey (C : Nat → Nat → Nat → K) (j θ : Nat) : Nat := (unw (C 2 j (8 + θ))).toNat

/-- Layer `g`'s path node at level `l ≤ 16`: the current node, then the root. -/
def pathNodeAt (C : Nat → Nat → Nat → K) (g l : Nat) : UInt64 × UInt64 :=
  if l < 16 then (unw (C 3 (16 * g + l) 2), unw (C 3 (16 * g + l) 3))
  else (unw (C 3 (16 * g + 15) 6), unw (C 3 (16 * g + 15) 7))

/-- Layer `g`'s sibling at level `l`. -/
def pathSib (C : Nat → Nat → Nat → K) (g l : Nat) : UInt64 × UInt64 :=
  (unw (C 3 (16 * g + l) 4), unw (C 3 (16 * g + l) 5))

/-- Signature `j`'s claim: its public key and message. -/
def sigClaimOf (C : Nat → Nat → Nat → K) (j : Nat) : HashSig.PublicKey × HashSig.Message :=
  (⟨Hash.digW (unw (C 2 j 0), unw (C 2 j 1)), Hash.digW (sigPP C j)⟩,
    Hash.msgW (unw (C 2 j 4)) (unw (C 2 j 5)) (unw (C 2 j 6)) (unw (C 2 j 7)))

/-- A one-block call on word lanes outputs `Truncate_16` of their Keccak-256. -/
theorem kcall_h16 {ws : List UInt64} (hlen : ws.length ≤ 16) {O : Nat → K}
    (h : KCall (oneBlockLanes (ws.map word)) O 2) : (unw (O 0), unw (O 1)) = Hash.h16 ws := by
  obtain ⟨s, hI, hO⟩ := h
  have hdiv : ws.length / 17 = 0 := Nat.div_eq_of_lt (by omega)
  have hlane : ∀ i < 25, oneBlockLanes (ws.map word) i = word ((Hash.padWords ws).getD i 0) := by
    intro i hi
    simp only [oneBlockLanes, List.length_map, Hash.padWords, hdiv, Nat.zero_add, Nat.mul_one,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases h1 : i < ws.length
    · simp [h1, show i < 17 by omega, show i ≠ ws.length by omega, show i ≠ 16 by omega]
    · have hn : ws[i]? = none := List.getElem?_eq_none (by omega)
      simp only [h1, ↓reduceIte]
      congr 1
      by_cases h17 : i < 17
      · rw [List.getElem?_range h17]
        simp only [Option.map_some, Option.getD_some, hn, Option.getD_none, PAD_FIRST, PAD_LAST]
        split_ifs <;> first | omega | rfl
      · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
        simp only [Option.map_none, Option.getD_none]
        split_ifs <;> first | omega | rfl
  have hs : s = Vector.ofFn fun l : Fin 25 ↦ (Hash.padWords ws).getD l.val 0 := by
    ext i hi
    have h' := congrArg unw ((hI i hi).symm.trans (hlane i hi))
    simp only [unw_word, LeanVM.Semantics.Keccak.lane] at h'
    simpa [hi] using h'
  simp only [Hash.h16, hdiv, Hash.spongeState_one ws hlen, ← hs, hO 0 (by omega), hO 1 (by omega),
    unw_word]

end LeanCircuitFormal.Xmss

end
