module

public import LeanCircuitFormal.Xmss.Links
public import LeanCircuitFormal.Spec.Statement
public import LeanCircuitFormal.Field
public import LeanCircuitFormal.Hash.Constants
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases

/-!
# The statement: the public input is the claims' statement digest
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol.KeccakHash (keccak256)

theorem lane_eq_getElem (s : KeccakState) {i : Nat} (hi : i < 25) :
    LeanVM.Semantics.Keccak.lane s i = s[i] := by
  simp [LeanVM.Semantics.Keccak.lane, Array.getD, hi]

/-- A call whose input lanes are `f`'s outputs the permutation of `f`'s state. -/
theorem kcall_eq {I O : Nat → K} {n : Nat} (h : KCall I O n) {f : Fin 25 → UInt64}
    (hI : ∀ i : Fin 25, I i = word (f i)) :
    ∀ l < n, O l = word (LeanVM.Semantics.Keccak.lane (keccakF1600 (Vector.ofFn f)) l) := by
  obtain ⟨s, hs, hO⟩ := h
  have : s = Vector.ofFn f := by
    ext i hi
    rw [Vector.getElem_ofFn, ← lane_eq_getElem s hi]
    exact word_injective ((hs i hi).symm.trans (hI ⟨i, hi⟩))
  subst this
  exact hO

/-- A one-block call on sixteen word lanes outputs the sponge's state over them. -/
theorem kcall_one {ws : List UInt64} (hlen : ws.length = 16) {O : Nat → K} {n : Nat}
    (h : KCall (oneBlockLanes (ws.map word)) O n) :
    ∀ l < n, O l = word (LeanVM.Semantics.Keccak.lane (Hash.spongeState ws 1) l) := by
  rw [Hash.spongeState_one ws (by omega)]
  refine kcall_eq h fun i ↦ ?_
  obtain ⟨i, hi⟩ := i
  rcases Nat.lt_or_ge i 16 with h16 | h16
  · simp [oneBlockLanes, Hash.padWords, hlen, List.getD_eq_getElem?_getD, h16,
      List.getElem?_range (show i < 17 by omega), Nat.ne_of_lt h16]
  · rcases Nat.eq_or_lt_of_le h16 with rfl | h17
    · simp [oneBlockLanes, Hash.padWords, hlen, List.getD_eq_getElem?_getD, PAD_FIRST, PAD_LAST]
    · simp [oneBlockLanes, Hash.padWords, hlen, List.getD_eq_getElem?_getD, Nat.not_lt_of_gt h17,
        Nat.ne_of_gt h17, List.getElem?_eq_none (show (List.range 17).length ≤ i by simp; omega)]

/-! ## The claim list's stream -/

/-- The claims' stream: word `17z + l` is lane `l` of the claim list's row `z`. -/
def claimStream (C : Nat → Nat → Nat → K) : List UInt64 :=
  List.ofFn fun n : Fin 128 ↦ unw (C 4 (n.val / 17) (n.val % 17))

theorem claimStream_length (C : Nat → Nat → Nat → K) : (claimStream C).length = 128 :=
  List.length_ofFn

/-- Block `b`'s padded lanes are the claim list's row `b`'s message lanes. -/
theorem claimBlock {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {b l : Nat} (hb : b < 8) (hl : l < 17) :
    word ((Hash.padWords (claimStream C)).getD (17 * b + l) 0) = C 4 b l := by
  have hn : 17 * b + l < 136 := by omega
  simp only [Hash.padWords, claimStream_length, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hn, Option.map_some, Option.getD_some]
  rcases Nat.lt_or_ge (17 * b + l) 128 with h | h
  · have hb' : (17 * b + l) / 17 = b := by omega
    have hl' : (17 * b + l) % 17 = l := by omega
    rw [claimStream, List.getElem?_ofFn]
    simp only [h, ↓reduceDIte, hb', hl', Nat.ne_of_lt h, show 17 * b + l ≠ 135 by omega, ↓reduceIte,
      Option.getD_some,
      UInt64.xor_zero, word_unw]
  · have hb7 : b = 7 := by omega
    subst hb7
    have hpad := (L.claimsRow 7 (by omega)).padding rfl l (by omega) hl
    rw [hpad, claimStream, List.getElem?_ofFn]
    simp only [show ¬17 * 7 + l < 128 by omega, dite_false, Option.getD_none]
    congr 1
    have : 9 ≤ l := by omega
    interval_cases l <;> decide

/-- Block `b`'s absorbed state: the sponge's state after `b` blocks, the block XORed into the rate. -/
def claimAbsorb (C : Nat → Nat → Nat → K) (b : Nat) (i : Fin 25) : UInt64 :=
  if i.val < 17 then
    LeanVM.Semantics.Keccak.lane (Hash.spongeState (claimStream C) b) i ^^^
      (Hash.padWords (claimStream C)).getD (17 * b + i) 0
  else LeanVM.Semantics.Keccak.lane (Hash.spongeState (claimStream C) b) i

theorem spongeState_claim_succ (C : Nat → Nat → Nat → K) (b : Nat) :
    Hash.spongeState (claimStream C) (b + 1) = keccakF1600 (Vector.ofFn (claimAbsorb C b)) := rfl

/-- Row `b`'s state is the sponge's after `b` blocks, its call's input the absorbed state. -/
theorem claimState {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi) :
    ∀ b < 8, (∀ l < 25,
      C 4 b (24 + l) = word (LeanVM.Semantics.Keccak.lane (Hash.spongeState (claimStream C) b) l)) ∧
      ∀ i : Fin 25, claimsIn (C 4 b) i = word (claimAbsorb C b i) := by
  have hin : ∀ b < 8, (∀ l < 25,
      C 4 b (24 + l) = word (LeanVM.Semantics.Keccak.lane (Hash.spongeState (claimStream C) b) l)) →
      ∀ i : Fin 25, claimsIn (C 4 b) i = word (claimAbsorb C b i) := by
    intro b hb hs ⟨i, hi⟩
    simp only [claimsIn, claimAbsorb]
    split
    · rw [word_xor, hs i hi, claimBlock L hb ‹i < 17›]
    · exact hs i hi
  intro b
  induction b with
  | zero =>
    intro hb
    have hs : ∀ l < 25, C 4 0 (24 + l) =
        word (LeanVM.Semantics.Keccak.lane (Hash.spongeState (claimStream C) 0) l) := fun l hl ↦ by
      rw [(L.claimsRow 0 (by omega)).first_state rfl l hl, Hash.spongeState,
        lane_eq_getElem _ hl, Vector.getElem_replicate, word_zero]
    exact ⟨hs, hin 0 hb hs⟩
  | succ b ih =>
    intro hb
    have hs : ∀ l < 25, C 4 (b + 1) (24 + l) =
        word (LeanVM.Semantics.Keccak.lane (Hash.spongeState (claimStream C) (b + 1)) l) := by
      have hc := L.claimsCall (b + 1) hb (Nat.succ_pos b)
      rw [Nat.add_sub_cancel] at hc
      have := kcall_eq hc (ih (by omega)).2
      intro l hl
      rw [spongeState_claim_succ]
      exact this l hl
    exact ⟨hs, hin (b + 1) hb hs⟩

theorem wordsBytes_flatten (ls : List (List UInt64)) :
    Hash.wordsBytes ls.flatten = ls.flatMap Hash.wordsBytes := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [List.flatten_cons, Hash.wordsBytes_append, ih, List.flatMap_cons]

/-- The claims' stream is the claims' bytes. -/
theorem claimStream_bytes {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256}
    (L : Links C pi) :
    Hash.wordsBytes (claimStream C) =
      xmssClaimListPreimage (List.ofFn fun j : Fin 16 ↦ sigClaimOf C j.val) := by
  have hs : claimStream C =
      (List.ofFn fun j : Fin 16 ↦ List.ofFn fun i : Fin 8 ↦ unw (C 2 j i)).flatten := by
    rw [claimStream, List.ofFn_mul (m := 16) (n := 8)]
    congr 1
    refine List.ofFn_inj.mpr (funext fun j ↦ List.ofFn_inj.mpr (funext fun i ↦ ?_))
    rw [L.sigClaim j j.isLt i i.isLt]
    congr 3 <;> simp only [Nat.mul_comm]
  rw [hs, wordsBytes_flatten, xmssClaimListPreimage, List.flatMap_def, List.flatMap_def,
    List.map_ofFn, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, sigClaimOf, sigPP, Hash.xmssClaimBytes_lanes, List.ofFn_succ,
    List.ofFn_zero]
  rfl

theorem digestOf_getElem (s : KeccakState) {i : Nat} (hi : i < 4) :
    (Hash.digestOf s)[i] = LeanVM.Semantics.Keccak.lane s i := by
  interval_cases i <;> rfl

/-- The statement's words for a claim list digest `X`. -/
def stmtWords (X : LeanVM.Protocol.Digest256) : List UInt64 :=
  LeanCircuitFormal.statementSeed.toList ++ X.toList ++ (keccak256 []).toList ++ [0, 0, 0, 0]

theorem xmssStatementDigest_eq (claims : List (HashSig.PublicKey × HashSig.Message)) :
    xmssStatementDigest claims =
      keccak256 (Hash.wordsBytes (stmtWords (keccak256 (xmssClaimListPreimage claims)))) := by
  simp only [xmssStatementDigest, xmssStatementPreimage, statementPreimage, stmtWords,
    Hash.wordsBytes_append, Hash.digestBytes_eq]
  rfl

/-- **The public input is the statement digest of the sixteen claims.** -/
theorem stmt_digest {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi) :
    pi = xmssStatementDigest (List.ofFn fun j : Fin 16 ↦ sigClaimOf C j.val) := by
  have hX : keccak256 (xmssClaimListPreimage (List.ofFn fun j : Fin 16 ↦ sigClaimOf C j.val)) =
      Hash.digestOf (Hash.spongeState (claimStream C) 8) := by
    rw [← claimStream_bytes L, Hash.keccak256_wordsBytes, claimStream_length]
  have hD : ∀ i < 16, C 5 0 (16 + i) =
      word (LeanVM.Semantics.Keccak.lane (Hash.spongeState (claimStream C) 8) i) := by
    have := kcall_eq L.stmtDigest (claimState L 7 (by omega)).2
    intro i hi
    rw [spongeState_claim_succ]
    exact this i hi
  have hmsg : stmtMsg (C 5 0) =
      (stmtWords (Hash.digestOf (Hash.spongeState (claimStream C) 8))).map word := by
    have h0 : C 5 0 16 = _ := hD 0 (by omega)
    have h1 : C 5 0 17 = _ := hD 1 (by omega)
    have h2 : C 5 0 18 = _ := hD 2 (by omega)
    have h3 : C 5 0 19 = _ := hD 3 (by omega)
    simp only [stmtMsg, Hash.statementSeed_eq, Hash.emptyListDigest_eq, Hash.digestOf, stmtWords]
    simp [List.range_succ, h0, h1, h2, h3, word_zero, Vector.toList]
  have hpi := kcall_one (by simp [stmtWords]) (hmsg ▸ L.stmtCall)
  have hlen : (stmtWords (Hash.digestOf (Hash.spongeState (claimStream C) 8))).length / 17 + 1 = 1 := by
    simp [stmtWords]
  rw [xmssStatementDigest_eq, hX, Hash.keccak256_wordsBytes, hlen]
  ext i hi
  apply word_injective
  rw [← L.stmtPublic i hi, hpi i (by omega), digestOf_getElem _ hi]

end LeanCircuitFormal.Xmss

end
