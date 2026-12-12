/-
  LeanVM.Guest.B1.Sig.XmssHonest

  `verify_lean_xmss`'s names at an honest run: the words its hints, its memory and its rows give a
  key, a message and a signature, and the commands those words satisfy.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.XmssFold
public import LeanVM.Guest.B1.Sig.XmssPath
public import LeanVM.Guest.B1.Sig.ThPre
public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.KeyHonest
import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.B1.Sig.KDigest
import Mathlib.Tactic.FinCases
import LeanVM.Guest.ProverGuest
import LeanXmss.Codec
import Mathlib.Tactic.IntervalCases
public import LeanVM.Guest.B1.Sig.IndexWord
public import LeanVM.Guest.B1.Sig.RowHonest
public import LeanVM.Guest.B1.Sig.InterfaceP
public import Statement.LeanVmGuestProver
public import LeanVM.Guest.B1.Sig.ClaimCanonHonest
public import LeanVM.Guest.Value.Tower
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `verify_lean_xmss`, honestly

`xHonest` gives each name the word an honest run holds for a key `pk`, a message `m` and a
signature `sig`, over a memory `rd`, the byte table at `bb` and the claim at `p`: the hints'
words (the claim's hint, the index's shifts and windows, the grid and its edges, the
randomizer, the digit groups, the siblings, the Q cells, the chains' starts), the range
checks' words from memory, the codeword's products and encodings, and each `KECCAK`'s
written words, the cells of the value its hash is: a chain's steps on the arm its group takes
(`xhChainAt`), the path's nodes (`xhNode`), `canonical_claim`'s rows and the value reads (the
states `xhCanonIn`, `xhCanonA`, `xhCanonB`).

The commands without a hash and `canonical_claim`'s rows hold at these words (`xh_canon`, from
`lx_canon_complete`):
the index pins (`xh_hisTerm`), the range checks
(`xh_range`), a group's product and encoding in the arm its byte takes (`xh_prodTerm`,
`xh_encTerm`) and, for a verifying signature, the digit sum (`xh_target`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The honest words -/

section Honest

variable (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)

/-- The message digest of the signature's randomizer. -/
noncomputable def xhD : HashSig.Digest := xmssDigest pk.parameter pk.root sig m

/-- Byte `g` of the digest. -/
noncomputable def xhByte (g : ℕ) : ℕ := (xhD pk m sig).toNat / 2 ^ (8 * g) % 256

/-- Window `w` of the leaf index. -/
def xhWin (w : ℕ) : ℕ := sig.leafIndex.val / 2 ^ (8 * w) % 256

/-- Chain `i`'s digit. -/
noncomputable def xhDigit (i : ℕ) : ℕ := byteDigit (xhByte pk m sig (i / 4)) (i % 4)

/-- Chain `i`'s value `k` steps past its digit. -/
noncomputable def xhChainAt (i k : ℕ) : HashSig.Digest :=
  if h : i < LeanXmss.chainCount then
    Id.run (LeanXmss.Verification.chainWalk (m := Id) keccakF1600 pk.parameter sig.leafIndex ⟨i, h⟩
      (xhDigit pk m sig i) k (sig.chainValues ⟨i, h⟩))
  else 0

/-- The chains' ends, 18 bytes each: the values the one-time key's grid holds. -/
noncomputable def xhValues : List UInt8 :=
  ((List.finRange LeanXmss.chainCount).map (xmssTip pk.parameter sig (xhD pk m sig))).flatMap
    (HashSig.littleEndianBytes 18)

/-- The one-time key's grid and its edges, of the chain ends (`lx_stream`, `lx_stream_edges`). -/
noncomputable def xhGrid : Prover.Entry × Prover.Entry := Prover.keyGrid (xhValues pk m sig)

/-- Node `z` of the path: the leaf folded `z` levels up. -/
noncomputable def xhNode (z : ℕ) : HashSig.Digest :=
  Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 pk.parameter sig.leafIndex
    sig.authenticationPath z (xmssLeaf pk.parameter sig (xhD pk m sig)))

/-- The encoding after group `g`: the digest's bytes so far in their cell. -/
noncomputable def xhEnc (g : ℕ) : E :=
  if g < 16 then eOfNat192 ((xhD pk m sig).toNat % 2 ^ (8 * (g + 1)))
  else eOfNat192 ((xhD pk m sig).toNat / 2 ^ 128 % 2 ^ (8 * (g - 15)))

/-- The path's sibling at level `l`. -/
def xhSib (l : ℕ) : HashSig.Digest :=
  if h : l < LeanXmss.logLifetime then sig.authenticationPath ⟨l, h⟩ else 0

/-- The randomizer's bytes. -/
def xhRand : List UInt8 := HashSig.littleEndianBytes 18 sig.randomizer

/-- The range check of `g^a` under `g^255`: its complement, then the words memory holds at both. -/
def rangeW (rd : Reader) (a j : ℕ) : E :=
  if j = 0 then gen ^ (255 - a) else if j = 1 then memWord rd a else memWord rd (255 - a)

/-- The words the one-time key's T cell reads: the claim's cells and the index's shifts. -/
def xhIdxVal : XName → E
  | .c i => (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).getD i 0
  | .his w => eOfNat (sig.leafIndex.val / 2 ^ (8 * w))
  | _ => 0

/-- The claim's hint (`lx_claim`), entry by entry. -/
noncomputable def xhHint (i : ℕ) : E :=
  (Prover.lxClaimHint (Node.LeanXmssClaim.cells (pk.toPublicKey, m))).getD i 0

/-- The state `canonical_claim`'s rows `V1` and `Q1` read. -/
noncomputable def xhCanonIn : KeccakState :=
  (keccakInput (.mk { val := true, outAll := true }) (cellsOf (canonV1 (xhHint pk m)))).getD
    (Vector.replicate 25 0)

/-- The states the value reads `A` and `B` read. -/
noncomputable def xhCanonA : KeccakState :=
  (keccakInput (.mk { val := true }) (cellsOf (lxCanonA (xhHint pk m)))).getD (Vector.replicate 25 0)
noncomputable def xhCanonB : KeccakState :=
  (keccakInput (.mk { val := true }) (cellsOf (lxCanonB (xhHint pk m)))).getD (Vector.replicate 25 0)

/-- The one-time key's input cells: `EP0`, its T cell, its grid. -/
noncomputable def xhKeyP : List E :=
  (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).getD 0 0 :: xTpk.eval (xhIdxVal pk m sig) ::
    (List.range 83).map (honestGrid (xhValues pk m sig))

end Honest

/-- **The names' honest words** for the key `pk`, the message `m` and the signature `sig`, over the
memory `rd`, with the byte table at `bb` and the claim at `p`. -/
noncomputable def xHonest (rd : Reader) (bb p : E) (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields) : XName → E
  | .signer => p
  | .bb => bb
  | .c i => xhHint pk m i
  | .cst j => if h : j < 13 then cellsOfState (keccakF1600 (xhCanonIn pk m)) false ⟨j, h⟩ else 0
  | .spare j => cellsOfState (keccakF1600 (if j = 0 then xhCanonA pk m else xhCanonB pk m)) false 0
  | .his w => eOfNat (sig.leafIndex.val / 2 ^ (8 * w))
  | .win w => gen ^ xhWin sig w
  | .rcw w j => rangeW rd (xhWin sig w) j
  | .edge j => (xhGrid pk m sig).2.getD j 0
  | .st k => (xhGrid pk m sig).1.getD (k - 1) 0
  | .rand j => (Prover.randomizerHint (xhRand sig)).getD j 0
  | .rcr j k => rangeW rd ((xhRand sig).getD (16 + j) 0).toNat k
  | .rbyte j => word ((xhRand sig).getD (16 + j) 0).toNat 0
  | .dig j => if j = 0 then xhEnc pk m sig 15 else xhEnc pk m sig 17
  | .grp g => gen ^ xhByte pk m sig g
  | .rc g j => rangeW rd (xhByte pk m sig g) j
  | .start k => (valueCells (xhChainAt pk m sig (k / 2) 0)).getD (k % 2) 0
  | .cv i v u => if v = xhByte pk m sig (i / 4) then
      (valueCells (xhChainAt pk m sig i (u / 2))).getD (u % 2) 0 else 0
  | .prod g => gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (xhByte pk m sig j)
  | .encd g => xhEnc pk m sig g
  | .state j => keyStates (xhKeyP pk m sig) j
  | .cur k => (valueCells (xhNode pk m sig (k / 2))).getD (k % 2) 0
  | .sib k => (valueCells (xhSib sig (k / 2))).getD (k % 2) 0
  | .q k => (Prover.lxQ sig.leafIndex.val).getD k 0
  | _ => 0

/-- A list read entry by entry. -/
theorem map_getD_range {α : Type} (l : List α) (d : α) {n : ℕ} (hn : l.length = n) :
    (List.range n).map (fun i => l.getD i d) = l := by
  subst hn
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-! ## The index -/

section Index

variable {ρ : XName → E} {idx : ℕ}

/-- **The index pins**: `his[w]` as arm `xhWin w` of window `w` writes it, from the index's
shifts. -/
theorem hisTerm_eval (hi : idx < 2 ^ 32) (hhis : ∀ k, ρ (.his k) = eOfNat (idx / 2 ^ (8 * k))) {w : ℕ}
    (hw : w < 4) : (hisTerm w (idx / 2 ^ (8 * w) % 256)).eval ρ = ρ (.his w) := by
  have hk : idx / 2 ^ (8 * w) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [hhis]
  unfold hisTerm
  split
  · rename_i h3
    subst h3
    simp only [Tm.eval, word_eOfNat]
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by norm_num; omega))]
  · have hd : idx / 2 ^ (8 * w) = 2 ^ 8 * (idx / 2 ^ (8 * (w + 1))) + idx / 2 ^ (8 * w) % 256 := by
      rw [show 8 * (w + 1) = 8 * w + 8 by ring, pow_add, ← Nat.div_div_eq_div_mul]
      omega
    have hq : idx / 2 ^ (8 * (w + 1)) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hi
    have hmul : eOfNat (idx / 2 ^ (8 * (w + 1))) * word (2 ^ 8) 0 = eOfNat (2 ^ 8 * (idx / 2 ^ (8 * (w + 1)))) := by
      rw [word_eOfNat, mul_comm, eOfNat_two_pow_mul (by omega)]
    split
    · rename_i h0
      simp only [Tm.eval, hhis]
      rw [hmul, hd, h0]
      rfl
    · simp only [Tm.eval, hhis]
      rw [hmul, word_eOfNat, eOfNat_add_of_lt (by omega), ← hd]

/-- **The Q cells**: window `m + 1`'s part of node `z + 1`'s address word below it, as its arm pins
it. -/
theorem lxQ_getD (idx : ℕ) {m z : ℕ} (hm : m < 3) (hz : z < 8) :
    (Prover.lxQ idx).getD (8 * m + z) 0 =
      word (beWordN (idx / 2 ^ (8 * (m + 1)) % 256) (8 * (m + 1)) (z + 1)) 0 := by
  show ((List.range 3).flatMap fun m ↦
    Prover.windowQ idx ((2 ^ 8 - 1) * 2 ^ (8 * (m + 1))) 8).getD (8 * m + z) 0 = _
  rw [getD_flatMap_range _ (fun _ => by simp [Prover.windowQ]) 0 hm hz, windowQ_getD _ _ _ _ hz]

end Index

/-! ## Range checks -/

/-- `g^147`, the target sum. -/
theorem xTargetW_eq : xTargetW = gen ^ 147 := by
  rw [gen_pow_eq_ofK, ← gpowK_eq (by decide)]
  have h : gpowK 147 = K.ofBits 170393600 := by decide +kernel
  rw [h]
  rfl

/-- `g^255`, an 8-bit dispatch's bound. -/
theorem xBound_eq : xBound = ofK (addressOfIndex 255) := by
  rw [← gpowK_eq (by decide)]
  have h : gpowK 255 = K.ofBits 9223372036854810629 := by decide +kernel
  rw [h]
  rfl

/-- **An 8-bit range check at the honest witnesses.** -/
theorem rangeW_sat {rd : Reader} {ρ : XName → E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    {a : ℕ} (ha : a < 256) {x y t1 t2 : XName} (hx : ρ x = gen ^ a) (hy : ρ y = rangeW rd a 0)
    (h1 : ρ t1 = rangeW rd a 1) (h2 : ρ t2 = rangeW rd a 2) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) (.const xBound)) := by
  have hy : ρ y = gen ^ (255 - a) := by simpa [rangeW] using hy
  have h1 : ρ t1 = memWord rd a := by simpa [rangeW] using h1
  have h2 : ρ t2 = memWord rd (255 - a) := by simpa [rangeW] using h2
  refine range_honest (a := a) (n := 255) (by omega) (hm a ha) (hm _ (by omega)) ?_ ?_ h1 h2 xBound_eq
  · rw [Tm.eval, hx, gen_pow_eq_ofK]
  · rw [Tm.eval, hy, gen_pow_eq_ofK]

/-! ## The codeword -/

section Codeword

/-- **The product after group `g`** in arm `v`, given the one before. -/
theorem prodTerm_eval {ρ : XName → E} {f : ℕ → ℕ} {g : ℕ}
    (hp : 0 < g → ρ (.prod (g - 1)) = gen ^ ∑ j ∈ Finset.range g, digitSum4 (f j)) :
    (prodTerm g (f g)).eval ρ = gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (f j) := by
  have h12 := digitSum4_le (f g)
  unfold prodTerm
  split
  · rename_i h0
    subst h0
    simp [Tm.eval, word_two_pow (show digitSum4 (f 0) < 64 by omega)]
  · rename_i h0
    simp only [Tm.eval, hp (Nat.pos_of_ne_zero h0), word_two_pow (show digitSum4 (f g) < 64 by omega),
      ← pow_add, Finset.sum_range_succ]

/-- The encoding constant of byte `v`, as a 128-bit number. -/
theorem encConst_eq {g v : ℕ} (hv : v < 256) : encConst g v = eOfNat192 (v * 2 ^ (8 * (g % 16))) := by
  have hg := Nat.mod_lt g (show 0 < 16 by norm_num)
  unfold encConst
  split
  · rename_i h8
    rw [word_eOfNat, eOfNat192_of_lt]
    calc v * 2 ^ (8 * (g % 16)) < 2 ^ 8 * 2 ^ (8 * (g % 16)) := by
          exact Nat.mul_lt_mul_of_pos_right (by norm_num; omega) (by positivity)
      _ = 2 ^ (8 + 8 * (g % 16)) := by rw [pow_add]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rename_i h8
    have e : v * 2 ^ (8 * (g % 16)) = 2 ^ 64 * (v * 2 ^ (8 * (g % 16 - 8))) := by
      rw [show 8 * (g % 16) = 64 + 8 * (g % 16 - 8) by omega, pow_add]
      ring
    have hX : v * 2 ^ (8 * (g % 16 - 8)) < 2 ^ 64 := by
      calc v * 2 ^ (8 * (g % 16 - 8)) < 2 ^ 8 * 2 ^ (8 * (g % 16 - 8)) := by
            exact Nat.mul_lt_mul_of_pos_right (by norm_num; omega) (by positivity)
        _ = 2 ^ (8 + 8 * (g % 16 - 8)) := by rw [pow_add]
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e, eOfNat192_two_pow_64_mul hX]
    rfl

/-- Adding byte `g` of `n` at its place to `n`'s bytes below it. -/
theorem eOfNat192_mod_succ (n g : ℕ) :
    eOfNat192 (n % 2 ^ (8 * g)) + eOfNat192 (n / 2 ^ (8 * g) % 256 * 2 ^ (8 * g)) =
      eOfNat192 (n % 2 ^ (8 * (g + 1))) := by
  have hr : n % 2 ^ (8 * g) < 2 ^ (8 * g) := Nat.mod_lt _ (by positivity)
  rw [add_comm, ← eOfNat192_xor, mul_comm, two_pow_mul_xor hr]
  congr 1
  rw [show 8 * (g + 1) = 8 * g + 8 by ring, pow_add, Nat.mod_mul]
  ring_nf

variable {rd : Reader} {bb p : E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields}

theorem xhByte_lt (g : ℕ) : xhByte pk m sig g < 256 := Nat.mod_lt _ (by norm_num)

/-- **A group's product** in the arm its byte takes. -/
theorem xh_prodTerm (g : ℕ) :
    (prodTerm g (xhByte pk m sig g)).eval (xHonest rd bb p pk m sig) = xHonest rd bb p pk m sig (.prod g) :=
  prodTerm_eval (f := xhByte pk m sig) fun hg => by
    show gen ^ _ = _
    rw [Nat.sub_add_cancel hg]

/-- **A group's encoding** in the arm its byte takes. -/
theorem xh_encTerm {g : ℕ} (hg : g < 18) :
    (encTerm g (xhByte pk m sig g)).eval (xHonest rd bb p pk m sig) = xhEnc pk m sig g := by
  have hb := xhByte_lt (pk := pk) (m := m) (sig := sig) g
  have key : 0 < g → g ≠ 16 →
      xhEnc pk m sig (g - 1) + eOfNat192 (xhByte pk m sig g * 2 ^ (8 * (g % 16))) = xhEnc pk m sig g := by
    intro h0 h16
    by_cases hl : g < 16
    · have e := eOfNat192_mod_succ (xhD pk m sig).toNat g
      simp only [xhEnc, show g - 1 < 16 by omega, hl, ↓reduceIte, Nat.sub_add_cancel h0,
        Nat.mod_eq_of_lt hl, xhByte]
      exact e
    · obtain rfl : g = 17 := by omega
      have e := eOfNat192_mod_succ ((xhD pk m sig).toNat / 2 ^ 128) 1
      simp only [xhEnc, xhByte]
      norm_num [Nat.div_div_eq_div_mul] at e ⊢
      exact e
  unfold encTerm
  split
  · rename_i h
    simp only [Tm.eval, encConst_eq hb]
    rcases h with rfl | rfl <;> simp [xhEnc, xhByte]
  · rename_i h
    have hprev : xHonest rd bb p pk m sig (.encd (g - 1)) = xhEnc pk m sig (g - 1) := rfl
    have key := key (by omega) (by omega)
    split
    · rename_i h0
      simp only [Tm.eval, hprev]
      rw [← key, h0, Nat.zero_mul, eOfNat192_zero, add_zero]
    · simp only [Tm.eval, hprev, encConst_eq hb, key]

end Codeword

/-! ## The path -/

section Path

variable {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message} {sig : LeanXmss.SignatureFields}

/-- **Node `z + 1` of the path** hashes node `z` and the sibling at level `z`, ordered by the index's
bit `z`. -/
theorem xhNode_succ {z : ℕ} (hz : z < LeanXmss.logLifetime) :
    xhNode pk m sig (z + 1) = Id.run (LeanXmss.Verification.tweakableHash (m := Id) keccakF1600 pk.parameter
      (.node (z + 1) (sig.leafIndex.val / 2 ^ (z + 1)))
      (if sig.leafIndex.val.testBit z then
        HashSig.OverPermutation.nodePayload (sig.authenticationPath ⟨z, hz⟩) (xhNode pk m sig z)
      else HashSig.OverPermutation.nodePayload (xhNode pk m sig z) (sig.authenticationPath ⟨z, hz⟩))) :=
  treeFold_succ _ _ _ hz _

/-- **The root**: a verifying signature's path reaches the key's root. -/
theorem xhNode_root (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    xhNode pk m sig LeanXmss.logLifetime = pk.root :=
  ((xmss_verifyFields_iff pk m sig).mp hv).2

end Path

/-! ## The commands without a hash -/

section Plain

variable {rd : Reader} {bb p : E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields}

/-- **Arm `xhWin w` of window `w` pins `his[w]`.** -/
theorem xh_his {w : ℕ} (hw : w < 4) :
    (hisTerm w (xhWin sig w)).eval (xHonest rd bb p pk m sig) = xHonest rd bb p pk m sig (.his w) :=
  hisTerm_eval sig.leafIndex.isLt (fun _ => rfl) hw

/-- **Arm `xhWin w` of window `w ≥ 1` pins its Q cells.** -/
theorem xh_q {w s : ℕ} (hw1 : 1 ≤ w) (hw : w < 4) (hs1 : 1 ≤ s) (hs : s ≤ 8) :
    xHonest rd bb p pk m sig (.q (8 * (w - 1) + s - 1)) = word (beWordN (xhWin sig w) (8 * w) s) 0 := by
  have e := lxQ_getD sig.leafIndex.val (m := w - 1) (z := s - 1) (by omega) (by omega)
  rw [show 8 * (w - 1) + (s - 1) = 8 * (w - 1) + s - 1 by omega, Nat.sub_add_cancel hw1,
    Nat.sub_add_cancel hs1] at e
  exact e

/-- **The grid's edges are in `K`.** -/
theorem xh_edge_inK (j : ℕ) : IsInK (xHonest rd bb p pk m sig (.edge j)) := by
  have hall : ∀ x ∈ (xhGrid pk m sig).2, IsInK x := by
    intro x hx
    simp only [xhGrid, Prover.keyGrid] at hx
    split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> exact ofK_isInK _
  have h : ∀ j, IsInK ((xhGrid pk m sig).2.getD j 0) := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases e : (xhGrid pk m sig).2[j]? with
    | none => exact (isInK_iff _).mpr ⟨0, ofK_zero.symm⟩
    | some x => exact hall x (List.mem_of_getElem? e)
  exact h j

theorem xh_edges_inK :
    Cmd.Sat rd (xHonest rd bb p pk m sig) (.inK (.v (.edge 0)) (.v (.edge 1))) :=
  ⟨xh_edge_inK 0, xh_edge_inK 1⟩

/-- `R`'s byte `16 + j` in the exponent, as `lx_rand` hints it. -/
theorem xh_rand_succ {j : ℕ} (hj : j < 2) :
    xHonest rd bb p pk m sig (.rand (1 + j)) = gen ^ ((xhRand sig).getD (16 + j) 0).toNat := by
  rcases j with _ | _ | j
  · rfl
  · rfl
  · omega

theorem xh_rand1 : xHonest rd bb p pk m sig (.rand 1) = gen ^ ((xhRand sig).getD 16 0).toNat := rfl

theorem xh_rand2 : xHonest rd bb p pk m sig (.rand 2) = gen ^ ((xhRand sig).getD 17 0).toNat := rfl

/-- **`R`'s last two bytes**: each range checked and read from the byte table. -/
theorem xh_randByte (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (hb : ByteBits rd bb)
    {j : ℕ} (hj : j < 2) : Cmd.SatList rd (xHonest rd bb p pk m sig) (xRandByte j) := by
  have hv : ((xhRand sig).getD (16 + j) 0).toNat < 256 := UInt8.toNat_lt _
  have hr : xHonest rd bb p pk m sig (.rand (1 + j)) = gen ^ ((xhRand sig).getD (16 + j) 0).toNat := by
    rcases j with _ | _ | j
    · rfl
    · rfl
    · omega
  refine ⟨rangeW_sat hm hv hr rfl rfl rfl, ?_, trivial⟩
  show LoadHolds rd (bb * xHonest rd bb p pk m sig (.rand (1 + j))) 0 (word _ 0)
  rw [hr, gen_pow_eq_ofK]
  exact loadHolds_mul_gen (hb _ hv)

/-- **A group's range check.** -/
theorem xh_groupRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (g : ℕ) :
    Cmd.Sat rd (xHonest rd bb p pk m sig) (xGroupRange g) :=
  rangeW_sat hm (xhByte_lt g) rfl rfl rfl rfl

/-- **A window's range check.** -/
theorem xh_windowRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (w : ℕ) :
    Cmd.Sat rd (xHonest rd bb p pk m sig)
      (.range (.v (.win w)) (.v (.rcw w 0)) (.v (.rcw w 1)) (.v (.rcw w 2)) (.const xBound)) :=
  rangeW_sat hm (Nat.mod_lt _ (by norm_num)) rfl rfl rfl rfl

/-! ### The canonical claim -/

/-- **The cells the check hashes are the claim's** at the honest words (`lx_canon_complete`). -/
theorem xh_cs : xClaimCells.map (Tm.eval (xHonest rd bb p pk m sig)) = Node.LeanXmssClaim.cells (pk.toPublicKey, m) :=
  (lx_canon_complete (pk.toPublicKey, m) (c := xhHint pk m) fun _ => rfl).2.2.2.2.2.2

/-- `canonical_claim`'s output at the honest words: the cells of Keccak-f of the state `s` its rows read. -/
theorem xh_cst {s : KeccakState} (hs : xhCanonIn pk m = s) (c : Fin 13) :
    (((List.range 13).map xCst).map (Tm.eval (xHonest rd bb p pk m sig))).getD c.val 0 =
      cellsOfState (keccakF1600 s) false c := by
  subst hs
  fin_cases c <;> rfl

/-- **`canonical_claim`'s rows, the value reads and the rebuilt cells at the honest words.** -/
theorem xh_canon :
    Cmd.SatList rd (xHonest rd bb p pk m sig) xCanon ∧ Cmd.SatList rd (xHonest rd bb p pk m sig) xPieces := by
  obtain ⟨⟨s, hV, hQ⟩, ⟨sA, hA⟩, ⟨sB, hB⟩, h4, h5, h7, -⟩ :=
    lx_canon_complete (pk.toPublicKey, m) (c := xhHint pk m) fun _ => rfl
  have hin : xhCanonIn pk m = s := by rw [xhCanonIn, hV]; rfl
  have hinA : xhCanonA pk m = sA := by rw [xhCanonA, hA]; rfl
  have hinB : xhCanonB pk m = sB := by rw [xhCanonB, hB]; rfl
  have hone : ∀ {t : KeccakState} {j : ℕ}, (if j = 0 then xhCanonA pk m else xhCanonB pk m) = t →
      ∀ c : Fin 13, c.val < 1 → [xHonest rd bb p pk m sig (.spare j)].getD c.val 0 = cellsOfState (keccakF1600 t) false c := by
    intro t j ht c hc
    obtain ⟨_ | n, hn⟩ := c
    · rw [← ht]; rfl
    · exact absurd (show n + 1 < 1 from hc) (by omega)
  refine ⟨⟨keccak_sat rfl rfl ⟨s, hV, fun c _ => xh_cst hin c⟩, keccak_sat rfl rfl ⟨s, hQ, fun c _ => xh_cst hin c⟩,
    h4, trivial⟩, ⟨keccak_sat rfl rfl ⟨sA, hA, hone (j := 0) hinA⟩, keccak_sat rfl rfl ⟨sB, hB, hone (j := 1) hinB⟩,
    h5, h7, trivial⟩⟩

end Plain

/-! ## The path's rows -/

section Rows

variable {rd : Reader} {bb p : E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields}

/-! ### Top limbs -/

theorem word_limb2 (a b : ℕ) : (word a b).limb 2 = 0 := rfl

theorem xh_c_top (i : ℕ) : (xHonest rd bb p pk m sig (.c i)).limb 2 = 0 := lx_hint_limb2 _ i

theorem xh_cur_top (k : ℕ) : (xHonest rd bb p pk m sig (.cur k)).limb 2 = 0 := bytesCells_limb2 _ _

theorem xh_sib_top (k : ℕ) : (xHonest rd bb p pk m sig (.sib k)).limb 2 = 0 := bytesCells_limb2 _ _

theorem xh_start_top (k : ℕ) : (xHonest rd bb p pk m sig (.start k)).limb 2 = 0 := bytesCells_limb2 _ _

theorem xh_cv_top (i v u : ℕ) : (xHonest rd bb p pk m sig (.cv i v u)).limb 2 = 0 := by
  simp only [xHonest]
  split
  · exact bytesCells_limb2 _ _
  · exact limb_zero 2

theorem xh_st_top (k : ℕ) : (xHonest rd bb p pk m sig (.st k)).limb 2 = 0 := by
  simp only [xHonest, xhGrid, Prover.keyGrid]
  exact map_getD_limb2 (fun _ ↦ rfl) _ _

theorem xTt_top : (xTt.eval (xHonest rd bb p pk m sig)).limb 2 = 0 := by
  simp only [xTt, Tm.eval, limb_add]
  rw [xh_c_top, word_limb2, add_zero]

theorem xh_enc_top {g : ℕ} (hg : g < 18) : (xhEnc pk m sig g).limb 2 = 0 := by
  unfold xhEnc
  split
  · rw [eOfNat192, Value.ofLimbs_limb2, Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl
  · rw [eOfNat192, Value.ofLimbs_limb2, Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl

/-- The index is its windows. -/
theorem idx_windows {idx : ℕ} (h : idx < 2 ^ 32) :
    idx / 2 ^ (8 * 0) % 256 + 2 ^ 8 * (idx / 2 ^ (8 * 1) % 256) + 2 ^ 16 * (idx / 2 ^ (8 * 2) % 256) +
      2 ^ 24 * (idx / 2 ^ (8 * 3) % 256) = idx := by
  norm_num
  omega

/-- **The honest slots**: a path slot and a sibling slot are canonical slots holding their value. -/
theorem xh_curSlot (z : ℕ) :
    slotValue (xHonest rd bb p pk m sig (.cur (2 * z))) (xHonest rd bb p pk m sig (.cur (2 * z + 1))) =
      HashSig.littleEndianBytes 18 (xhNode pk m sig z) ∧ SlotTail (xHonest rd bb p pk m sig (.cur (2 * z + 1))) := by
  have e0 : 2 * z / 2 = z := by omega
  have e1 : (2 * z + 1) / 2 = z := by omega
  have f0 : 2 * z % 2 = 0 := by omega
  have f1 : (2 * z + 1) % 2 = 1 := by omega
  simp only [xHonest, e0, e1, f0, f1]
  exact valueCells_slot _

theorem xh_sibSlot (l : ℕ) :
    slotValue (xHonest rd bb p pk m sig (.sib (2 * l))) (xHonest rd bb p pk m sig (.sib (2 * l + 1))) =
      HashSig.littleEndianBytes 18 (xhSib sig l) ∧ SlotTail (xHonest rd bb p pk m sig (.sib (2 * l + 1))) := by
  have e0 : 2 * l / 2 = l := by omega
  have e1 : (2 * l + 1) / 2 = l := by omega
  have f0 : 2 * l % 2 = 0 := by omega
  have f1 : (2 * l + 1) % 2 = 1 := by omega
  simp only [xHonest, e0, e1, f0, f1]
  exact valueCells_slot _

/-- **A node's row at the honest words**, in the arm its window takes: given the prefixes of the
nodes' rows and, for the root, the claim's cells holding the key's root. -/
theorem xh_node
    (hpre : ∀ z j, z < 256 → j < 2 ^ 32 →
      thPre (xHonest rd bb p pk m sig (.c 0)) (xTt.eval (xHonest rd bb p pk m sig)) (word (z * 2 ^ 24 + be32 j) 0) =
        HashSig.littleEndianBytes 18 pk.parameter ++ HashSig.address 0 0 2 0 z j)
    (hroot : placedBytes 2 (xHonest rd bb p pk m sig (.c 3)) (xHonest rd bb p pk m sig (.c 4)) =
      HashSig.littleEndianBytes 18 pk.root)
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {w s : ℕ} (hw : w < 4) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    Cmd.Sat rd (xHonest rd bb p pk m sig) (xNode w (xhWin sig w) s) := by
  have hidx : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  set z := 8 * w + s with hz
  have hz1 : 1 ≤ z := by omega
  have hz32 : z ≤ 32 := by omega
  -- the address word
  have ha := xNodeAddr_eval (ρ := xHonest rd bb p pk m sig) (k := xhWin sig) (fun _ _ => Nat.mod_lt _ (by norm_num))
    (fun _ h1 h4 _ hs1 hs8 => xh_q h1 h4 hs1 hs8) hw h1 h8
  rw [show xhWin sig 0 + 2 ^ 8 * xhWin sig 1 + 2 ^ 16 * xhWin sig 2 + 2 ^ 24 * xhWin sig 3 = sig.leafIndex.val from
    idx_windows hidx] at ha
  have hj : sig.leafIndex.val / 2 ^ z < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  have hpz := hpre z _ (by omega) hj
  rw [← ha] at hpz
  -- the node's value
  obtain ⟨hc, htc⟩ := xh_curSlot (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (sig := sig) (z - 1)
  obtain ⟨hs, hts⟩ := xh_sibSlot (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (sig := sig) (z - 1)
  have hlt : z - 1 < LeanXmss.logLifetime := by show z - 1 < 32; omega
  have hnode := xhNode_succ (pk := pk) (m := m) (sig := sig) hlt
  rw [Nat.sub_add_cancel hz1] at hnode
  have hsib : xhSib sig (z - 1) = sig.authenticationPath ⟨z - 1, hlt⟩ := by
    simp [xhSib, hlt]
  have hbit := windowBit (n := sig.leafIndex.val) (w := w) (j := s - 1) (by omega)
  rw [show 8 * w + (s - 1) = z - 1 by omega] at hbit
  have hlen : ∀ (x : List UInt8), x.length = 36 → (thPre (xHonest rd bb p pk m sig (.c 0))
      (xTt.eval (xHonest rd bb p pk m sig)) ((xNodeAddr w (xhWin sig w) s).eval (xHonest rd bb p pk m sig)) ++ x).length < 136 := by
    intro x hx
    rw [hpz]
    simp [hx, HashSig.littleEndianBytes, HashSig.address, HashSig.bigEndian]
  have hval : ∀ (x : List UInt8), x.length = 36 →
      kstep (thPre (xHonest rd bb p pk m sig (.c 0)) (xTt.eval (xHonest rd bb p pk m sig))
        ((xNodeAddr w (xhWin sig w) s).eval (xHonest rd bb p pk m sig))) x =
      HashSig.littleEndianBytes 18 (Id.run (LeanXmss.th (m := Id) keccakF1600 pk.parameter
        (HashSig.address 0 0 2 0 z (sig.leafIndex.val / 2 ^ z)) x)) :=
    fun x hx => kstep_th _ _ x hpz (hlen x hx)
  have hl36 : (HashSig.littleEndianBytes 18 (xhNode pk m sig (z - 1)) ++
      HashSig.littleEndianBytes 18 (xhSib sig (z - 1))).length = 36 := by simp [HashSig.littleEndianBytes]
  have hl36' : (HashSig.littleEndianBytes 18 (xhSib sig (z - 1)) ++
      HashSig.littleEndianBytes 18 (xhNode pk m sig (z - 1))).length = 36 := by simp [HashSig.littleEndianBytes]
  have hah : ((xNodeAddr w (xhWin sig w) s).eval (xHonest rd bb p pk m sig)).limb 1 = 0 := by
    rw [ha]
    simp [word, K.ofBits_zero]
  have hat : ((xNodeAddr w (xhWin sig w) s).eval (xHonest rd bb p pk m sig)).limb 2 = 0 := by
    rw [ha, word_limb2]
  have e2 : 2 * z - 2 = 2 * (z - 1) := by omega
  have e1 : 2 * z - 1 = 2 * (z - 1) + 1 := by omega
  -- the node's value, its children in either order
  have hnz : ∀ (bit : Bool), sig.leafIndex.val.testBit (z - 1) = bit →
      HashSig.littleEndianBytes 18 (Id.run (LeanXmss.th (m := Id) keccakF1600 pk.parameter
        (HashSig.address 0 0 2 0 z (sig.leafIndex.val / 2 ^ z))
        (if bit then HashSig.littleEndianBytes 18 (xhSib sig (z - 1)) ++
            HashSig.littleEndianBytes 18 (xhNode pk m sig (z - 1))
          else HashSig.littleEndianBytes 18 (xhNode pk m sig (z - 1)) ++
            HashSig.littleEndianBytes 18 (xhSib sig (z - 1))))) =
      HashSig.littleEndianBytes 18 (xhNode pk m sig z) := by
    intro bit hb
    rw [hnode, hb, hsib]
    cases bit <;> rfl
  -- the written cells hold the node's value
  have hw2 : (if z = 32 then placedBytes 2 (xHonest rd bb p pk m sig (.c 3)) (xHonest rd bb p pk m sig (.c 4))
      else placedBytes 0 (xHonest rd bb p pk m sig (.cur (2 * z))) (xHonest rd bb p pk m sig (.cur (2 * z + 1)))) =
      HashSig.littleEndianBytes 18 (xhNode pk m sig z) := by
    split
    · rename_i h32
      rw [hroot, h32, ← xhNode_root hv]
      rfl
    · exact (xh_curSlot z).1
  unfold xNode
  simp only [← hz]
  by_cases hb : xhWin sig w / 2 ^ (s - 1) % 2 = 0
  · have hbit' : sig.leafIndex.val.testBit (z - 1) = false := hbit.mp hb
    have hp : ∀ (o0 o1 : Tm XName) (c : Fin 8),
        placedBytes c (o0.eval (xHonest rd bb p pk m sig)) (o1.eval (xHonest rd bb p pk m sig)) =
          HashSig.littleEndianBytes 18 (xhNode pk m sig z) →
        (o0.eval (xHonest rd bb p pk m sig)).limb 2 = 0 → (o1.eval (xHonest rd bb p pk m sig)).limb 2 = 0 →
        (Cmd.keccak (thIns (.v (.c 0)) xTt (xNodeAddr w (xhWin sig w) s) ntTail
          [.v (.cur (2 * z - 2)), .v (.cur (2 * z - 1))] [.v (.sib (2 * z - 2)), .v (.sib (2 * z - 1))])
          [o0, o1] (thFlags c)).Sat rd (xHonest rd bb p pk m sig) := by
      intro o0 o1 c ho ho0 ho1
      refine th_two_sat_of hah (by simpa [Tm.eval, e1] using htc) (by simpa [Tm.eval, e1] using hts) ?_
        (thWords_tops (xh_c_top 0) xTt_top hat rfl rfl rfl rfl (xh_cur_top _) (xh_cur_top _) (xh_sib_top _)
          (xh_sib_top _)) ho0 ho1
      simp only [Tm.eval, e1, e2, hc, hs]
      rw [ho, hval _ hl36, ← hnz false hbit']
      rfl
    simp only [hb, ↓reduceIte]
    split
    · rename_i h32
      exact hp _ _ 2 (by simpa [Tm.eval, h32] using hw2) (xh_c_top 3) (xh_c_top 4)
    · rename_i h32
      exact hp _ _ 0 (by simpa [Tm.eval, h32, slotValue] using hw2) (xh_cur_top _) (xh_cur_top _)
  · have hbit' : sig.leafIndex.val.testBit (z - 1) = true := by
      cases h : sig.leafIndex.val.testBit (z - 1)
      · exact absurd (hbit.mpr h) hb
      · rfl
    have hp : ∀ (o0 o1 : Tm XName) (c : Fin 8),
        placedBytes c (o0.eval (xHonest rd bb p pk m sig)) (o1.eval (xHonest rd bb p pk m sig)) =
          HashSig.littleEndianBytes 18 (xhNode pk m sig z) →
        (o0.eval (xHonest rd bb p pk m sig)).limb 2 = 0 → (o1.eval (xHonest rd bb p pk m sig)).limb 2 = 0 →
        (Cmd.keccak (thIns (.v (.c 0)) xTt (xNodeAddr w (xhWin sig w) s) ntTail
          [.v (.sib (2 * z - 2)), .v (.sib (2 * z - 1))] [.v (.cur (2 * z - 2)), .v (.cur (2 * z - 1))])
          [o0, o1] (thFlags c)).Sat rd (xHonest rd bb p pk m sig) := by
      intro o0 o1 c ho ho0 ho1
      refine th_two_sat_of hah (by simpa [Tm.eval, e1] using hts) (by simpa [Tm.eval, e1] using htc) ?_
        (thWords_tops (xh_c_top 0) xTt_top hat rfl rfl rfl rfl (xh_sib_top _) (xh_sib_top _) (xh_cur_top _)
          (xh_cur_top _)) ho0 ho1
      simp only [Tm.eval, e1, e2, hc, hs]
      rw [ho, hval _ hl36', ← hnz true hbit']
      rfl
    simp only [hb, ↓reduceIte]
    split
    · rename_i h32
      exact hp _ _ 2 (by simpa [Tm.eval, h32] using hw2) (xh_c_top 3) (xh_c_top 4)
    · rename_i h32
      exact hp _ _ 0 (by simpa [Tm.eval, h32, slotValue] using hw2) (xh_cur_top _) (xh_cur_top _)

/-- The honest chain slot pair `k` on the arm its group takes: the value `k` steps past the digit,
the start at `k = 0`. -/
theorem xh_cvSlot {i : ℕ} (k : ℕ) :
    slotValue ((xSlot i (xhByte pk m sig (i / 4)) (2 * k)).eval (xHonest rd bb p pk m sig))
        ((xSlot i (xhByte pk m sig (i / 4)) (2 * k + 1)).eval (xHonest rd bb p pk m sig)) =
      HashSig.littleEndianBytes 18 (xhChainAt pk m sig i k) ∧
      SlotTail ((xSlot i (xhByte pk m sig (i / 4)) (2 * k + 1)).eval (xHonest rd bb p pk m sig)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [xSlot, Nat.mul_zero, Nat.zero_add, Nat.add_zero, show (0 : ℕ) < 2 by omega,
      show (1 : ℕ) < 2 by omega, ↓reduceIte, Tm.eval, xHonest, show 2 * i / 2 = i by omega,
      show (2 * i + 1) / 2 = i by omega, show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega]
    exact valueCells_slot _
  · simp only [xSlot, show ¬ 2 * k < 2 by omega, show ¬ 2 * k + 1 < 2 by omega, ↓reduceIte, Tm.eval, xHonest,
      show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega,
      show (2 * k + 1) % 2 = 1 by omega]
    exact valueCells_slot _

/-- Chain `i`'s end is its value walked from its digit to the top. -/
theorem xh_tip {i : ℕ} (hi : i < LeanXmss.chainCount) :
    xmssTip pk.parameter sig (xhD pk m sig) ⟨i, hi⟩ = xhChainAt pk m sig i (3 - xhDigit pk m sig i) := by
  have hd : (HashSig.digestDigits (xhD pk m sig) (⟨i, hi⟩ : Fin LeanXmss.chainCount)).val = xhDigit pk m sig i :=
    digestDigits_val (xhD pk m sig) hi
  simp only [xmssTip, LeanXmss.Verification.recoverChain, xhChainAt, hi, ↓reduceDIte]
  rw [hd]
  rfl

/-! ## The grid -/

theorem length_flatMap_const {α β : Type} {k : ℕ} (F : α → List β) (hF : ∀ a, (F a).length = k) :
    ∀ l : List α, (l.flatMap F).length = k * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_const F hF l, hF, List.length_cons]
    ring

/-- Chunk `i` of equal-length chunks. -/
theorem drop_take_flatMap_const {α β : Type} {k : ℕ} (F : α → List β) (hF : ∀ a, (F a).length = k) :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), ((l.flatMap F).drop (k * i)).take k = F l[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [hF]),
      List.take_of_length_le (by rw [hF])]
    rfl
  | a :: l, i + 1, hi => by
    rw [List.flatMap_cons, show k * (i + 1) = (F a).length + k * i by rw [hF]; ring, ← List.drop_drop,
      List.drop_left]
    exact drop_take_flatMap_const F hF l (by simpa using hi)

theorem length_xhValues : (xhValues pk m sig).length = 18 * 72 :=
  length_flatMap_const _ (fun _ => by simp [HashSig.littleEndianBytes]) _

/-- `y`, the guest's `Y_TOWER`. -/
theorem wordN_yTower : wordN 18446744073709551616 = y := by
  rw [wordN, y_eq, show 18446744073709551616 % 2 ^ 64 = 0 by norm_num,
    show 18446744073709551616 / 2 ^ 64 = 1 by norm_num, word, K.ofBits_zero, K.ofBits_one]

/-- **The honest grid's cells** are the padded key input's. -/
theorem xh_grid {k : ℕ} (hk : k < 83) :
    (xGrid k).eval (xHonest rd bb p pk m sig) = honestGrid (xhValues pk m sig) k := by
  have hl := length_xhValues (pk := pk) (m := m) (sig := sig)
  have hg : xhGrid pk m sig = Prover.keyGrid (xhValues pk m sig) := rfl
  have hK : ∀ j, xHonest rd bb p pk m sig (.edge j) = ofK ((xHonest rd bb p pk m sig (.edge j)).limb 0) := by
    intro j
    obtain ⟨a, ha⟩ := (isInK_iff _).mp (xh_edge_inK (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (sig := sig) j)
    rw [ha]
    simp
  unfold xGrid
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceIte, Tm.eval, wordN_yTower]
    rw [honestGrid_zero (by rw [hl]; norm_num), ← hg, hK 0, ofK_eq_ofLimbs, mul_comm, ofLimbs_mul_y]
    simp only [add_zero]
    rfl
  by_cases h81 : k = 81
  · subst h81
    simp only [show (81 : ℕ) ≠ 0 by decide, ↓reduceIte, Tm.eval, wordN_yTower]
    rw [honestGrid_edge (by rw [hl]) (by rw [hl]; norm_num [rate]) (by norm_num), ← hg, hK 1, ofK_eq_ofLimbs, y_eq,
      add_limbs]
    simp only [add_zero, zero_add, K.ofBits_one]
    rfl
  by_cases h82 : k = 82
  · subst h82
    simp only [show (82 : ℕ) ≠ 0 by decide, show (82 : ℕ) ≠ 81 by decide, ↓reduceIte, Tm.eval]
    rw [honestGrid_close (by rw [hl]; norm_num [rate]) (by rw [hl]; norm_num)]
    rfl
  · simp only [h0, h81, h82, ↓reduceIte, Tm.eval]
    rw [← honestGrid_hint _ (by omega) (by rw [hl]; omega)]
    rfl

/-- **The grid's value `i`** is chain `i`'s end. -/
theorem xh_gridValue {i : ℕ} (hi : i < LeanXmss.chainCount) :
    gridAt xGrid (xHonest rd bb p pk m sig) i =
      HashSig.littleEndianBytes 18 (xmssTip pk.parameter sig (xhD pk m sig) ⟨i, hi⟩) := by
  have hi' : i < 72 := hi
  have e : gridAt xGrid (xHonest rd bb p pk m sig) i = gridValue (honestGrid (xhValues pk m sig)) i := by
    simp only [gridAt, gridValue]
    rw [xh_grid (by omega), xh_grid (by omega)]
  rw [e, gridValue_honest length_xhValues hi']
  have h := drop_take_flatMap_const (k := 18) (fun d : HashSig.Digest => HashSig.littleEndianBytes 18 d)
    (fun _ => by simp [HashSig.littleEndianBytes])
    ((List.finRange LeanXmss.chainCount).map (xmssTip pk.parameter sig (xhD pk m sig))) (i := i)
    (by rw [List.length_map, List.length_finRange]; exact hi)
  refine h.trans ?_
  rw [List.getElem_map, List.getElem_finRange]
  rfl

/-- The product of `y` and a word of `K` has a zero top limb. -/
theorem y_mul_limb2 {a : E} (ha : IsInK a) : (wordN 18446744073709551616 * a).limb 2 = 0 := by
  rw [eq_ofK_limb ha, ofK_eq_ofLimbs, wordN_yTower, mul_comm, ofLimbs_mul_y]
  rfl

theorem xh_grid_top (k : ℕ) : ((xGrid k).eval (xHonest rd bb p pk m sig)).limb 2 = 0 := by
  by_cases hk : k < 83
  · rw [xh_grid hk]
    rfl
  · simp only [xGrid, show k ≠ 0 by omega, show k ≠ 81 by omega, show k ≠ 82 by omega, ↓reduceIte, Tm.eval]
    exact xh_st_top k

theorem xTc_top : (xTc.eval (xHonest rd bb p pk m sig)).limb 2 = 0 := by
  have hh : ∀ w < 4, xHonest rd bb p pk m sig (.his w) = eOfNat (sig.leafIndex.val / 2 ^ (8 * w)) :=
    fun _ _ => rfl
  simp only [xTc, Tm.eval, limb_add, xKeypair_eval hh sig.leafIndex.isLt]
  rw [xh_c_top, y_mul_limb2 (a := eOfNat _) ((isInK_iff _).mpr ⟨_, rfl⟩), add_zero]

theorem xTpk_top : (xTpk.eval (xHonest rd bb p pk m sig)).limb 2 = 0 := by
  have hh : ∀ w < 4, xHonest rd bb p pk m sig (.his w) = eOfNat (sig.leafIndex.val / 2 ^ (8 * w)) :=
    fun _ _ => rfl
  simp only [xTpk, Tm.eval, limb_add, xKeypair_eval hh sig.leafIndex.isLt]
  rw [xh_c_top, y_mul_limb2 (a := eOfNat _ + word _ 0) ((isInK_iff _).mpr ⟨_, (ofK_add _ _).symm⟩), add_zero]

/-- **A chain's rows at the honest words**, in the arm its group takes: given the chain steps'
prefixes and the grid holding the chains' ends. -/
theorem xh_chain
    (hpre : ∀ i j, i < 256 → j < 256 →
      thPre (xHonest rd bb p pk m sig (.c 0)) (xTc.eval (xHonest rd bb p pk m sig)) (word (chainAddr i j) 0) =
        HashSig.littleEndianBytes 18 pk.parameter ++
          HashSig.address 0 0 0 sig.leafIndex.val i j)
    (hgrid : ∀ i (h : i < LeanXmss.chainCount), gridAt xGrid (xHonest rd bb p pk m sig) i =
      HashSig.littleEndianBytes 18 (xmssTip pk.parameter sig (xhD pk m sig) ⟨i, h⟩))
    {i : ℕ} (hi : i < LeanXmss.chainCount) :
    Cmd.SatList rd (xHonest rd bb p pk m sig) (xChain i (xhByte pk m sig (i / 4)) (xhDigit pk m sig i)) := by
  have hd3 : xhDigit pk m sig i < 4 := Nat.mod_lt _ (by norm_num)
  refine wotsChain_honest (xh_c_top 0) xTc_top
    (fun u => by unfold xSlot; split <;> [exact xh_start_top _; exact xh_cv_top _ _ u]) (fun k => xh_grid_top k)
    (fun k _ => (xh_cvSlot k).2) fun k hk => ?_
  have hlen : (chainPre ((Tm.v (XName.c 0)).eval (xHonest rd bb p pk m sig)) (xTc.eval (xHonest rd bb p pk m sig)) i
      (xhDigit pk m sig i + k) ++ HashSig.littleEndianBytes 18 (xhChainAt pk m sig i k)).length < 136 := by
    rw [chainPre, Tm.eval, hpre i _ (by show i < 256; have : i < 72 := hi; omega) (by omega)]
    simp [HashSig.littleEndianBytes, HashSig.address, HashSig.bigEndian]
  simp only [slotAt, Tm.eval]
  simp only [Tm.eval] at hlen
  rw [(xh_cvSlot k).1, chainPre, kstep_th pk.parameter _ _
    (hpre i _ (by show i < 256; have : i < 72 := hi; omega) (by omega)) (by simpa [chainPre] using hlen)]
  have hstep : HashSig.littleEndianBytes 18 (Id.run (LeanXmss.th (m := Id) keccakF1600 pk.parameter
      (HashSig.address 0 0 0 sig.leafIndex.val i (xhDigit pk m sig i + k))
      (HashSig.littleEndianBytes 18 (xhChainAt pk m sig i k)))) =
      HashSig.littleEndianBytes 18 (xhChainAt pk m sig i (k + 1)) := by
    simp only [xhChainAt, hi, ↓reduceDIte]
    rw [chainWalk_succ _ _ _ _ _ _ (by show xhDigit pk m sig i + k < 3; omega)]
    rfl
  rw [hstep]
  split
  · rename_i hl
    rw [hgrid i hi, xh_tip hi, show 3 - xhDigit pk m sig i = k + 1 by omega]
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega]
    exact (xh_cvSlot (k + 1)).1

/-- **The one-time key's rows** at the honest words: its ten blocks over the grid, the last writing
the leaf into the path's first slot, given the key's prefix. -/
theorem xh_key
    (hpre : ∀ a : E, a.limb 0 = 0 →
      thPre (xHonest rd bb p pk m sig (.c 0)) (xTpk.eval (xHonest rd bb p pk m sig)) a =
        HashSig.littleEndianBytes 18 pk.parameter ++
          HashSig.address 0 0 1 sig.leafIndex.val 0 0) :
    Cmd.SatList rd (xHonest rd bb p pk m sig)
      (keyBlocks (.v (.c 0)) xTpk xGrid (fun j => .v (.state j)) 9 ++
        [.keccak (keyBlockIns (.v (.c 0)) xTpk xGrid (fun j => .v (.state j)) 9) [.v (.cur 0), .v (.cur 1)]
          (.mk { odd := true, outTwo := true, place := some 0 })]) := by
  set ρ := xHonest rd bb p pk m sig with hρ
  set st : ℕ → E := fun k => (xGrid k).eval ρ with hst
  have hG : ∀ k < 17 * 9 / 2 + 7, (xmssKeyCells st).getD k 0 = (xGrid k).eval ρ :=
    fun k hk => getD_map_range st (by omega)
  have hP : (Tm.v (XName.c 0)).eval ρ :: xTpk.eval ρ :: xmssKeyCells st = xhKeyP pk m sig := by
    simp only [xhKeyP, xmssKeyCells, Tm.eval]
    refine congrArg _ (congrArg _ (List.map_congr_left fun k hk => xh_grid (List.mem_range.mp hk)))
  have hlen := length_xhValues (pk := pk) (m := m) (sig := sig)
  -- the cells' bytes are the leaf's padded input
  have h0 : (st 0).limb 0 = 0 := by
    simp only [hst]
    rw [xh_grid (by norm_num), honestGrid_zero (by rw [hlen]; norm_num)]
    rfl
  have h81 : (st 81).limb 1 = K.ofBits 1 := by
    simp only [hst]
    rw [xh_grid (by norm_num), honestGrid_edge (by rw [hlen]) (by rw [hlen]; norm_num [rate]) (by norm_num)]
    rfl
  have h82 : st 82 = word 0 (2 ^ 63) := by
    simp only [hst]
    rw [xh_grid (by norm_num), honestGrid_close (by rw [hlen]; norm_num [rate]) (by rw [hlen]; norm_num)]
  have hvals : (List.range 72).flatMap (gridValue st) = xhValues pk m sig := by
    rw [← gridValues_honest hlen]
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    simp only [gridValue, hst]
    rw [xh_grid (by omega), xh_grid (by omega)]
  have hin := xmssKey_input ((Tm.v (XName.c 0)).eval ρ) (xTpk.eval ρ) h81 h82
  rw [hvals, show (Tm.v (XName.c 0)).eval ρ = ρ (.c 0) from rfl, hpre _ h0] at hin
  have hkey := keyHash (B := 10) hin (by simp [hlen, HashSig.littleEndianBytes, HashSig.address,
    HashSig.bigEndian, rate])
  -- the leaf
  have hleaf : HashSig.littleEndianBytes 18 (xhNode pk m sig 0) = kHash
      (HashSig.littleEndianBytes 18 pk.parameter ++
        HashSig.address 0 0 1 sig.leafIndex.val 0 0 ++ xhValues pk m sig) := by
    rw [kHash, ← le18_keccakHash]
    have e : xhValues pk m sig = HashSig.digestsPayload (xmssTip pk.parameter sig (xhD pk m sig)) := by
      rw [xhValues, HashSig.digestsPayload, List.ofFn_eq_map]
    rw [e]
    rfl
  have hlast : placedBytes 0 (ρ (.cur 0)) (ρ (.cur 1)) =
      outputValue (absorbChunks 10 zeroState (cellsBytes (ρ (.c 0) :: xTpk.eval ρ :: xmssKeyCells st))) := by
    have hc := (xh_curSlot (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (sig := sig) 0).1
    rw [hkey, ← hleaf]
    exact hc
  have hstates : ∀ k < 13 * 9, (Tm.v (XName.state k)).eval ρ =
      keyStates ((Tm.v (XName.c 0)).eval ρ :: xTpk.eval ρ :: xmssKeyCells st) k := by
    intro k _
    rw [hP]
    rfl
  have t0 : ((Tm.v (XName.c 0)).eval ρ).limb 2 = 0 := xh_c_top (rd := rd) (bb := bb) (p := p) (sig := sig) 0
  have tT : (xTpk.eval ρ).limb 2 = 0 := xTpk_top (rd := rd) (bb := bb) (p := p)
  have tG : ∀ k, (st k).limb 2 = 0 := fun k => xh_grid_top (rd := rd) (bb := bb) (p := p) k
  have tc : ∀ k, (ρ (.cur k)).limb 2 = 0 := fun k => xh_cur_top (rd := rd) (bb := bb) (p := p) k
  obtain ⟨hb, hl⟩ := keyRows_holds (rd := rd) (ρ := ρ) (c0 := .v (.c 0)) (t := xTpk) (grid := xGrid)
    (state := fun j => .v (.state j)) (n := 9)
    (fl := .mk { odd := true, outTwo := true, place := some 0 })
    (insL := (keyBlockIns (.v (.c 0)) xTpk xGrid (fun j => .v (.state j)) 9).map (Tm.eval ρ))
    (by norm_num) hG t0 tT (map_getD_limb2 tG _) hstates (by rfl) (by rfl)
    (by rfl) (by
      have h := keyIns_keyBlock (ρ := ρ) (c0 := .v (.c 0)) (t := xTpk) (grid := xGrid)
        (state := fun j => .v (.state j)) (b := 9) hG
      simp only [show (9 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact h) (tc 0) (tc 1) hlast
  rw [Cmd.satList_append]
  exact ⟨hb, ⟨by simp [keyBlockIns, zeroRun], by rfl, hl⟩, trivial⟩

/-! ## The digest's row -/

/-- **The message digest's row holds** when its cells are the claim's block's plus the randomizer and
the leaf index, and its written cells hold the digest at byte `0`: `xmssDigest_row` back. -/
theorem xmssDigest_holds (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (R : HashSig.Randomizer)
    (k : LeanXmss.LeafIndex) {o0 o1 r0 F c2 c3 c4 c5 c6 c7 : E} {b0 b1 B0 B1 B2 B3 : ℕ} (hb0 : b0 < 256)
    (hb1 : b1 < 256) (hB0 : B0 < 256) (hB1 : B1 < 256) (hB2 : B2 < 256) (hB3 : B3 < 256)
    (hk : k.val = idxOf B0 B1 B2 B3)
    (hr0 : cellBytes r0 = (HashSig.littleEndianBytes 18 R).take 16)
    (hr1 : [UInt8.ofNat b0, UInt8.ofNat b1] = (HashSig.littleEndianBytes 18 R).drop 16)
    (hc2 : c2 = lanePair (xBlock pk M) 1) (hc3 : c3 = lanePair (xBlock pk M) 2)
    (hc4 : c4 = lanePair (xBlock pk M) 3) (hF : F = lanePair (xBlock pk M) 4)
    (hc5 : c5 = lanePair (xBlock pk M) 5) (hc6 : c6 = lanePair (xBlock pk M) 6)
    (hc7 : c7 = lanePair (xBlock pk M) 7) (hr0t : r0.limb 2 = 0) (ho0 : o0.limb 2 = 0) (ho1 : o1.limb 2 = 0)
    (hp : placedBytes 0 o0 o1 = HashSig.littleEndianBytes 18
      (Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 pk.parameter pk.root k M R))) :
    KeccakHolds (.mk { outTwo := true, place := some 0 })
      ([r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F, c5, c6, c7 + word (2 ^ 56 * B2 + 2 ^ 48 * B3) (2 ^ 8 * B0 + B1),
        word (2 ^ 63) 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) [o0, o1] := by
  have hlb := cellBytes_leafBytes hB0 hB1 hB2 hB3
  rw [← hk] at hlb
  have hblk := xmssDigest_block pk M R k
    (cells := [r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F, c5, c6,
      c7 + word (2 ^ 56 * B2 + 2 ^ 48 * B3) (2 ^ 8 * B0 + B1), word (2 ^ 63) 0])
    (r1 := word (b0 + 256 * b1) 0) (lb := word (2 ^ 56 * B2 + 2 ^ 48 * B3) (2 ^ 8 * B0 + B1)) rfl hr0
    (by rw [cellBytes_word2 hb0 hb1, hr1]) hlb (by
      intro i hi
      interval_cases i
      · show r0 = _; rw [xBlock_zero, zero_add]; rfl
      · rw [hc2]; rfl
      · rw [hc3]; exact (add_zero _).symm
      · rw [hc4]; exact (add_zero _).symm
      · rw [hF]; exact (add_zero _).symm
      · rw [hc5]; exact (add_zero _).symm
      · rw [hc6]; exact (add_zero _).symm
      · rw [hc7]; rfl
      · show word (2 ^ 63) 0 = _; rw [xBlock_close]; exact (add_zero _).symm)
  refine (freshRow (f := .mk { outTwo := true, place := some 0 }) (by decide) (by decide)
    (by intro c hc; fin_cases c <;> first | rfl | (simp at hc))).mpr ⟨tops_row (by
      simp [hc2, hc3, hc4, hF, hc5, hc6, hc7, hr0t, limb_add, limb_zero, LeanVM.Guest.word, K.ofBits_zero]),
      fun j => by fin_cases j <;> rfl, ?_⟩
  refine (keccakWrites_placed (c := 0) (by decide)).mpr ⟨ho0, ho1, ?_⟩
  show placedBytes 0 o0 o1 = _
  rw [hp, le18_messageDigest, ← hblk, show (136 : ℕ) = rate from rfl, xorRate_take]
  rfl

/-- A digest's two cells, its low 16 bytes and its last 2. -/
theorem encCells (Dg : HashSig.Digest) :
    placedBytes 0 (eOfNat192 (Dg.toNat % 2 ^ 128)) (eOfNat192 (Dg.toNat / 2 ^ 128 % 2 ^ 16)) =
      HashSig.littleEndianBytes 18 Dg := by
  have hD144 : Dg.toNat < 2 ^ 144 := Dg.isLt
  have hlo : Dg.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  have hhi : Dg.toNat / 2 ^ 128 % 2 ^ 16 < 2 ^ 128 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num)
  rw [placedBytes, show (2 * (0 : Fin 8).val) = 0 from rfl, List.drop_zero]
  show (cellBytes _ ++ cellBytes _).take 18 = _
  rw [cellBytes_eq_leBytes, cellBytes_eq_leBytes, cellNat_eOfNat192 hlo, cellNat_eOfNat192 hhi,
    ← leBytes_add_mul _ _ 16 16 (by norm_num; omega),
    show HashSig.littleEndianBytes 18 Dg = leBytes Dg.toNat 18 from bytesLE_eq 18 _]
  rw [← leBytes_append _ 18 14, List.take_left' (by simp), ← leBytes_mod]
  congr 1
  rw [show (256 : ℕ) ^ 18 = 2 ^ 144 by norm_num, show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num]
  have : Dg.toNat / 2 ^ 128 < 2 ^ 16 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_add_div, Nat.mod_eq_of_lt hD144]

/-- **The digest's cells**: the encodings hold the digest at byte `0`. -/
theorem xh_digCells :
    placedBytes 0 (xhEnc pk m sig 15) (xhEnc pk m sig 17) = HashSig.littleEndianBytes 18 (xhD pk m sig) := by
  have e15 : xhEnc pk m sig 15 = eOfNat192 ((xhD pk m sig).toNat % 2 ^ 128) := by
    simp only [xhEnc, show (15 : ℕ) < 16 by decide, ↓reduceIte]
  have e17 : xhEnc pk m sig 17 = eOfNat192 ((xhD pk m sig).toNat / 2 ^ 128 % 2 ^ 16) := by
    simp only [xhEnc, show ¬ (17 : ℕ) < 16 by decide, ↓reduceIte]
  rw [e15, e17]
  exact encCells _

/-- **The claim's cells `2` to `7`** are lane pairs of the claim's block: cells `2` to `4` its lane
pairs `1` to `3`, cells `5` to `7` its message's, `5` to `7`. -/
theorem xCells_lanePair (i : ℕ) (h2 : 2 ≤ i) (h8 : i < 8) :
    (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).getD i 0 =
      lanePair (xBlock pk m) (if i < 5 then i - 1 else i) := by
  have hl : (LeanXmss.digestInput 0 pk.parameter pk.root m ⟨0, by decide⟩).length < rate := by
    rw [length_digestInput]; decide
  simp only [Node.LeanXmssClaim.cells, LeanXmss.PublicKeyFields.toPublicKey_fields, Node.packedClaimCells, hl,
    ↓reduceIte]
  interval_cases i <;> rfl

/-- **The digest's row at the honest words.** -/
theorem xh_digest : Cmd.Sat rd (xHonest rd bb p pk m sig) xDigCmd := by
  have hidx : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  have hh : ∀ w < 4, xHonest rd bb p pk m sig (.his w) = eOfNat (sig.leafIndex.val / 2 ^ (8 * w)) :=
    fun _ _ => rfl
  have hL := xLeafBytes_eval hh hidx
  have hR : (xhRand sig).length = 18 := by simp [xhRand, HashSig.littleEndianBytes]
  set b0 := ((xhRand sig).getD 16 0).toNat with hb0
  set b1 := ((xhRand sig).getD 17 0).toNat with hb1
  have hb0' : b0 < 256 := UInt8.toNat_lt _
  have hb1' : b1 < 256 := UInt8.toNat_lt _
  have hc2 : xC2.eval (xHonest rd bb p pk m sig) = (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).getD 2 0 :=
    congrArg (·.getD 2 0) (xh_cs (rd := rd) (bb := bb) (p := p) (sig := sig))
  have hd1 : xD1.eval (xHonest rd bb p pk m sig) =
      (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).getD 2 0 + word (b0 + 256 * b1) 0 := by
    rw [← hc2]
    exact rand_bytes_word hb0' hb1' _
  have hr0 : cellBytes (xHonest rd bb p pk m sig (.rand 0)) = (HashSig.littleEndianBytes 18 sig.randomizer).take 16 := by
    show cellBytes (Prover.cellOfBytes ((xhRand sig).take 16)) = _
    rw [ProverGuest.cellOfBytes_eq (by simp [hR]), cellBytes, ofLimbs_limb0, ofLimbs_limb1,
      toBytes_kOfBytes (by simp [hR]), toBytes_kOfBytes (by simp [hR]), ← List.take_add]
    simp [xhRand]
  have hr1 : [UInt8.ofNat b0, UInt8.ofNat b1] = (HashSig.littleEndianBytes 18 sig.randomizer).drop 16 := by
    have g : ∀ t (ht : t < 18), (xhRand sig).getD t 0 = (xhRand sig)[t]'(by rw [hR]; exact ht) :=
      fun t ht => List.getD_eq_getElem _ _ _
    refine List.ext_getElem (by simp [HashSig.littleEndianBytes]) fun j h1 h2 => ?_
    simp only [List.length_cons, List.length_nil] at h1
    rw [List.getElem_drop]
    interval_cases j
    · show UInt8.ofNat b0 = _; rw [hb0, UInt8.ofNat_toNat, g 16 (by decide)]; rfl
    · show UInt8.ofNat b1 = _; rw [hb1, UInt8.ofNat_toNat, g 17 (by decide)]; rfl
  have hk : sig.leafIndex.val = idxOf (byteAt sig.leafIndex.val 0) (byteAt sig.leafIndex.val 1)
      (byteAt sig.leafIndex.val 2) (byteAt sig.leafIndex.val 3) := by
    simp only [idxOf, byteAt]
    omega
  have hrow := xmssDigest_holds pk m sig.randomizer sig.leafIndex (o0 := xhEnc pk m sig 15) (o1 := xhEnc pk m sig 17)
    hb0' hb1' (byteAt_lt256 _ 0) (byteAt_lt256 _ 1) (byteAt_lt256 _ 2) (byteAt_lt256 _ 3) hk hr0 hr1
    (xCells_lanePair 2 (by decide) (by decide)) (xCells_lanePair 3 (by decide) (by decide))
    (xCells_lanePair 4 (by decide) (by decide)) (xmss_frame pk m) (xCells_lanePair 5 (by decide) (by decide))
    (xCells_lanePair 6 (by decide) (by decide)) (xCells_lanePair 7 (by decide) (by decide))
    (show (Prover.cellOfBytes ((xhRand sig).take 16)).limb 2 = 0 from rfl) (xh_enc_top (by decide))
    (xh_enc_top (by decide)) xh_digCells
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil, Tm.eval, hd1, hL, zeroRun, kClose]
  exact hrow

/-- The claim's stores hold when the five words at the pointer are the claim the hint writes
(`lxWrite`). -/
theorem xClaim_of {ρ : XName → E} (h : ClaimAt rd (ρ .signer) #v[ρ (.c 2), ρ (.c 3),
    ρ (.c 5) + lxM0Frame + ρ (.c 17), ρ (.c 6), ρ (.c 18) + ρ (.c 19) * x16W + ρ (.c 12) * yInvW]) :
    Cmd.SatList rd ρ xClaim :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), trivial⟩

/-- **The claim's five words at `p`**, the ones the claim's cells write (`lxRaw`, `lxWrite` of their
honest hint). -/
theorem xh_claim (hc : ClaimAt rd p (lxRaw (Node.LeanXmssClaim.cells (pk.toPublicKey, m)))) :
    Cmd.SatList rd (xHonest rd bb p pk m sig) xClaim :=
  xClaim_of hc

/-! ## The dispatches -/

/-- **A match takes the honest arm** `a`, its scrutinee `g^a`. -/
theorem match_honest {c : Tm XName} {arms : List (List (Cmd XName))} {a : ℕ} (ha : a < arms.length)
    (hc : c.eval (xHonest rd bb p pk m sig) = gen ^ a)
    (h : Cmd.SatList rd (xHonest rd bb p pk m sig) arms[a]) :
    Cmd.Sat rd (xHonest rd bb p pk m sig) (.match_ c arms) := by
  show Cmd.SatArms rd _ _ 0 arms
  rw [Cmd.satArms_iff]
  exact ⟨a, ha, by rw [hc, gen_pow_eq_ofK, Nat.zero_add], h⟩

/-- **Group `g`'s arm** at the honest words: its four chains, its product and its encoding. -/
theorem xh_lxGroup
    (hpre : ∀ i j, i < 256 → j < 256 →
      thPre (xHonest rd bb p pk m sig (.c 0)) (xTc.eval (xHonest rd bb p pk m sig)) (word (chainAddr i j) 0) =
        HashSig.littleEndianBytes 18 pk.parameter ++
          HashSig.address 0 0 0 sig.leafIndex.val i j)
    (hgrid : ∀ i (h : i < LeanXmss.chainCount), gridAt xGrid (xHonest rd bb p pk m sig) i =
      HashSig.littleEndianBytes 18 (xmssTip pk.parameter sig (xhD pk m sig) ⟨i, h⟩))
    {g : ℕ} (hg : g < 18) :
    Cmd.SatList rd (xHonest rd bb p pk m sig) (lxGroup g (xhByte pk m sig g)) := by
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun j _ hj => ?_, (xh_prodTerm g).symm, (xh_encTerm hg).symm, trivial⟩
  have e1 : (4 * g + j) / 4 = g := by omega
  have e2 : (4 * g + j) % 4 = j := by omega
  have h := xh_chain (rd := rd) (bb := bb) (p := p) hpre hgrid (i := 4 * g + j)
    (by show 4 * g + j < 72; omega)
  rwa [e1, xhDigit, e1, e2] at h

/-- **The groups** at the honest words: each dispatch takes the digest's byte, the digest's cells
are the encodings, and a verifying signature's digit sum is the target. -/
theorem xh_groups
    (hpre : ∀ i j, i < 256 → j < 256 →
      thPre (xHonest rd bb p pk m sig (.c 0)) (xTc.eval (xHonest rd bb p pk m sig)) (word (chainAddr i j) 0) =
        HashSig.littleEndianBytes 18 pk.parameter ++
          HashSig.address 0 0 0 sig.leafIndex.val i j)
    (hgrid : ∀ i (h : i < LeanXmss.chainCount), gridAt xGrid (xHonest rd bb p pk m sig) i =
      HashSig.littleEndianBytes 18 (xmssTip pk.parameter sig (xhD pk m sig) ⟨i, h⟩))
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Cmd.SatList rd (xHonest rd bb p pk m sig) xGroups := by
  rw [xGroups, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun g _ hg => ⟨match_honest (a := xhByte pk m sig g) (by simpa using xhByte_lt g) rfl ?_, trivial⟩,
    rfl, rfl, ?_, trivial⟩
  · rw [List.getElem_map, List.getElem_range]
    exact xh_lxGroup hpre hgrid hg
  · have hval := ((xmss_verifyFields_iff pk m sig).mp hv).1
    unfold LeanXmss.Codeword.Valid at hval
    rw [digitSum_bytes] at hval
    show gen ^ _ = xTargetW
    rw [xTargetW_eq]
    exact congrArg _ hval

/-- **Window `w`'s arm** at the honest words: its eight nodes, its Q pins and its index pin. -/
theorem xh_windowArm
    (hpre : ∀ z j, z < 256 → j < 2 ^ 32 →
      thPre (xHonest rd bb p pk m sig (.c 0)) (xTt.eval (xHonest rd bb p pk m sig)) (word (z * 2 ^ 24 + be32 j) 0) =
        HashSig.littleEndianBytes 18 pk.parameter ++ HashSig.address 0 0 2 0 z j)
    (hroot : placedBytes 2 (xHonest rd bb p pk m sig (.c 3)) (xHonest rd bb p pk m sig (.c 4)) =
      HashSig.littleEndianBytes 18 pk.root)
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {w : ℕ} (hw : w < 4) :
    Cmd.SatList rd (xHonest rd bb p pk m sig) (xWindowArm w (xhWin sig w)) := by
  rw [xWindowArm, lxLevels, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun s h1 h9 => ⟨xh_node hpre hroot hv hw h1 (by omega), ?_⟩, (xh_his hw).symm, trivial⟩
  split
  · trivial
  · exact ⟨xh_q (by omega) hw h1 (by omega), trivial⟩

/-- **The windows** at the honest words. -/
theorem xh_windows (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    (hpre : ∀ z j, z < 256 → j < 2 ^ 32 →
      thPre (xHonest rd bb p pk m sig (.c 0)) (xTt.eval (xHonest rd bb p pk m sig)) (word (z * 2 ^ 24 + be32 j) 0) =
        HashSig.littleEndianBytes 18 pk.parameter ++ HashSig.address 0 0 2 0 z j)
    (hroot : placedBytes 2 (xHonest rd bb p pk m sig (.c 3)) (xHonest rd bb p pk m sig (.c 4)) =
      HashSig.littleEndianBytes 18 pk.root)
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Cmd.SatList rd (xHonest rd bb p pk m sig) (unroll 0 4 xWindow) := by
  rw [Cmd.satList_unroll]
  intro w _ hw
  refine ⟨xh_windowRange hm w, match_honest (a := xhWin sig w)
    (by rw [List.length_map, List.length_range]; exact Nat.mod_lt _ (by norm_num)) rfl ?_,
    trivial⟩
  rw [List.getElem_map, List.getElem_range]
  exact xh_windowArm hpre hroot hv hw

end Rows

end
end LeanVM.Guest.B1.Sig
