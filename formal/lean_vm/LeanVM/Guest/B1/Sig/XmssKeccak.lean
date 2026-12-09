/-
  LeanVM.Guest.B1.Sig.XmssKeccak

  `main_loop2`'s `KECCAK` atoms are exact: its node obligation of `KeccakChainExact`, the leanXMSS
  check inline in it.
-/

module

public import LeanVM.Guest.B1.Sig.WotsKeccak
public import LeanVM.Guest.B1.Sig.XmssMeaning
public import LeanVM.Guest.B1.Sig.XmssAt
public import LeanVM.Guest.B1.Sig.XmssLinksAll
import LeanVM.Guest.B1.Sig.XmssLinks5
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

/-!
# `main_loop2`'s chain

`main_loop2` runs `verify_lean_xmss` inline: its statements `xSeg` are linked to `xmssRef`
(`XmssLinks*.lean`), its `KECCAK` atoms all among them. At the names' words `ρ = xMap.rho σ`, the
claim's cells a key's and a message's (`xCs ρ = Node.LeanXmssClaim.cells (pk, m)`) and the leaf
index `xIdx ρ` the windows', each command is exact when its written words and token words carry the
check's states:

* the claim's hash (`xClaim_ok`): the claim's two words are the hash of its eight cells;
* the digest (`xDig_ok`): its two cells are the message digest's, from the hinted randomizer `R`;
* the chains (`lxGroup_ok` over `chainPre`) and the key's rows (`xLeaf_ok` over `leafPre`);
* the path's 32 nodes (`xNode_ok`): node `z + 1` the parent of node `z` (the leaf's state for
  `z = 0`) and the hinted sibling `sib z` (`xNodeState`), the top one's value the claim's root.

`main_loop2_keccakExact`: a node of `main_loop2` whose path holds on a reader of the memory is exact
on `rd` under those hypotheses (`XmssK`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

/-! ## The prologue -/

/-- The claim's hash's message words. -/
def xClaimMsgs : List (Tm XName) := (List.range 8).map (fun i => .v (.c i)) ++ [kc (2 ^ 63 + 1)]

/-- The claim's hash's state: one fresh block of the eight cells and the padding. -/
noncomputable def xClaimState (ρ : XName → E) : KeccakState :=
  plainOut xClaimFlags (cells9 (xClaimMsgs.map (Tm.eval ρ))) 0 zeroState

/-- **The claim's hash is exact.** -/
theorem xClaim_ok (h : ρ (.sk 0) = firstOutputCell (xClaimState ρ) ∧
      ρ (.sk 1) = secondOutputCell false (xClaimState ρ)) :
    KOk rd ρ (.keccak xClaimMsgs (kc (2 ^ 63 + 1)) [.v (.sk 0), .v (.sk 1)] 0 xClaimFlags) := by
  obtain ⟨hpl, -, hco, hsw, -, -, htr, -⟩ := xClaimFlags_facts
  exact kw_plain hpl hsw (fun h' => by rw [hco] at h'; cases h') (fun _ => rfl) (fun _ => h.1)
    (fun _ => by rw [htr]; exact h.2) fun h' => absurd h' (by decide)

/-- The digest's state: the padded block of the digest's input, `R` the hinted randomizer. -/
noncomputable def xDigState (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (key : LeanXmss.LeafIndex)
    (R : Vector UInt8 18) : KeccakState :=
  keccakF1600 (xorRate zeroState (padBlock (LeanXmss.digestInput (rOf R.toList) pk.parameter pk.root M key)))

/-- **The digest's row is exact with `R`**: on the claim's cells `2` to `7` and the index's shifts, its two
cells the digest's. -/
theorem xDig_okV (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message)
    (hc : ∀ i, 2 ≤ i → i < 8 → ρ (.c i) = xClaimCell pk M i) {b0 b1 b2 b3 : ℕ}
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (e3 : ρ (.his 3) = word b3 0) (e2 : ρ (.his 2) = ρ (.his 3) * word 256 0 + word b2 0)
    (e1 : ρ (.his 1) = ρ (.his 2) * word 256 0 + word b1 0)
    (e0 : ρ (.his 0) = ρ (.his 1) * word 256 0 + word b0 0) (R : Vector UInt8 18)
    (hdig : ρ (.dig 0) = firstOutputCell (xDigState pk M ⟨idxOf b0 b1 b2 b3, idxOf_lt hb0 hb1 hb2 hb3⟩ R) ∧
      ρ (.dig 1) = secondOutputCell true (xDigState pk M ⟨idxOf b0 b1 b2 b3, idxOf_lt hb0 hb1 hb2 hb3⟩ R)) :
    KOkV rd ρ R xDigCmd := by
  obtain ⟨hod, hkp, hsh, hco, hch, hl, hst, hr, hd, hsw, -, -, htr, hsk⟩ := xDigFlags_facts
  have hpair : ∀ i, 2 ≤ i → i < 8 → ρ (.c i) = xPair pk M (if i < 5 then 2 * i - 2 else 2 * i) :=
    fun i h1 h2 => (hc i h1 h2).trans (xClaimCell_pair pk M h1 h2)
  have hmsgs : cellsOf xDigFlags ([kc 0, .v (.c 2), .v (.c 3), .v (.c 4), .const xFrame, .v (.c 5),
      .v (.c 6), digCell, kc (2 ^ 63)].map (Tm.eval ρ)) =
      blockMsg [0, xPair pk M 2, xPair pk M 4, xPair pk M 6, xPair pk M 8, xPair pk M 10,
        xPair pk M 12, digCell7 (xPair pk M 14) (ρ (.his 0)) (ρ (.his 1)) (ρ (.his 2)) (ρ (.his 3)),
        word (2 ^ 63) 0] := by
    funext c
    rw [cellsOf, hsk]
    fin_cases c <;>
      simp [cells9, blockMsg, Tm.eval, digCell, leafBytes, digCell7, xFrame_pair pk M, yTowerW_eq,
        hpair 2 (by omega) (by omega), hpair 3 (by omega) (by omega), hpair 4 (by omega) (by omega),
        hpair 5 (by omega) (by omega), hpair 6 (by omega) (by omega), hpair 7 (by omega) (by omega)]
  have hlk : xDigFlags.linked = false := by decide
  refine kwv_fresh R hlk ?_ (kOutOk_cells hsw (fun _ => hdig.1) (fun _ => by rw [htr]; exact hdig.2)
    fun h' => absurd h' (by decide))
  rw [hmsgs]
  exact keccakInput_digest hod hkp hsh hco hch hl hst hr hd pk M 0 _ _ _ _ hb0 hb1 hb2 hb3 e3 e2 e1 e0
    R.toList (by simp) zeroState

/-- **The digest's row is exact** (`xDig_okV`). -/
theorem xDig_ok (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message)
    (hc : ∀ i, 2 ≤ i → i < 8 → ρ (.c i) = xClaimCell pk M i) {b0 b1 b2 b3 : ℕ}
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (e3 : ρ (.his 3) = word b3 0) (e2 : ρ (.his 2) = ρ (.his 3) * word 256 0 + word b2 0)
    (e1 : ρ (.his 1) = ρ (.his 2) * word 256 0 + word b1 0)
    (e0 : ρ (.his 0) = ρ (.his 1) * word 256 0 + word b0 0) (R : Vector UInt8 18)
    (hdig : ρ (.dig 0) = firstOutputCell (xDigState pk M ⟨idxOf b0 b1 b2 b3, idxOf_lt hb0 hb1 hb2 hb3⟩ R) ∧
      ρ (.dig 1) = secondOutputCell true (xDigState pk M ⟨idxOf b0 b1 b2 b3, idxOf_lt hb0 hb1 hb2 hb3⟩ R)) :
    KOk rd ρ xDigCmd :=
  (xDig_okV pk M hc hb0 hb1 hb2 hb3 e3 e2 e1 e0 R hdig).kOk

/-! ## The path -/

/-- **The path's states**: node `0` the leaf's state, node `z + 1` the parent of node `z` and the
sibling `sib z`, in the order of the index's bit `z`, at the node's address. -/
noncomputable def xNodeState (P : HashSig.PublicParameter) (idx : ℕ) (leaf : KeccakState)
    (sib : ℕ → Vector UInt8 18) : ℕ → KeccakState
  | 0 => leaf
  | z + 1 => kstate (nodePre P (z + 1) (idx / 2 ^ (z + 1)))
      (if idx.testBit z then (sib z).toList ++ outputValue (xNodeState P idx leaf sib z)
        else outputValue (xNodeState P idx leaf sib z) ++ (sib z).toList)

theorem nodeBits_sw {w b r : ℕ} (h : ¬ (w = 3 ∧ r = 7)) : (KeccakFlags.ofBits (nodeBits w b r)).sw = none := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).sw = (nodeBits w b r).sw from nodeFlags_field (·.sw)]
  unfold nodeBits; rw [ite_eq_right h]

theorem nodeBits_w0 {w b r : ℕ} (h : ¬ (w = 3 ∧ r = 7)) : (KeccakFlags.ofBits (nodeBits w b r)).w0 = false := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).w0 = (nodeBits w b r).w0 from nodeFlags_field (·.w0)]
  unfold nodeBits; rw [ite_eq_right h]

theorem nodeBits_w1 {w b r : ℕ} (h : ¬ (w = 3 ∧ r = 7)) : (KeccakFlags.ofBits (nodeBits w b r)).w1 = false := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).w1 = (nodeBits w b r).w1 from nodeFlags_field (·.w1)]
  unfold nodeBits; rw [ite_eq_right h]

/-- **Node `r` of window `w` is exact with its sibling**: it continues node `8 w + r`'s state and its token
names its own, the top one writing its value into the claim's root cells, its cell `0` (`c[0]`) without a low
limb. -/
theorem xNode_okV {P : HashSig.PublicParameter} (hP : PCells ρ P) (hc0 : (ρ (.c 0)).limb 0 = 0) {idx : ℕ}
    (hidx : idx < 2 ^ 32)
    (hwin : ∀ w < 4, xWin ρ w = idx / 2 ^ (8 * w) % 256)
    (hcell : ∀ w < 4, (winCell w).eval ρ = nodeCell (word (idx / 2 ^ (8 * w + 8)) 0))
    {leaf : KeccakState} (sib : ℕ → Vector UInt8 18) {w r : ℕ} (hw : w < 4) (hr : r < 8)
    (hprev : rd.TokenOf (ρ (.tk (8 * w + r + 11))) (xNodeState P idx leaf sib (8 * w + r)))
    (htok : 8 * w + r < 31 → rd.TokenOf (ρ (.tk (8 * w + r + 12))) (xNodeState P idx leaf sib (8 * w + r + 1)))
    (hroot : 8 * w + r = 31 → xRootBytes ρ = outputValue (xNodeState P idx leaf sib 32)) :
    KOkV rd ρ (sib (8 * w + r)) (xNode w (xWin ρ w) r) := by
  rw [xNode_eq]
  have hpre := node_prefix hP hw hr hidx (hwin w hw) (hcell w hw) (ρ := ρ)
  have hbit : (xWin ρ w / 2 ^ r % 2 == 0) = !idx.testBit (8 * w + r) := by
    rw [hwin w hw, Nat.testBit_eq_decide_div_mod_eq]
    have : idx / 2 ^ (8 * w) % 256 / 2 ^ r % 2 = idx / 2 ^ (8 * w + r) % 2 := by
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      generalize idx / 2 ^ (8 * w) = y
      interval_cases r <;> omega
    rw [this]
    cases h : idx / 2 ^ (8 * w + r) % 2 == 1 <;> simp_all
  have hp' : rd.TokenOf ((Tm.v (XName.tk (10 + 8 * w + r + 1))).eval ρ) (xNodeState P idx leaf sib (8 * w + r)) := by
    simp only [Tm.eval]
    rw [show 10 + 8 * w + r + 1 = 8 * w + r + 11 by omega]
    exact hprev
  have hout : ∀ O, O = xNodeState P idx leaf sib (8 * w + r + 1) →
      KOutOk rd (.ofBits (nodeBits w (xWin ρ w) r))
        (cellsOf (.ofBits (nodeBits w (xWin ρ w) r)) ((nodeMsgs w).map (Tm.eval ρ)) 0)
        ((nodeOuts w r).map (Tm.eval ρ)) O := by
    rintro O rfl
    by_cases ht : w = 3 ∧ r = 7
    · obtain ⟨rfl, rfl⟩ := ht
      refine kOutOk_stream (node_sw _) ?_ (hroot rfl)
      simpa [cellsOf, KeccakFlagBits.skips, node_dig, cells9, nodeMsgs, Tm.eval] using hc0
    · simp only [nodeOuts, ite_eq_right ht]
      exact kOutOk_more (nodeBits_sw ht) (nodeBits_w0 ht) (nodeBits_w1 ht) (by
        simp only [Tm.eval]
        rw [show 10 + 8 * w + r + 2 = 8 * w + r + 12 by omega]
        exact htok (by omega))
  by_cases hb : idx.testBit (8 * w + r)
  · have hR : (KeccakFlags.ofBits (nodeBits w (xWin ρ w) r)).nodeR = true := by
      rw [node_nodeR, hbit, hb]; rfl
    exact kwv_nodeR hR hpre (node_oddTail _ _ _) _ hp' (sib (8 * w + r))
      (hout _ (by simp only [xNodeState, hb, ↓reduceIte]; rfl))
  · have hL : (KeccakFlags.ofBits (nodeBits w (xWin ρ w) r)).nodeL = true := by
      rw [node_nodeL, hbit]; simp [hb]
    exact kwv_nodeL hL hpre (node_oddTail _ _ _) _ hp' (sib (8 * w + r))
      (hout _ (by simp only [xNodeState, hb, Bool.false_eq_true, ↓reduceIte]; rfl))

/-- **Node `r` of window `w` is exact** (`xNode_okV`). -/
theorem xNode_ok {P : HashSig.PublicParameter} (hP : PCells ρ P) (hc0 : (ρ (.c 0)).limb 0 = 0) {idx : ℕ}
    (hidx : idx < 2 ^ 32)
    (hwin : ∀ w < 4, xWin ρ w = idx / 2 ^ (8 * w) % 256)
    (hcell : ∀ w < 4, (winCell w).eval ρ = nodeCell (word (idx / 2 ^ (8 * w + 8)) 0))
    {leaf : KeccakState} (sib : ℕ → Vector UInt8 18) {w r : ℕ} (hw : w < 4) (hr : r < 8)
    (hprev : rd.TokenOf (ρ (.tk (8 * w + r + 11))) (xNodeState P idx leaf sib (8 * w + r)))
    (htok : 8 * w + r < 31 → rd.TokenOf (ρ (.tk (8 * w + r + 12))) (xNodeState P idx leaf sib (8 * w + r + 1)))
    (hroot : 8 * w + r = 31 → xRootBytes ρ = outputValue (xNodeState P idx leaf sib 32)) :
    KOk rd ρ (xNode w (xWin ρ w) r) :=
  (xNode_okV hP hc0 hidx hwin hcell sib hw hr hprev htok hroot).kOk

/-! ## The check -/

/-- The digest's leaf index: the windows' index. -/
noncomputable def xKey (ρ : XName → E) : LeanXmss.LeafIndex := ⟨xIdx ρ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩

/-- The key's state after block `b`: the sponge over the leaf's prefix and the stream. -/
noncomputable def xLeafState (P : HashSig.PublicParameter) (ρ : XName → E) (b : ℕ) : KeccakState :=
  absorbChunks (b + 1) zeroState (leafMsg (leafPre P (xIdx ρ)) ρ)

/-- **What `verify_lean_xmss`'s commands need** at the names' words `ρ`: the claim's cells a key's and
a message's, the claim's words their hash, the digest's cells the digest of the hinted randomizer
`R`, each chain's tokens and end from its hinted value, the key's tokens, the path's tokens from the
hinted siblings, the top node's value the claim's root. -/
structure XmssK (rd : Reader) (ρ : XName → E) (pk : LeanXmss.PublicKey) (m : HashSig.Message)
    (R : Vector UInt8 18) (vals sib : ℕ → Vector UInt8 18) : Prop where
  can : xCs ρ = Node.LeanXmssClaim.cells (pk, m)
  claim : ρ (.sk 0) = firstOutputCell (xClaimState ρ) ∧ ρ (.sk 1) = secondOutputCell false (xClaimState ρ)
  dig : ρ (.dig 0) = firstOutputCell (xDigState pk.fields m (xKey ρ) R) ∧
    ρ (.dig 1) = secondOutputCell true (xDigState pk.fields m (xKey ρ) R)
  chainTok : ∀ i < 72, ∀ k, xDigit ρ i + k < 2 →
    rd.TokenOf (ρ (.ctk (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4) + 2 + k)))
      (kstate (chainPre pk.fields.parameter (xIdx ρ) i (xDigit ρ i + k))
        (cval (chainPre pk.fields.parameter (xIdx ρ) i) (xDigit ρ i) (vals i).toList k))
  chainEnd : ∀ i < 72, xDigit ρ i < 3 →
    xEnd ρ i = kWalk (chainPre pk.fields.parameter (xIdx ρ) i) (xDigit ρ i) (vals i).toList
  leafTok : ∀ b < 10, rd.TokenOf (ρ (.tk (b + 2))) (xLeafState pk.fields.parameter ρ b)
  nodeTok : ∀ z < 31, rd.TokenOf (ρ (.tk (z + 12)))
    (xNodeState pk.fields.parameter (xIdx ρ) (xLeafState pk.fields.parameter ρ 9) sib (z + 1))
  root : xRootBytes ρ = outputValue
    (xNodeState pk.fields.parameter (xIdx ρ) (xLeafState pk.fields.parameter ρ 9) sib 32)

theorem xPrologue_key : xPrologue.filter cmdKey =
    [.keccak xClaimMsgs (kc (2 ^ 63 + 1)) [.v (.sk 0), .v (.sk 1)] 0 xClaimFlags, xDigCmd] := rfl

/-- **What `verify_lean_xmss`'s commands give its `KECCAK`s**: each window's byte and arm, the leaf index
below `2^32` and its shifts, the claim's key cells, the windows' bytes of the index and their cells. -/
structure XSetup (rdm : Reader) (ρ : XName → E) (pk : LeanXmss.PublicKey) : Prop where
  arms : ∀ w < 4, xWin ρ w < 256 ∧ Cmd.SatList rdm ρ (xWindowArm w (xWin ρ w))
  idx : xIdx ρ < 2 ^ 32
  his0 : ρ (.his 0) = LeanVM.Protocol.Verifier.eOfNat (xIdx ρ)
  C : ChainCells ρ 0 pk.fields.parameter (xIdx ρ)
  P : PCells ρ pk.fields.parameter
  c00 : (ρ (.c 0)).limb 0 = 0
  win : ∀ w < 4, xWin ρ w = xIdx ρ / 2 ^ (8 * w) % 256
  cell : ∀ w < 4, (winCell w).eval ρ = nodeCell (word (xIdx ρ / 2 ^ (8 * w + 8)) 0)

/-- **`XSetup` from the commands**, the claim's cells a key's and a message's. -/
theorem xmss_setup {rdm : Reader} {pk : LeanXmss.PublicKey} {m : HashSig.Message}
    (hs : Cmd.SatList rdm ρ xmssRef) (hcan : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) : XSetup rdm ρ pk := by
  rw [xmssRef, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append] at hs
  obtain ⟨-, hwins⟩ := hs
  obtain ⟨hw, hidx, hhis⟩ := xIndex_sound hwins
  have hlt : ∀ w < 4, xWin ρ w < 256 := fun w h => (hw w h).1
  have hc0 := (xCells_eq hcan (i := 0) (by omega)).trans (xClaimCell_zero _ _)
  have hc1 := (xCells_eq hcan (i := 1) (by omega)).trans (xClaimCell_one _ _)
  have hh0 : ρ (.his 0) = ofK (K.ofBits (xIdx ρ)) := by
    simpa [LeanVM.Protocol.Verifier.eOfNat] using hhis 0 (by omega)
  have hwin' : ∀ w < 4, xWin ρ w = xIdx ρ / 2 ^ (8 * w) % 256 := by
    intro w hw
    have := hlt 0 (by omega); have := hlt 1 (by omega); have := hlt 2 (by omega)
    have := hlt 3 (by omega)
    unfold xIdx; interval_cases w <;> omega
  have hcell : ∀ w < 4, (winCell w).eval ρ = nodeCell (word (xIdx ρ / 2 ^ (8 * w + 8)) 0) := by
    intro w hw
    by_cases h3 : w = 3
    · subst h3
      rw [Nat.div_eq_of_lt (by omega), word_zero]
      simp [winCell, Tm.eval, nodeCell]
    · rw [winCell, ite_eq_right h3]
      simp only [Tm.eval, nodeCell]
      rw [hhis (w + 1) (by omega), ← word_eOfNat, show 8 * (w + 1) = 8 * w + 8 by ring]
  exact ⟨fun w h => ⟨(hw w h).1, (hw w h).2.2⟩, hidx, by simpa using hhis 0 (by omega), ⟨hc0, hc1, hh0, hidx⟩,
    ⟨by rw [hc0]; rfl, by rw [hc1]; rfl, by rw [hc1]; rfl⟩, by rw [hc0]; rfl, hwin', hcell⟩

/-- **The digest's row is exact with `R`** under `XSetup`, its cells the digest's. -/
theorem xDig_okS {rdm : Reader} {pk : LeanXmss.PublicKey} {m : HashSig.Message} {R : Vector UInt8 18}
    (hS : XSetup rdm ρ pk) (hcan : xCs ρ = Node.LeanXmssClaim.cells (pk, m))
    (hd : ρ (.dig 0) = firstOutputCell (xDigState pk.fields m (xKey ρ) R) ∧
      ρ (.dig 1) = secondOutputCell true (xDigState pk.fields m (xKey ρ) R)) :
    KOkV rd ρ R xDigCmd := by
  have hlt : ∀ w < 4, xWin ρ w < 256 := fun w h => (hS.arms w h).1
  have e3 : ρ (.his 3) = word (xWin ρ 3) 0 := by rw [arm_his (hS.arms 3 (by omega)).2]; rfl
  have hkey : xKey ρ = ⟨idxOf (xWin ρ 0) (xWin ρ 1) (xWin ρ 2) (xWin ρ 3),
      idxOf_lt (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt 2 (by omega)) (hlt 3 (by omega))⟩ :=
    Fin.ext (by simp [xKey, idxOf_xIdx, Nat.mod_eq_of_lt (show xIdx ρ < LeanXmss.lifetime by
      unfold LeanXmss.lifetime; exact hS.idx)])
  rw [hkey] at hd
  exact xDig_okV pk.fields m (fun i h1 h2 => xCells_eq hcan h2) (hlt 0 (by omega)) (hlt 1 (by omega))
    (hlt 2 (by omega)) (hlt 3 (by omega)) e3
    (arm_his_word (by omega) (hS.arms 2 (by omega)).2) (arm_his_word (by omega) (hS.arms 1 (by omega)).2)
    (arm_his_word (by omega) (hS.arms 0 (by omega)).2) R hd

/-- Node `z`'s state, which node `z + 1` continues: the key's last row's for `z = 0`. -/
theorem XmssK.prev {pk : LeanXmss.PublicKey} {m : HashSig.Message} {R : Vector UInt8 18}
    {vals sib : ℕ → Vector UInt8 18} (h : XmssK rd ρ pk m R vals sib) {z : ℕ} (hz : z < 32) :
    rd.TokenOf (ρ (.tk (z + 11)))
      (xNodeState pk.fields.parameter (xIdx ρ) (xLeafState pk.fields.parameter ρ 9) sib z) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · exact h.leafTok 9 (by decide)
  · have t := h.nodeTok (z - 1) (by omega)
    rwa [show z - 1 + 12 = z + 11 by omega, show z - 1 + 1 = z by omega] at t

/-- **`verify_lean_xmss`'s key commands are exact**, at names satisfying its commands on any
reader. -/
theorem xmss_cmds_ok {rdm : Reader} {pk : LeanXmss.PublicKey} {m : HashSig.Message} {R : Vector UInt8 18}
    {vals sib : ℕ → Vector UInt8 18} (hs : Cmd.SatList rdm ρ xmssRef) (h : XmssK rd ρ pk m R vals sib) :
    ∀ c ∈ xmssRef.filter cmdKey, COk rd ρ c := by
  have hS := xmss_setup hs h.can
  rw [xmssRef_key, xPrologue_key]
  intro c hc
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range'_1, List.not_mem_nil, or_false] at hc
  rcases hc with (((rfl | rfl) | ⟨g, hg, rfl⟩) | hc) | ⟨w, hw4, rfl⟩
  · exact xClaim_ok h.claim
  · exact (xDig_okS hS h.can h.dig).kOk
  · exact lxGroup_ok (fun _ hi => hS.C.pre hi) hS.c00 h.chainTok h.chainEnd (by omega)
  · have hm : ∀ tc arms, c ≠ .match_ tc arms := by
      intro tc arms he
      subst he
      simp [xLeaf_eq] at hc
    exact cOk_of_kOk hm (xLeaf_ok (length_thPrefix _ _) (leaf0_prefix hS.P hS.idx hS.his0) h.leafTok c hc)
  · simp only [COk]
    intro j hj hx c hc
    have hj' : j < 256 := by simpa using hj
    rw [getElem_map_range] at hc
    have hwj : xWin ρ w = j := logG_eq hj' (by norm_num) hx
    subst hwj
    simp only [xWindowArm, unroll_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with ⟨r, hr, rfl⟩ | rfl
    · have hr8 : r < 8 := by simpa using (List.mem_range'_1.mp hr).2
      exact xNode_ok hS.P hS.c00 hS.idx hS.win hS.cell sib (by omega) hr8 (h.prev (by omega))
        (fun hz => h.nodeTok _ hz) (fun _ => h.root)
    · trivial

/-! ## `main_loop2` -/

theorem find_main_loop2_k : coreProgram.find? fn_idx% «main_loop2» = some fn% «main_loop2» :=
  coreProgram_find?_at (j := idx% «main_loop2») rfl

/-- `main_loop2`'s body around the check: flat, no key statement and no `ret` before it, no key
statement after it. -/
theorem l2_shapeB : ((fn% «main_loop2»).body.all flatS &&
    (((fn% «main_loop2»).body.take xPP).filter stmtKey).isEmpty &&
    (((fn% «main_loop2»).body.drop xEndPos).filter stmtKey).isEmpty &&
    Stmt.noRetList ((fn% «main_loop2»).body.take xPP) && Nat.ble xPP xEndPos) = true := by
  decide +kernel

theorem l2_shape : (fn% «main_loop2»).body.all flatS = true ∧
    ((fn% «main_loop2»).body.take xPP).filter stmtKey = [] ∧
    ((fn% «main_loop2»).body.drop xEndPos).filter stmtKey = [] ∧
    Stmt.noRetList ((fn% «main_loop2»).body.take xPP) = true ∧ xPP ≤ xEndPos := by
  have h := l2_shapeB
  simp only [Bool.and_eq_true, List.isEmpty_iff, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem l2_split : (fn% «main_loop2»).body =
    (fn% «main_loop2»).body.take xPP ++ (xSeg ++ (fn% «main_loop2»).body.drop xEndPos) := by
  have h := l2_shape.2.2.2.2
  have e : xSeg ++ (fn% «main_loop2»).body.drop xEndPos = (fn% «main_loop2»).body.drop xPP := by
    rw [show (fn% «main_loop2»).body.drop xEndPos = ((fn% «main_loop2»).body.drop xPP).drop (xEndPos - xPP) by
      rw [List.drop_drop, Nat.add_sub_cancel' h]]
    exact List.take_append_drop _ _
  rw [e, List.take_append_drop]

/-- **`main_loop2`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the
memory, whose names' words `xMap.rho σ` satisfy `XmssK` on the table of `rd`. -/
theorem main_loop2_keccakExact {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main_loop2»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {pk : LeanXmss.PublicKey} {m : HashSig.Message} {R : Vector UInt8 18} {vals sib : ℕ → Vector UInt8 18}
    (h : XmssK rd (xMap.rho σ) pk m R vals sib) :
    KeccakExactAt coreProgram rd fn_idx% «main_loop2» σ := by
  refine keccakExactAt_of_walk find_main_loop2_k fun es' vs' hw' a ha => ?_
  rw [hw] at hw'
  cases hw'
  obtain ⟨hflat, h0, h2, hnr, -⟩ := l2_shape
  have hb := holdsList_of_ret hw hes False
  have hb2 : Stmt.HoldsList (fun _ _ _ => True) rdm σ (xSeg ++ (fn% «main_loop2»).body.drop xEndPos) False
      fun _ => True := by
    have := hb
    rw [l2_split, holdsList_append, holdsList_noRet _ hnr] at this
    exact this.2
  have hK0 : xMap.Known σ 0 := ⟨fun _ _ => Map.rho_owner (m := xMap) x_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := xMap) x_pre.1 hK0
  have hb' : Stmt.HoldsList (fun _ _ _ => True) rdm σ
      ((cutAt xCuts xSeg).flatten ++ (fn% «main_loop2»).body.drop xEndPos) False fun _ => True := by
    rw [flatten_cutAt]; exact hb2
  have f := segs_link xK0 _ _ x_segsLink hK hb'
  rw [flatten_cutAt, flatten_cutAt] at f
  have hok := xmss_cmds_ok (xmss_fwd hb2).2.1 h
  have hkeys := keys_mid (ss1 := xSeg) h0 h2
  rw [← l2_split] at hkeys
  have hev : Ev.atom a ∈ outEvs (walk σ (fn% «main_loop2»).body) := by rw [hw]; exact ha
  exact keccakExact_of_walk_keys f hkeys hflat hok hev

end
end LeanVM.Guest.B1.Sig
