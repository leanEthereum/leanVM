/-
  LeanVM.Guest.B1.Sig.SpLayerOut

  The value of `sp_layer`'s returned token's state at a layer's honest names: the layer's root above what it signs,
  what the next layer signs.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerTok
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.SphincsHonestKD
public import LeanVM.Guest.B1.Sig.SphincsTok
import LeanVM.Guest.B1.Sig.KStream
import LeanVM.Guest.B1.Sig.SphincsFors
import Mathlib.Tactic.FinCases
import LeanVM.Guest.B1.Sig.XmssPath
import Mathlib.Tactic.IntervalCases

/-!
# A layer's returned state

`spNodeState_value`: the window's node `r` has the value of the leaf folded `r` levels up the path.
`spLeafState_value`: the key's last row's value is the leaf's hash of the chain ends in the stream.
`sl_out`: at a layer's honest names, the state `sp_layer` returns (node `8` over the key's leaf) has the value of the
leaf of the layer's chain ends folded `8` levels up the signature's path; `sl_outNext` (layers `0`, `1`): what the
next layer signs (`slhVin`); `sl_outTop` (layer `2`): `shLv`.

`spKeyState_value`: the FORS key's last state has the value of `forsPublicKey` of the roots the windows hold;
`sph_keyOut`: at the check's honest names, what layer `0` signs.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- Layer `L`'s path's sibling at height `z`, as bytes. -/
def slhSib (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (z : ℕ) : Vector UInt8 18 :=
  v18 (Sphincs.Verification.layerPath sig L z)

variable {P : Sphincs.PublicParameter} {L : Sphincs.Layer} {T : Sphincs.TreeIndex} {lf : Sphincs.TreeLeafIndex}

/-- **The window's states are the path's fold**: node `r`'s value is the leaf's folded `r` levels up the path, the
window's byte the leaf's low byte. -/
theorem spNodeState_value {b : ℕ} {leaf : KeccakState} {sib : ℕ → Vector UInt8 18} {path : ℕ → Sphincs.Digest}
    {x : Sphincs.Digest} (hleaf : outputValue leaf = HashSig.littleEndianBytes 18 x)
    (hsib : ∀ z < 8, (sib z).toList = HashSig.littleEndianBytes 18 (path z)) (hb : lf.val % 256 = b) :
    ∀ r ≤ 8, outputValue (spNodeState P L T lf b leaf sib r) =
      HashSig.littleEndianBytes 18 (spFold P L T lf path r x)
  | 0, _ => hleaf
  | r + 1, hr => by
    have ih := spNodeState_value hleaf hsib hb r (by omega)
    have hr8 : r < 8 := by omega
    have hbit : lf.val.testBit r = !(b / 2 ^ r % 2 == 0) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hb]
      have : lf.val / 2 ^ r % 2 = lf.val % 256 / 2 ^ r % 2 := by interval_cases r <;> omega
      rw [this]
      cases h : lf.val % 256 / 2 ^ r % 2 == 0 <;> simp_all
    rw [spNodeState, kstate, spFold_succ, tweak_node, hbit]
    cases hl : (b / 2 ^ r % 2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [sp_value P _ (by simp [hsib r (by omega), ih, HashSig.littleEndianBytes]), hsib r (by omega), ih]
      rfl
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [sp_value P _ (by simp [hsib r (by omega), ih, HashSig.littleEndianBytes]), hsib r (by omega), ih]
      rfl

/-- **The key's last row's value is the leaf**: the hash of the chain ends in the stream. -/
theorem spLeafState_value {ρ : XName → E} {tips : Sphincs.ChainIndex → Sphincs.Digest}
    (htip : ∀ i : Sphincs.ChainIndex, xEnd ρ i.val = HashSig.littleEndianBytes 18 (tips i)) :
    outputValue (spLeafState P L T lf ρ 9) = HashSig.littleEndianBytes 18
      (Id.run (Sphincs.Verification.leafHash (m := Id) keccakF1600 P L T lf tips)) := by
  have hpre : (spLeafPre P L T lf).length = 40 := length_spPrefix _ _
  have hval := stream_value (M := leafMsg (spLeafPre P L T lf) ρ) (data := spLeafPre P L T lf ++ xEnds ρ)
    (B := 10) (O := spLeafState P L T lf ρ) (X := fun b => (leafMsg (spLeafPre P L T lf) ρ).drop (rate * b))
    (fun _ _ => rfl) (fun b _ => ?_) (by rw [List.length_append, hpre, length_xEnds]; rfl) (leafMsg_take hpre ρ)
  · have hpay : Sphincs.digestsPayload tips = xEnds ρ := (flatMap_range_ofFn (xEnd ρ) tips htip).symm
    refine hval.trans ?_
    simp only [Sphincs.Verification.leafHash, Sphincs.Verification.tweakableHash,
      Sphincs.Verification.addressedHash, Sphincs.hashDomainFields, Sphincs.keyAddress, hpay,
      addressedHashInput_eq]
    rfl
  · rw [spLeafState, absorbChunks_succ, absorbBlock_take, chainPrev]
    split
    · next h => subst h; rfl
    · next h => rw [spLeafState, show b - 1 + 1 = b by omega]


/-! ## The FORS key -/

private theorem blockBytes_take9 (odd : Bool) (L : List E) (hL : 9 ≤ L.length) :
    (blockBytes odd (L.take 9)).take rate = (blockBytes odd L).take rate := by
  have hl : (cellsBytes (L.take 9)).length = 144 := by simp; omega
  have e : cellsBytes L = cellsBytes (L.take 9) ++ cellsBytes (L.drop 9) := by
    rw [← cellsBytes_append, List.take_append_drop]
  unfold blockBytes
  rw [e]
  split
  · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [rate]; omega)]
  · rw [List.take_append_of_le_length (by simp [rate]; omega)]

/-- **The FORS key's last state's value** is `forsPublicKey` of the roots the windows hold. -/
theorem spKeyState_value {ρ : SphName → E} (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0) {idx : Sphincs.Index}
    (hK0 : ρ (.hx spK0) = word (2 ^ 40 * (idx.val / 2 ^ 8) + idx.val % 2 ^ 8) 0)
    (roots : Sphincs.ForsTreeIndex → Sphincs.Digest)
    (hroots : ∀ ch : Sphincs.ForsTreeIndex, spRootWindow ρ ch = HashSig.littleEndianBytes 18 (roots ch)) :
    outputValue (spKeyState ρ 4) = HashSig.littleEndianBytes 18
      (Id.run (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 P idx roots)) := by
  set pre := spPrefix P (Sphincs.forsAddress .forsRoots idx 0 0)
  have hpre : pre.length = 40 := length_spPrefix _ _
  set S := spRootsS ρ
  have hpay : (cellsBytes S).take (18 * 28) = Sphincs.digestsPayload roots := by
    refine stream_payload (n := 28) roots (fun i => ?_) (fun i => ?_)
    · have := hroots i
      unfold spRootWindow at this
      rw [getD_spRootsS ρ (by have := i.isLt; omega), getD_spRootsS ρ (by have := i.isLt; omega)]
      have hc : spRootCell i.val = 18 * i.val / 16 := by unfold spRootCell; omega
      rw [← hc]
      exact this
    · have := i.isLt; rw [length_spRootsS]; omega
  set data := pre ++ Sphincs.digestsPayload roots
  have hlenp : (Sphincs.digestsPayload roots).length = 504 := by
    rw [← hpay]; simp [S, length_spRootsS]
  have hld : data.length = 544 := by rw [List.length_append, hpre, hlenp]
  set M := data ++ padBlock []
  have hM : M.take (rate * 5) = padBytes data := by
    have hlM : M.length = rate * 5 := by
      rw [List.length_append, hld, length_padBlock _ (by simp [rate])]; rfl
    rw [List.take_of_length_le hlM.le, padBytes, hld, show rate * (544 / rate) = 544 from rfl,
      List.take_of_length_le hld.le, List.drop_of_length_le hld.le]
  have hdata : (pre ++ cellsBytes S).take 544 = data := by
    rw [List.take_append, List.take_of_length_le (by rw [hpre]; omega), hpre,
      show 544 - 40 = 18 * 28 from rfl, hpay]
  have hMtake : M.take 544 = data := by
    simp only [M]; rw [List.take_left' hld]
  let X : ℕ → List UInt8 := fun b =>
    if b = 0 then pre ++ cellsBytes S else if b = 4 then padBlock []
    else blockBytes (b % 2 == 0) ((spKeyMsgsB b).map (Tm.eval ρ))
  have hX : ∀ b < 5, (X b).take rate = (M.drop (rate * b)).take rate := by
    intro b hb
    by_cases e4 : b = 4
    · subst e4
      simp only [X, show (4 : ℕ) ≠ 0 by omega, ↓reduceIte, M]
      rw [show rate * 4 = 544 from rfl, List.drop_left' hld]
    have hblk : (X b).take rate = ((pre ++ cellsBytes S).drop (rate * b)).take rate := by
      by_cases e0 : b = 0
      · subst e0; simp [X]
      · simp only [X, e0, e4, ↓reduceIte, spKeyMsgsB]
        have hm : ((List.range 9).map fun j => (Tm.v (SphName.root ((17 * b + 1) / 2 - 3 + j)) :
            Tm SphName)).map (Tm.eval ρ) = (S.drop ((17 * b + 1) / 2 - 3)).take 9 := by
          apply List.ext_getElem
          · simp [S, length_spRootsS]; omega
          · intro i h1 h2
            simp [S, spRootsS, spRoots, Tm.eval]
        rw [hm, blockBytes_take9 _ _ (by simp [S, length_spRootsS]; omega),
          streamBlock_bytes hpre _ (by omega)]
    rw [hblk]
    exact block_of_take (hdata.trans hMtake.symm) (by simp only [rate]; omega)
  have hO : ∀ b < 5, spKeyState ρ b = absorbBlock (chainPrev zeroState (spKeyState ρ) b) (X b) := by
    intro b hb
    rcases b with _ | b
    · have hfb := spKeyFlags0_bits
      have hd : spKeyFlags0.dig = false := congrArg KeccakFlagBits.dig hfb
      set msgs := spKeyMsgs0.map (Tm.eval ρ)
      have hc0 := cellsOf_low hd msgs (c := 0) (by decide)
      have hc1 := cellsOf_low hd msgs (c := 1) (by decide)
      have hc2 := cellsOf_low hd msgs (c := 2) (by decide)
      have hcell : msgs.getD 2 0 = word (2 ^ 40 * (idx.val / 2 ^ 8) +
          2 ^ 32 * Sphincs.AddressType.forsRoots.word + idx.val % 2 ^ 8) 0 := by
        simp only [msgs, spKeyMsgs0, List.map_append, List.map_cons, List.map_nil, List.cons_append,
          List.getD_cons_succ, List.getD_cons_zero, Tm.eval, hK0, nc, word_add_word, Nat.xor_zero]
        rw [show spRootsType = 2 ^ 32 * Sphincs.AddressType.forsRoots.word from rfl,
          addr_xor (by omega) (by decide)]
      have hshift : spKeyFlags0.shift = none := congrArg KeccakFlagBits.shift hfb
      have hp : RowPrefix spKeyFlags0 (cellsOf spKeyFlags0 msgs) (K.ofBits 0) pre := by
        have hi := idx.isLt
        rw [show pre = spPrefix P (Sphincs.makeAddress 0 (idx.val / 2 ^ 8) .forsRoots (idx.val % 2 ^ 8) 0 0)
          by rw [← forsRootsAddress_eq]]
        refine rowPrefix_make (congrArg KeccakFlagBits.kp hfb) (by norm_num)
          (by simp only [Sphincs.indexBits] at hi; omega) (by omega) (by norm_num) (by norm_num) ?_ ?_ ?_
        · rw [hc0, hc1]; exact hq
        · rw [hc2]; show (msgs.getD 2 0).limb 0 = _; rw [hcell]; rfl
        · simp only [lane4, hshift, hc2]
          show ((msgs.getD 2 0).limb 1 + K.ofBits 0).lane = _
          rw [hcell]
          show ((0 : K) + K.ofBits 0).lane = byteSwap (UInt64.ofNat (2 ^ 32 * 0 + 0))
          decide
      have hS : ∀ c : Fin 9, 3 ≤ c.val → cellsOf spKeyFlags0 msgs c = S.getD (c.val - 3) 0 := by
        intro c hc
        have hsk : spKeyFlags0.skips c = false := by
          rw [show spKeyFlags0.skips c = KeccakFlagBits.skips spKeyFlags0.toKeccakFlagBits c from rfl, hfb]
          simp [KeccakFlagBits.skips]
        rw [getD_spRootsS ρ (by omega)]
        simp only [cellsOf, hsk, Bool.false_eq_true, ↓reduceIte, cells9]
        fin_cases c <;> simp_all [msgs, spKeyMsgs0, Tm.eval]
      simp only [spKeyState, X, chainPrev, ↓reduceIte, absorbBlock_eq]
      rw [prefixState_streamHead (congrArg KeccakFlagBits.odd hfb) hshift hp hS]
    · have hfb := spKeyFlagsB_bits (b + 1)
      have hcont : (spKeyFlagsB (b + 1)).cont = true := congrArg KeccakFlagBits.cont hfb
      have hodd : (spKeyFlagsB (b + 1)).odd = ((b + 1) % 2 == 0) := congrArg KeccakFlagBits.odd hfb
      simp only [spKeyState, EndExec.plainOut, hcont, ↓reduceIte, withImmediate_zero, hodd, chainPrev,
        Nat.add_one_ne_zero, Nat.add_sub_cancel]
      rw [show cells9 ((spKeyMsgsB (b + 1)).map (Tm.eval ρ)) = blockMsg ((spKeyMsgsB (b + 1)).map (Tm.eval ρ))
        from rfl, keccak_cont]
      by_cases e4 : b + 1 = 4
      · have hpad : (spKeyMsgsB 4).map (Tm.eval ρ) = [word 0 1, 0, 0, 0, 0, 0, 0, 0, word 0 (2 ^ 63)] := by
          simp only [spKeyMsgsB, ↓reduceIte, List.map_cons, List.map_nil, eval_yShl, Tm.eval, nc, word_zero,
            pow_zero]
        simp only [X, e4, show (4 : ℕ) ≠ 0 by omega, ↓reduceIte]
        rw [hpad, show ((4 : ℕ) % 2 == 0) = true from rfl, padOnly_blockBytes]
      · simp only [X, e4, Nat.add_one_ne_zero, ↓reduceIte]
  have hval := stream_value (B := 5) hX hO (by rw [hld]; rfl) hM
  refine hval.trans ?_
  simp only [Sphincs.Verification.forsPublicKey, Sphincs.Verification.tweakableHash,
    Sphincs.Verification.addressedHash, Sphincs.hashDomainFields, addressedHashInput_eq]
  rfl

section Honest

variable {read : K → Option E} {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
  {sig : Sphincs.SignatureFields} {a0 a1 kc cell tok : E}

/-- **`sp_layer`'s returned state's value at a layer's honest names**: the leaf of the layer's chain ends folded `8`
levels up the signature's path. -/
theorem sl_out {ρ : XName → E} (hρ : ∀ x ∈ slKNames, ρ x = slhRho read pk m sig L a0 a1 kc cell tok x)
    {w : ℕ} (hlf : (slhLf pk m sig L).val = 256 * w + xWin ρ 0) (hw : xWin ρ 0 < 256) :
    outputValue (spNodeState pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) (xWin ρ 0)
        (spLeafState pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) ρ 9) (slhSib sig L) 8) =
      HashSig.littleEndianBytes 18 (spFold pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L)
        (Sphincs.Verification.layerPath sig L) 8
        (Id.run (Sphincs.Verification.leafHash (m := Id) keccakF1600 pk.publicSeed L (slhT pk m sig L)
          (slhLf pk m sig L) fun i => (shEnds pk m sig L).getD i.val 0))) := by
  refine spNodeState_value ?_ (fun z _ => v18_toList _) (by rw [hlf]; omega) 8 le_rfl
  rw [spLeafState_congr hρ]
  exact spLeafState_value fun i => sl_end i.isLt

/-- **At layers `0` and `1` it is what the next layer signs.** -/
theorem sl_outNext {ρ : XName → E} (hρ : ∀ x ∈ slKNames, ρ x = slhRho read pk m sig L a0 a1 kc cell tok x)
    {w : ℕ} (hlf : (slhLf pk m sig L).val = 256 * w + xWin ρ 0) (hw : xWin ρ 0 < 256) (hL : L.val < 2) :
    outputValue (spNodeState pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) (xWin ρ 0)
        (spLeafState pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) ρ 9) (slhSib sig L) 8) =
      slhVin pk m sig (L.val + 1) := by
  rw [sl_out hρ hlf hw, slhVin, shS_succ L.isLt]
  have hh : Sphincs.layerHeight ⟨L.val, L.isLt⟩ = 8 := by simp [Sphincs.layerHeight, show L.val ≠ 2 by omega]
  simp only [Prover.sphincsLayer, hh]
  rfl

/-- **At layer `2` it is `shLv`.** -/
theorem sl_outTop (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {ρ : XName → E} (hρ : ∀ x ∈ slKNames, ρ x = slhRho read pk m sig L a0 a1 kc cell tok x)
    {w : ℕ} (hlf : (slhLf pk m sig L).val = 256 * w + xWin ρ 0) (hw : xWin ρ 0 < 256) (hL : L.val = 2) :
    outputValue (spNodeState pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) (xWin ρ 0)
        (spLeafState pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) ρ 9) (slhSib sig L) 8) =
      shLv pk m sig := by
  obtain ⟨l, hl⟩ := L
  simp only at hL
  subst hL
  rw [sl_out hρ hlf hw, shLv]
  unfold spUp8 spLeaf
  have ht : (fun i : Sphincs.ChainIndex => (shEnds pk m sig ⟨2, hl⟩).getD i.val 0) =
      spTip pk.publicSeed (shIdx pk m sig) sig ⟨2, hl⟩ (spEnc pk.publicSeed (shIdx pk m sig) sig ⟨2, hl⟩
        (shS pk m sig 2)) := by
    funext i
    rw [sl_ends i.isLt (sh_signs hv ⟨2, hl⟩)]
    rfl
  rw [ht]
  rfl

/-- **The FORS key's last state's value at the check's honest names** is what layer `0` signs. -/
theorem sph_keyOut (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {p bb : E} {ρ : SphName → E} (hρ : ∀ x ∈ sphKNames, ρ x = sphHonest read (shData pk m sig) p bb x) :
    outputValue (spKeyState ρ 4) = slhVin pk m sig 0 := by
  rw [spKeyState_congr hρ 4 (by decide)]
  have hD := sph_kd (read := read) (p := p) (bb := bb) hv
  refine (spKeyState_value hD.qp0 (idx := shIdx pk m sig) ?_ (fun c => (shRoots pk m sig).getD c.val 0)
    fun c => sh_rootWindow (lt_of_lt_of_eq c.isLt (by decide))).trans rfl
  rw [(sphData_hx (read := read) (p := p) (bb := bb) (shData pk m sig)).1,
    show (shData pk m sig).idx = (shIdx pk m sig).val from rfl, Nat.mul_comm]

end Honest

end
end LeanVM.Guest.B1.Sig
