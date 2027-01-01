/-
  LeanVM.Guest.B1.Sig.XmssHonestData

  The data of an honest leanXMSS run in bytes, and the signature's hints (`xmssHints`) in terms of it.
-/

module

public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.ChainRows
public import Spec.Guest.Prover
public import LeanVM.Guest.XmssFields
import Common.LeanXmss.Codec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# An honest leanXMSS run, in bytes

A key `pk`, a leaf index `e`, a message `m` and a signature `sig` give the run's values as bytes
(`xdD` the digest, `xdWalk` a chain's value past its digit, `xdLeaf`, `xdNode`), and the signature's
hints are those values' words (`xmssHints_eq`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core.Value.Keccak
open LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Prover
open HashSig LeanXmss

@[expose] public section

section Data

variable (pk : PublicKey) (e : LeafIndex) (m : Message) (sig : Signature)

/-- `P`, the key's first twenty bytes. -/
def xdP : List UInt8 := pk.bytes.toList.take 20

/-- The root, the key's last twenty bytes. -/
def xdRoot : List UInt8 := pk.bytes.toList.drop 20

/-- The randomizer, the signature's twenty bytes from `4`. -/
def xdR : List UInt8 := (sig.bytes.toList.drop 4).take 20

/-- Chain `i`'s value in the signature. -/
def xdVal (i : ℕ) : List UInt8 := (sig.bytes.toList.drop (24 + 20 * i)).take 20

/-- The path's sibling at level `z`. -/
def xdSib (z : ℕ) : List UInt8 := (sig.bytes.toList.drop (1624 + 20 * z)).take 20

/-- The message digest's bytes. -/
def xdD : List UInt8 := xDigestBytes (xdR sig) (xdP pk) (xdRoot pk) m e.val

/-- Byte `g` of the digest. -/
def xdByte (g : ℕ) : ℕ := ((xdD pk e m sig).getD g 0).toNat

/-- Chain `i`'s value `k` steps past its digit. -/
def xdWalk (i k : ℕ) : List UInt8 :=
  kWalk (xChainPre (xdP pk) e.val i) (xDigit (xdD pk e m sig) i) k (xdVal sig i)

/-- Chain `i`'s end. -/
def xdEnd (i : ℕ) : List UInt8 := xdWalk pk e m sig i (3 - xDigit (xdD pk e m sig) i)

/-- The chain ends, the one-time key's values. -/
def xdEnds : List (List UInt8) := (List.range 80).map (xdEnd pk e m sig)

/-- The one-time key's input. -/
def xdKeyInput : List UInt8 := xLeafPre (xdP pk) e.val ++ (xdEnds pk e m sig).flatten

/-- The one-time key's leaf. -/
def xdLeaf : List UInt8 := kHash (xdKeyInput pk e m sig)

/-- Node `z` of the path. -/
def xdNode (z : ℕ) : List UInt8 := xTreeNode (xdP pk) e.val (xdSib sig) (xdLeaf pk e m sig) z

/-- The signature's hints, from the run's bytes. -/
def xdHints : List (String × Entry) :=
  let shifts := (List.range 4).map fun v ↦ e.val / 2 ^ (8 * v)
  [("lx_claim", claimHint (xdRoot pk) (xdP pk) m.bytes.toList),
    ("lx_rand", randomizerHint (xdR sig)),
    ("lx_index", shifts.map lowWord),
    ("lx_windows", shifts.map fun x ↦ count (x % 2 ^ 8)),
    ("lx_digits", digitHints ((List.range 80).map fun i ↦ xDigit (xdD pk e m sig) i)),
    ("wots_chain", (List.range 80).map fun i ↦ valueWord (xdVal sig i)),
    ("lx_stream", keyStream (xdEnds pk e m sig)),
    ("lx_sibs", (List.range 32).map fun l ↦ valueWord (xdSib sig l)),
    ("lx_q", lxQ e.val)]

theorem finRange_map_val {α : Type} (n : ℕ) (g : ℕ → α) :
    (List.finRange n).map (fun i : Fin n ↦ g i.val) = (List.range n).map g :=
  List.ext_getElem (by simp) fun i h1 h2 ↦ by simp

/-- The digest, as bytes. -/
theorem xdD_digest : littleEndianBytes 20 (Id.run (Fields.messageDigest (m := Id) keccakF1600 pk.fields.parameter pk.fields.root e m sig.fields.randomizer)) =
    xdD pk e m sig := by
  have h := xmssDigest_bytes pk.fields.parameter pk.fields.root e sig.fields m
  refine h.trans ?_
  rw [sig_randomizer_bytes, pk_parameter_bytes, pk_root_bytes]
  rfl

theorem xdDigit_eq (i : ChainIndex) :
    (digestDigits (Id.run (Fields.messageDigest (m := Id) keccakF1600 pk.fields.parameter pk.fields.root e m sig.fields.randomizer)) i).val =
      xDigit (xdD pk e m sig) i.val := by
  exact (digestDigits_xDigit _ i).trans (congrArg (fun L ↦ xDigit L i.val) (xdD_digest pk e m sig))

theorem xdEnd_eq (i : ChainIndex) :
    littleEndianBytes 20 (Id.run (Fields.recoverChain (m := Id) keccakF1600 pk.fields.parameter e i
      (digestDigits (Id.run (Fields.messageDigest (m := Id) keccakF1600 pk.fields.parameter pk.fields.root e m sig.fields.randomizer)) i)
      (sig.fields.chainValues i))) = xdEnd pk e m sig i.val := by
  rw [← xEnd_recover, xdDigit_eq, pk_parameter_bytes, sig_value_bytes]
  rfl

theorem xdEnds_eq : (List.finRange chainCount).map (fun i : ChainIndex ↦
    littleEndianBytes 20 (Id.run (Fields.recoverChain (m := Id) keccakF1600 pk.fields.parameter e i
      (digestDigits (Id.run (Fields.messageDigest (m := Id) keccakF1600 pk.fields.parameter pk.fields.root e m
        sig.fields.randomizer)) i) (sig.fields.chainValues i)))) = xdEnds pk e m sig :=
  (List.map_congr_left fun i _ ↦ xdEnd_eq pk e m sig i).trans (finRange_map_val chainCount (xdEnd pk e m sig))

theorem list9_congr {α : Type} {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : α}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6)
    (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) :
    [a1, a2, a3, a4, a5, a6, a7, a8, a9] = [b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

theorem xmssHints_eq (hidx : sig.fields.leafIndex = e) :
    xmssHintsFields pk.fields m sig.fields = xdHints pk e m sig := by
  unfold xmssHintsFields xdHints
  simp only [hidx]
  refine list9_congr (congrArg _ ?_) (congrArg _ ?_) rfl rfl (congrArg _ ?_) (congrArg _ ?_)
    (congrArg _ ?_) (congrArg _ ?_) rfl
  · exact congrArg₂ (fun a b ↦ claimHint a b m.bytes.toList) (pk_root_bytes pk) (pk_parameter_bytes pk)
  · exact congrArg randomizerHint (sig_randomizer_bytes sig)
  · exact congrArg digitHints ((List.map_congr_left fun i _ ↦ xdDigit_eq pk e m sig i).trans
      (finRange_map_val chainCount fun i ↦ xDigit (xdD pk e m sig) i))
  · exact (List.map_congr_left fun i _ ↦
      (congrArg E.ofBytes (sig_value_bytes sig i)).trans (ofBytes_value (by simp))).trans
      (finRange_map_val chainCount fun i ↦ valueWord (xdVal sig i))
  · exact congrArg keyStream (xdEnds_eq pk e m sig)
  · exact (List.map_congr_left fun i _ ↦
      (congrArg E.ofBytes (sig_sibling_bytes sig i)).trans (ofBytes_value (by simp))).trans
      (finRange_map_val logLifetime fun l ↦ valueWord (xdSib sig l))

/-! ## Lengths -/

theorem sig_length : sig.bytes.toList.length = 2264 := Vector.length_toList

theorem length_xdVal {i : ℕ} (hi : i < 80) : (xdVal sig i).length = 20 := by
  simp only [xdVal, List.length_take, List.length_drop, sig_length]
  omega

theorem length_xdSib {z : ℕ} (hz : z < 32) : (xdSib sig z).length = 20 := by
  simp only [xdSib, List.length_take, List.length_drop, sig_length]
  omega

theorem length_xdD : (xdD pk e m sig).length = 20 := length_kHash _

theorem length_xdWalk {i : ℕ} (hi : i < 80) (k : ℕ) : (xdWalk pk e m sig i k).length = 20 :=
  length_kWalk (length_xdVal sig hi) k _

theorem length_xdEnd {i : ℕ} (hi : i < 80) : (xdEnd pk e m sig i).length = 20 :=
  length_xdWalk pk e m sig hi _

theorem length_of_mem_xdEnds : ∀ v ∈ xdEnds pk e m sig, v.length = 20 := fun v hv ↦ by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact length_xdEnd pk e m sig (List.mem_range.mp hi)

theorem length_xdNode (z : ℕ) : (xdNode pk e m sig z).length = 20 := by
  cases z with
  | zero => exact length_kHash _
  | succ z =>
    rw [xdNode, xTreeNode]
    exact length_kstep _ _

theorem xdLeaf_eq : xLeaf (xdP pk) e.val (xEnd (xdP pk) e.val (xdD pk e m sig)
    (fun i : Fin chainCount ↦ xdVal sig i.val)) = xdLeaf pk e m sig := by
  have h : (List.ofFn fun i : Fin chainCount ↦ xdEnd pk e m sig i.val) = xdEnds pk e m sig := by
    rw [List.ofFn_eq_map]
    exact finRange_map_val chainCount (xdEnd pk e m sig)
  exact congrArg (fun L : List (List UInt8) ↦ kHash (xLeafPre (xdP pk) e.val ++ L.flatten)) h

/-- **A verifying signature**: the digest is a codeword and the path folds the leaf into the root. -/
theorem xd_check (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) :
    ∑ g ∈ Finset.range 20, digitSum4 (xdByte pk e m sig g) = 160 ∧
      xdNode pk e m sig 32 = xdRoot pk := by
  obtain ⟨h1, h2⟩ := (xmss_verify_iff_bytes pk m sig).mp hv
  rw [hidx] at h1 h2
  refine ⟨h1, ?_⟩
  have h3 := xdLeaf_eq pk e m sig
  unfold xdNode
  rw [← h3]
  exact h2

end Data

end
end LeanVM.Guest.B1.Sig
