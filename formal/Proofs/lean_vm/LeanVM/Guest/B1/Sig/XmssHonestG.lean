/-
  LeanVM.Guest.B1.Sig.XmssHonestG

  `verify_lean_xmss`'s codeword and one-time key at the honest words: the groups' range checks,
  dispatches, products and encodings, the chains' rows and the key's.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestP
public import LeanVM.Guest.B1.Sig.XmssSoundG
public import LeanVM.Guest.B1.Sig.KeyStreamHonest
import LeanVM.Core.Value.Tower
import LeanVM.Parameters.Generator
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The groups, the chains and the key, honestly

Chain `i` in the arm its group's byte takes starts from its digit `d` (`xDigit`): its words between
the steps are the walk's values, and the key's stream holds its end (`wotsChain_complete`,
`streamCells_hinted`); at the top digit it has no row. `xGroups_holds` is the groups' dispatches,
the digest and the digit sum, from a verifying signature, `xGroupRanges_holds` their range checks,
`xKey_holds` the key's rows.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open HashSig LeanXmss
open LeanVM.Guest.Prover

@[expose] public section

/-! ## Range checks -/

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xdByte_lt (g : ℕ) : xdByte pk e m sig g < 256 := UInt8.toNat_lt _

/-- **A group's range check.** -/
theorem xh_groupRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (g : ℕ) :
    Cmd.Sat rd (xHonestAt rd p pk e m sig) (xGroupRange g) :=
  range_honest hm (xdByte_lt g) le_rfl rfl rfl rfl rfl

/-- **A window's range check.** -/
theorem xh_windowRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (w : ℕ) :
    Cmd.Sat rd (xHonestAt rd p pk e m sig)
      (.range (.v (.win w)) (.v (.rcw w 0)) (.v (.rcw w 1)) (.v (.rcw w 2)) (.const (rangeBound 256))) :=
  range_honest hm (Nat.mod_lt _ (by norm_num)) le_rfl rfl rfl rfl rfl

/-- **The groups' range checks hold.** -/
theorem xGroupRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (unroll 0 20 fun g ↦ [xGroupRange g]) := by
  rw [Cmd.satList_unroll]
  exact fun g _ _ ↦ ⟨xh_groupRange hm g, trivial⟩

/-! ## The products and the encodings -/

/-- **A group's product** in the arm its byte takes. -/
theorem xh_prodTerm (g : ℕ) :
    (prodTerm g (xdByte pk e m sig g)).eval (xHonestAt rd p pk e m sig) =
      xHonestAt rd p pk e m sig (.prod g) :=
  prodTerm_eval (v := xdByte pk e m sig) fun hg ↦ by
    show gen ^ _ = _
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hg)]

/-- **A group's encoding** in the arm its byte takes. -/
theorem xh_encTerm (g : ℕ) :
    (encodeTerm .encd encConst g (xdByte pk e m sig g)).eval (xHonestAt rd p pk e m sig) =
      xHonestAt rd p pk e m sig (.encd g) :=
  encodeTerm_eval (v := xdByte pk e m sig) encConst_zero fun hg ↦ by
    show ∑ j ∈ Finset.range _, _ = _
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hg)]

/-- **The digest's word** is the encoding after the last group. -/
theorem xh_dig : xHonestAt rd p pk e m sig .dig = xHonestAt rd p pk e m sig (.encd 19) := by
  refine ((encd_word (v := xdByte pk e m sig) (fun g _ ↦ xdByte_lt g) rfl).trans (congrArg valueWord ?_)).symm
  have hD := length_xdD pk e m sig
  refine List.ext_getElem (by simp [hD]) fun g _ h ↦ ?_
  simp [xdByte, List.getD_eq_getElem?_getD, h]

/-! ## The chains -/

/-- **Chain `i` in the arm its group's byte takes**, from its digit. -/
theorem xh_chain_arm {i : ℕ} (hi : i < 80) : Cmd.SatList rd (xHonestAt rd p pk e m sig)
    (xChain i (xdByte pk e m sig (i / 4)) (xDigit (xdD pk e m sig) i)) := by
  have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  refine wotsChain_complete (fun j ↦ c.chain_row (by omega) j) (length_xdVal sig hi) (fun k ↦ ?_) ?_ <;>
    rw [Hint.ofBytes_pBytes xd_len_P]
  · rcases k with _ | k
    · rfl
    · exact ite_eq_left rfl
  · refine (streamCells_hinted (length_of_mem_xdEnds pk e m sig) (fun _ ↦ rfl) (by simpa [xdEnds] using hi)).trans ?_
    rw [show (xdEnds pk e m sig)[i]'(by simpa [xdEnds] using hi) = xdEnd pk e m sig i by simp [xdEnds]]
    rfl

/-! ## A group -/

/-- **Group `g`'s arm** at the honest words: its four chains, its product and its encoding. -/
theorem xh_lxGroup {g : ℕ} (hg : g < 20) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (lxGroup g (xdByte pk e m sig g)) := by
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun j _ hj ↦ ?_, (xh_prodTerm g).symm, (xh_encTerm g).symm, trivial⟩
  have h := xh_chain_arm (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) (i := 4 * g + j) (by omega)
  rw [xDigit, byteDigit, show (4 * g + j) / 4 = g by omega, show (4 * g + j) % 4 = j by omega] at h
  exact h

/-- **The groups** at the honest words: each dispatch takes the digest's byte, the digest is the last
encoding, and a verifying signature's digit sum is the target. -/
theorem xGroups_holds (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) xGroups := by
  rw [xGroups, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun g _ hg ↦ ⟨match_honest (a := xdByte pk e m sig g) (by simpa using xdByte_lt g) rfl ?_, trivial⟩,
    xh_dig, ?_, trivial⟩
  · rw [List.getElem_map, List.getElem_range]
    exact xh_lxGroup hg
  · show gen ^ _ = xTargetW
    rw [xTargetW_eq]
    exact congrArg _ (xd_check pk e m sig hv hidx).1

/-! ## The one-time key -/

/-- **The one-time key's rows hold** at the honest words: the blocks' states are the input's, and the
leaf is its hash. -/
theorem xKey_holds : Cmd.SatList rd (xHonestAt rd p pk e m sig) xKey := by
  have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  refine streamHash_hinted (values := xdEnds pk e m sig) (pre := xLeafPre (xdP pk) e.val) streamOk_80 (by simp [xdEnds])
    (length_of_mem_xdEnds pk e m sig) (by simpa only [Hint.ofBytes_pBytes xd_len_P] using c.leaf_row) (fun _ ↦ rfl)
    (fun _ ↦ rfl) rfl

end
end LeanVM.Guest.B1.Sig
