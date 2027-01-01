/-
  LeanVM.Guest.B1.Sig.XmssHonestP

  `verify_lean_xmss`'s prologue and digest at the honest words: the hinted words, the range rows,
  the claim's stores and the digest's row.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestWords
public import LeanVM.Guest.B1.Sig.XmssDigest
public import Security.GuestSoundness
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The prologue and the digest, honestly

`xdWords`: the honest words are what the rows read (`XmssWords`), for the numbers `xdHint` of the
claim's hint. So the prologue's commands hold, and the digest's row (`digest_row`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open HashSig LeanXmss
open LeanVM.Guest.Prover

@[expose] public section

section P

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xd_len_P : (xdP pk).length = 20 := by simp [xdP]

theorem xd_len_root : (xdRoot pk).length = 20 := by simp [xdRoot]

theorem xd_len_msg : m.bytes.toList.length = 40 := by simp

theorem xd_len_R : (xdR sig).length = 20 := by
  have h : sig.bytes.toList.length = 2264 := Vector.length_toList
  simp [xdR, h]

/-- The honest hint's numbers. -/
abbrev xdHint (pk : PublicKey) (m : Message) : Hint := .ofBytes (xdRoot pk) (xdP pk) m.bytes.toList

/-- The number of `R`'s last four bytes. -/
def xdRn (sig : Signature) : ℕ := leNat ((xdR sig).drop 16)

theorem xdRn_spec : xdRn sig < 2 ^ 32 ∧ leBytes (xdRn sig) 4 = (xdR sig).drop 16 := by
  have h1 := leNat_lt ((xdR sig).drop 16)
  have h2 := leBytes_leNat ((xdR sig).drop 16)
  rw [show ((xdR sig).drop 16).length = 4 by simp [xd_len_R]] at h1 h2
  exact ⟨h1, h2⟩

/-- **The honest words are what the rows read.** -/
theorem xdWords : XmssWords (xHonestAt rd p pk e m sig) (xdHint pk m) (xdRn sig) e.val :=
  ⟨Hint.ofBytes_ok xd_len_root, Hint.ofBytes_words xd_len_root.le (lowBytesWord_eq (by simp [xd_len_R])), xdRn_spec.1,
    e.isLt, fun _ _ ↦ rfl⟩

/-! ### The hinted words are in `K` -/

/-- **The hinted words are in `K`.** -/
theorem xInK_holds : Cmd.SatList rd (xHonestAt rd p pk e m sig) xInK := by
  have hH : ∀ i, IsInK (xHonestAt rd p pk e m sig (.h i)) := isInK_claimHint xd_len_root.le
  simp only [xInK, Cmd.satList_append, Cmd.satList_unroll]
  exact ⟨fun k _ _ ↦ ⟨⟨hH _, hH _⟩, trivial⟩, ⟨hH _, isInK_lowBytesWord _⟩, trivial⟩

/-! ### The range row -/

/-- **The range row holds.** -/
theorem xRange_holds : xRange.Sat rd (xHonestAt rd p pk e m sig) := by
  have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have hp : ∀ i < 5, ∃ n < 2 ^ 32, (xh i).eval (xHonestAt rd p pk e m sig) = word n 0 :=
    fun i hi ↦ ⟨_, c.ok.p i hi, c.words.p i hi⟩
  refine rangeRow_complete (by decide) ?_ rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide),
    _, c.rn_lt, c.words.r⟩

/-! ### The claim's cells -/

/-- **The claim's stores hold** when the five words at the pointer are the claim's cells. -/
theorem xClaim_holds (hc : ∀ i < 5, LoadHolds rd p i ((cellsOfBytes (Node.LeanXmssClaim.bytes (pk, m))).getD i 0)) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) xClaim := by
  have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have h : ∀ i < 5, LoadHolds rd p i ((gsig (fun i ↦ xHonestAt rd p pk e m sig (.h i))
      (xHonestAt rd p pk e m sig (.rnd 1))).getD i 0) := fun i hi ↦ by
    rw [c.words.gsig_eq c.ok, ← Hint.ofBytes_cells xd_len_root xd_len_P xd_len_msg]
    exact hc i hi
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), trivial⟩

/-! ### The digest's row -/

/-- **The digest's row holds.** -/
theorem xDigCmd_holds : xDigCmd.Sat rd (xHonestAt rd p pk e m sig) := by
  refine (xdWords.digest_row (Hint.ofBytes_msgBytes xd_len_msg).symm).mpr ⟨rfl, ?_⟩
  have hR : cellBytes (xHonestAt rd p pk e m sig (.rnd 0)) ++ leBytes (xdRn sig) 4 = xdR sig := by
    rw [show xHonestAt rd p pk e m sig (.rnd 0) = cellOfBytes ((xdR sig).take 16) from rfl,
      cellBytes_cellOfBytes (by simp [xd_len_R]), List.take_take, Nat.min_self, xdRn_spec.2, List.take_append_drop]
  rw [hR, Hint.ofBytes_pBytes xd_len_P, Hint.ofBytes_rootBytes xd_len_root]
  rfl

end P

end
end LeanVM.Guest.B1.Sig
