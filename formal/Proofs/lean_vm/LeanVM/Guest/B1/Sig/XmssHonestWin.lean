/-
  LeanVM.Guest.B1.Sig.XmssHonestWin

  `verify_lean_xmss`'s four windows at the honest words (the range checks, the dispatches, the nodes' rows,
  the `q` pins and the `his` writes), and with them all its commands.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestG
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The windows, honestly

`xWindows_holds`: at `xHonestAt`, with every `g^i` below `256` defined and a signature that verifies,
the four windows' commands hold. Window `w`'s dispatch takes the arm of `e / 2^(8 w) % 256`; its
eight nodes' rows read node `z - 1`'s word and sibling `z - 1`'s and write node `z`'s, the last the
root's; its `q` cells are the hinted ones (`xh_lxQ`: entry `z` of window `u`'s, `addressWord`, is the part that its arm pins,
`lxPart`); `his[w]` is as the arm writes it.

`xmssRef_honest`: with the claim's cells at the pointer too, every command of `xmssRef` holds: the prologue
(`XmssHonestP`), the groups and the key (`XmssHonestG`) and the windows.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open HashSig LeanXmss LeanVM.Node
open LeanVM.Guest.Prover

@[expose] public section

/-! ## The `q` cells -/

/-- The chunks `f u`, for `u` from `1`, each `8 u` long: their length, and the entry `z` of chunk
`u` at `4 u (u - 1) + z - 1`. -/
theorem xh_chunks {α : Type} (f : ℕ → ℕ → α) (d : α) :
    ∀ n : ℕ, (((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).length = 4 * n * (n + 1)) ∧
      ∀ u z : ℕ, 1 ≤ u → u ≤ n → 1 ≤ z → z ≤ 8 * u →
        ((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).getD (4 * u * (u - 1) + z - 1) d =
          f u z
  | 0 => ⟨by simp, fun u z h1 h2 _ _ ↦ by omega⟩
  | n + 1 => by
    obtain ⟨ihl, ihg⟩ := xh_chunks f d n
    have hs : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [List.range'_concat, Nat.one_mul, Nat.add_comm]
    rw [hs, List.flatMap_append, List.flatMap_singleton]
    refine ⟨?_, fun u z h1 h2 hz1 hz2 ↦ ?_⟩
    · simp only [List.length_append, ihl, List.length_map, List.length_range']
      ring
    · by_cases hu : u ≤ n
      · have hlt : 4 * u * (u - 1) + z - 1 <
            ((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).length := by
          rw [ihl]
          obtain ⟨a, rfl⟩ : ∃ a, u = a + 1 := ⟨u - 1, by omega⟩
          have han : a + 1 ≤ n := hu
          have hm : 4 * (a + 1) * (a + 2) ≤ 4 * n * (n + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 han) (by omega)
          have e1 : 4 * (a + 1) * (a + 2) = 4 * (a + 1) * a + 8 * (a + 1) := by ring
          simp only [Nat.add_sub_cancel]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        exact ihg u z h1 hu hz1 hz2
      · have hu' : u = n + 1 := by omega
        subst hu'
        have hlen := ihl
        have hge : ((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).length ≤
            4 * (n + 1) * (n + 1 - 1) + z - 1 := by
          rw [ihl]
          have e1 : 4 * (n + 1) * n = 4 * n * (n + 1) := by ring
          simp only [Nat.add_sub_cancel]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ihl]
        have : 4 * (n + 1) * (n + 1 - 1) + z - 1 - 4 * n * (n + 1) = z - 1 := by
          simp only [Nat.add_sub_cancel]
          have : 4 * (n + 1) * n = 4 * n * (n + 1) := by ring
          omega
        rw [this]
        simp only [List.getElem?_map]
        rw [List.getElem?_range' (by omega)]
        simp only [Option.map_some, Option.getD_some]
        congr 1
        omega

section Q

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

/-- **The `q` cells**: window `u`'s cell for node `z`, `1 ≤ z ≤ 8 u`, is the address word its arm
pins. -/
theorem xh_lxQ {u z : ℕ} (hu1 : 1 ≤ u) (hu : u < 4) (hz1 : 1 ≤ z) (hz : z ≤ 8 * u) :
    xHonestAt rd p pk e m sig (.q (4 * u * (u - 1) + z - 1)) =
      wordN (lxPart u (e.val / 2 ^ (8 * u) % 256) z) := by
  have h := (xh_chunks (fun u z ↦ addressWord (if u + 1 = 4 then z else 0) ((e.val &&& (2 ^ 8 - 1) * 2 ^ (8 * u)) / 2 ^ z)) 0 3).2 u z hu1
    (by omega) hz1 hz
  show (lxQ e.val).getD _ 0 = _
  rw [show lxQ e.val = (List.range' 1 3).flatMap (fun u ↦ (List.range' 1 (8 * u)).map
    fun z ↦ addressWord (if u + 1 = 4 then z else 0) ((e.val &&& (2 ^ 8 - 1) * 2 ^ (8 * u)) / 2 ^ z)) from rfl, h, addressWord_eq (by split_ifs <;> omega),
    and_mask]
  rfl

end Q

/-! ## A window's arm -/

section Path

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

/-- **The index pins**: `his[w]` as arm `e / 2^(8 w) % 256` of window `w` writes it. -/
theorem xh_hisTerm {w : ℕ} (hw : w < 4) :
    (hisTerm w (e.val / 2 ^ (8 * w) % 256)).eval (xHonestAt rd p pk e m sig) = xHonestAt rd p pk e m sig (.his w) := by
  have he : e.val < 2 ^ 32 := e.isLt
  show _ = word (e.val / 2 ^ (8 * w)) 0
  by_cases h3 : w = 3
  · subst h3
    exact congrArg (word · 0) (Nat.mod_eq_of_lt (by omega))
  · have hs : e.val / 2 ^ (8 * w) = 2 ^ 8 * (e.val / 2 ^ (8 * (w + 1))) + e.val / 2 ^ (8 * w) % 256 := by
      rw [show 8 * (w + 1) = 8 * w + 8 by ring, pow_add, ← Nat.div_div_eq_div_mul]
      omega
    have ha : e.val / 2 ^ (8 * (w + 1)) < 2 ^ 24 :=
      (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega : 8 ≤ 8 * (w + 1))) (by norm_num)).trans_lt
        (by omega)
    rw [hisTerm_eval h3 ha (Nat.mod_lt _ (by norm_num)) (rfl : xHonestAt rd p pk e m sig (.his (w + 1)) = _), ← hs]

/-- **Node `z`'s honest word** is its value's, the root's too when the signature verifies. -/
theorem xh_node (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) (z : ℕ) :
    (xNode z).eval (xHonestAt rd p pk e m sig) = valueWord (xdNode pk e m sig z) := by
  unfold xNode
  split
  · rename_i h32
    rw [xdWords.root_eval, Hint.ofBytes_rootBytes xd_len_root, h32, (xd_check pk e m sig hv hidx).2]
  · rfl

/-- **Node `8 w + s`'s row holds** in the arm window `w` takes. -/
theorem xh_node_cmd (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) {w s : ℕ}
    (hw : w < 4) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    (xNodeCmd w (e.val / 2 ^ (8 * w) % 256) s).Sat rd (xHonestAt rd p pk e m sig) := by
  have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  obtain ⟨u, hu⟩ : ∃ u, 8 * w + s = u + 1 := ⟨8 * w + s - 1, by omega⟩
  have ha := nodeAddr_eval (ρ := xHonestAt rd p pk e m sig) c.index_lt
    (fun u hu1 hu4 z hz1 hz8 ↦ xh_lxQ hu1 hu4 hz1 hz8) (z := 8 * w + s) hw (by omega) (by omega)
  have hbit := testBit_index e.val (w := w) (j := s - 1) (by omega)
  rw [show 8 * w + (s - 1) = u by omega] at hbit
  -- the words of node `u` and of its sibling hold their values
  have hcur : WordHolds 20 ((Tm.v (.cur u)).eval (xHonestAt rd p pk e m sig)) ∧
      wordValue ((Tm.v (.cur u)).eval (xHonestAt rd p pk e m sig)) = xdNode pk e m sig u :=
    ⟨wordHolds_valueWord (length_xdNode pk e m sig u), wordValue_valueWord (length_xdNode pk e m sig u)⟩
  have hsib : WordHolds 20 ((Tm.v (.sib u)).eval (xHonestAt rd p pk e m sig)) ∧
      wordValue ((Tm.v (.sib u)).eval (xHonestAt rd p pk e m sig)) = xdSib sig u :=
    ⟨wordHolds_valueWord (length_xdSib sig (by omega)), wordValue_valueWord (length_xdSib sig (by omega))⟩
  have hn : (xNode (u + 1)).eval (xHonestAt rd p pk e m sig) = valueWord (kstep (xNodePre (xdP pk) e.val (u + 1))
      (if e.val.testBit u then xdSib sig u ++ xdNode pk e m sig u else xdNode pk e m sig u ++ xdSib sig u)) :=
    xh_node hv hidx (u + 1)
  simp only [xNodeCmd]
  rw [hu] at ha ⊢
  rw [Nat.add_sub_cancel]
  split
  · rw [ite_eq_right (by rw [hbit]; omega)] at hn
    refine (c.node_row (by omega) ha).mpr ⟨⟨hcur.1, hsib.1⟩, ?_⟩
    rw [Hint.ofBytes_pBytes xd_len_P, hn, hcur.2, hsib.2]
  · rw [ite_eq_left (hbit.mpr (by omega))] at hn
    refine (c.node_row (by omega) ha).mpr ⟨⟨hsib.1, hcur.1⟩, ?_⟩
    rw [Hint.ofBytes_pBytes xd_len_P, hn, hcur.2, hsib.2]

/-- **Arm `e / 2^(8 w) % 256` of window `w` holds**: its eight nodes, its `q` pins, its `his` write. -/
theorem xh_arm (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) {w : ℕ} (hw : w < 4) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (xWindowArm w (e.val / 2 ^ (8 * w) % 256)) := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨fun s h1 h9 ↦ ⟨xh_node_cmd hv hidx hw h1 (by omega), trivial⟩, ?_⟩, (xh_hisTerm hw).symm, trivial⟩
  split
  · trivial
  · rw [Cmd.satList_unroll]
    exact fun z hz1 hz2 ↦ ⟨xh_lxQ (by omega) hw (by omega) (by omega), trivial⟩

/-- **The four windows hold at the honest words**: each window's range check and dispatch. -/
theorem xWindows_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (unroll 0 4 xWindow) := by
  rw [Cmd.satList_unroll]
  refine fun w _ hw ↦ ⟨xh_windowRange hm w, match_honest (a := e.val / 2 ^ (8 * w) % 256)
    (by simpa using Nat.mod_lt _ (by norm_num)) rfl ?_, trivial⟩
  rw [List.getElem_map, List.getElem_range]
  exact xh_arm hv hidx hw

end Path

/-! ## The function -/

/-- **`verify_lean_xmss`'s commands hold at the honest words** of a verifying signature. -/
theorem xmssRef_honest {rd : Reader} {p : E} {pk : LeanXmss.PublicKey}
    {m : HashSig.Message} {sig : LeanXmss.Signature}
    (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    (hc : ∀ i < 5, LoadHolds rd p i ((cellsOfBytes (LeanXmssClaim.bytes (pk, m))).getD i 0))
    (hv : LeanXmss.verifyWithKeccak pk m sig = true) :
    Cmd.SatList rd (xHonest rd p pk m sig) xmssRef := by
  unfold xHonest
  simp only [xmssRef, Cmd.satList_append, and_assoc]
  exact ⟨xInK_holds, ⟨xRange_holds, trivial⟩, xClaim_holds hc, ⟨xDigCmd_holds, trivial⟩,
    xGroupRanges_holds hm, xGroups_holds hv rfl, xKey_holds, xWindows_holds hm hv rfl⟩

end
end LeanVM.Guest.B1.Sig
