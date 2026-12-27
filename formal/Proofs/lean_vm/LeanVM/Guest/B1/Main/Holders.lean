/-
  LeanVM.Guest.B1.Main.Holders

  The raw signatures, by their marks, and the holders of `main`'s declared claims, by the marks in
  their slots: a raw signature's or the child's whose segment holds the mark; and the DA digest at
  the slot `da_pick`.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Facts.NodeRelation
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Decode
public import LeanVM.Guest.B1.Main.World
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.B1.Main.KidCoverAt
import LeanVM.Guest.B1.Digest.Range
import Common.LeanXmss.Bridge
import Common.LeanSphincs.Bridge
import Mathlib.Tactic.IntervalCases

/-!
# Decoded digests

* `SlotsHold`, `claimAt_slots`: slots holding cells, `claimCells` a slot, are the cells
  (`claimAt`);
* `claim_digest`, `xmss_digest`, `sphincs_digest`: a list of claims read at slots whose cells are
  `cells`, whose top limbs are zero, hashes as `cells` (`bytes_ofClaim`);
* `lean_pcs_digest`: a list of leanPCS statements read at slots whose cells are `cells`, the slots
  holding nothing past a statement's `40` bytes (`LeanPcsPadAt`), hashes as `cells`;
* `daDigestAt_of_loads`: a DA digest slot of `da_digests` of two loads, its bytes theirs;
* `deferOfCells_cells`, `fixedOfCells_cells`, `readCells_of_readsAt`: the deferred claims of
  `24` cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader}

/-! ## Slots -/

/-- The slots `o j`, `j < n`, of the table at `p` hold `cells`, `claimCells` a slot, its first ones. -/
def SlotsHold (rd : Reader) (p : E) (o : ℕ → ℕ) (n : ℕ) (cells : List E) : Prop :=
  cells.length = claimCells * n ∧ ∀ j < n, ∀ i < claimCells,
    LoadHolds rd p (slotCells * o j + i) (cells.getD (claimCells * j + i) 0)

private theorem claimCells_lt {j n i : ℕ} (hj : j < n) (hi : i < claimCells) :
    claimCells * j + i < claimCells * n := by
  have e : claimCells = 5 := rfl
  rw [e] at hi ⊢; omega

theorem slotsHold_of_slotsAt {p : E} {n : ℕ} {cells : List E} (h : SlotsAt rd p cells)
    (hl : cells.length = claimCells * n) : SlotsHold rd p id n cells := by
  refine ⟨hl, fun j hj i hi => ?_⟩
  have := h (claimCells * j + i) (by rw [hl]; exact claimCells_lt hj hi)
  rw [slotAt_claim j hi] at this
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact claimCells_lt hj hi),
    Option.getD_some]

/-- A child's list's slots hold its cells, its offsets being slots' (`Windows.dvd`). -/
theorem KidList.slotsHold {table base limit d0 d1 : E} {n : ℕ} {mono : Bool}
    {o : ℕ → ℕ} {cells : List E}
    (h : KidList rd table base limit n mono o cells d0 d1)
    (hd : ∀ j < n, slotCells * (o j / slotCells) = o j) :
    SlotsHold rd table (fun j => o j / slotCells) n cells :=
  ⟨h.len, fun j hj i hi => by rw [hd j hj]; exact (h.entry j hj).2.2 i hi⟩

/-- A slot's five cells. -/
theorem claimAt_slots {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells)
    {j : ℕ} (hj : j < n) :
    claimAt rd p (o j) = Vector.ofFn fun i : Fin 5 ↦ cells.getD (5 * j + i) 0 := by
  unfold claimAt
  congr 1
  funext i
  rw [cellAt_eq_memAt, memAt_of_load (h.2 j hj i i.isLt)]

/-- A slot's cells whose top limbs are zero are canonical. -/
theorem canonical_slot {cells : List E} {j : ℕ} (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    Canonical (Vector.ofFn fun i : Fin 5 ↦ cells.getD (5 * j + i) 0) :=
  fun i => by simpa using limb2_getD ht (5 * j + i)

/-- **A list of claims read at the slots `o j` of a table hashes as the slots' cells** when each
claim is canonical, for a reading `ofClaim` whose canonical claims' bytes are their cells'. -/
theorem claim_digest {α : Type} {ofClaim : Claim → α} {bytes : α → List UInt8}
    (hb : ∀ c, Canonical c → bytes (ofClaim c) = Node.cellBytes c) {p : E} {o : ℕ → ℕ} {n : ℕ}
    {cells : List E} (h : SlotsHold rd p o n cells) (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest bytes ((List.range n).map fun j => ofClaim (claimAt rd p (o j))) =
      keccak256 (cellsBytes cells) := by
  unfold claimListDigest claimListPreimage
  rw [← claims_bytes cells n h.1, List.flatMap_map, List.flatMap_map, List.flatMap_def, List.flatMap_def]
  refine congrArg (fun l => keccak256 (List.flatten l)) (List.map_congr_left fun j hj => ?_)
  rw [claimAt_slots h (List.mem_range.mp hj)]
  exact hb _ (canonical_slot ht)

theorem xmss_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanXmssClaim.bytes ((List.range n).map fun j => xmssAt rd p (o j)) =
      keccak256 (cellsBytes cells) :=
  claim_digest (ofClaim := LeanXmssClaim.ofClaim) (fun _ hc => LeanXmssClaim.bytes_ofClaim hc) h ht

theorem sphincs_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanSphincsClaim.bytes ((List.range n).map fun j => sphincsAt rd p (o j)) =
      keccak256 (cellsBytes cells) :=
  claim_digest (ofClaim := LeanSphincsClaim.ofClaim) (fun _ hc => LeanSphincsClaim.bytes_ofClaim hc) h ht

theorem xmss_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold rd p id n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanXmssClaim.bytes ((List.range n).map (xmssAt rd p)) = keccak256 (cellsBytes cells) :=
  xmss_digest h ht

theorem sphincs_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold rd p id n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanSphincsClaim.bytes ((List.range n).map (sphincsAt rd p)) =
      keccak256 (cellsBytes cells) :=
  sphincs_digest h ht

/-- **A list of leanPCS statements read at the slots `o j` of a table hashes as the slots' cells**
when every slot holds nothing past a statement's `40` bytes (`LeanPcsPadAt`): a slot is read as its
first `40` bytes, and its statement's `80` bytes in the list end with `40` zeros. -/
theorem lean_pcs_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E}
    (h : SlotsHold rd p o n cells) (hpad : ∀ j < n, LeanPcsPadAt rd p (o j)) :
    claimListDigest leanPcsStatementBytes ((List.range n).map fun j => leanPcsAt rd p (o j)) =
      keccak256 (cellsBytes cells) := by
  have hp : ∀ j < n, (cells.getD (5 * j + 2) 0).limb 1 = 0 ∧ cells.getD (5 * j + 3) 0 = 0 ∧
      cells.getD (5 * j + 4) 0 = 0 := by
    intro j hj
    have := hpad j hj
    unfold LeanPcsPadAt at this
    rwa [cellAt_eq_memAt, memAt_of_load (h.2 j hj 2 (by decide)),
      memAt_of_load (h.2 j hj 3 (by decide)), memAt_of_load (h.2 j hj 4 (by decide))] at this
  unfold claimListDigest claimListPreimage
  rw [← lean_pcs_bytes cells n h.1 hp]
  refine congrArg (fun l : List LeanPcs.Statement => keccak256 (l.flatMap leanPcsStatementBytes))
    (List.map_congr_left fun j hj => ?_)
  rw [leanPcsAt, claimAt_slots h (List.mem_range.mp hj)]

theorem lean_pcs_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold rd p id n cells)
    (hpad : ∀ j < n, LeanPcsPadAt rd p j) :
    claimListDigest leanPcsStatementBytes ((List.range n).map (leanPcsAt rd p)) =
      keccak256 (cellsBytes cells) :=
  lean_pcs_digest h hpad

/-! ## DA digests -/

/-- Two zero cells decode to the zero digest. -/
theorem digestOfCells_zero : digestOfCells 0 0 = zeroDigest := by
  simp only [digestOfCells, zeroDigest, limb_zero]
  rfl

/-- A DA digest slot of `da_digests` holding the cells `d0`, `d1` decodes to their digest, whose
bytes are theirs. -/
theorem daDigestAt_of_loads {σ : Val} {k : ℕ} {d0 d1 : E}
    (h0 : LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * k) d0) (h1 : LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * k + 1) d1) :
    daDigestAt rd σ k = digestOfCells d0 d1 ∧
      digestBytes (daDigestAt rd σ k) = cellsBytes [d0, d1] := by
  have e : daDigestAt rd σ k = digestOfCells d0 d1 := by
    unfold daDigestAt
    rw [cellAt_eq_memAt, memAt_of_load h0, memAt_of_load h1]
  exact ⟨e, by rw [e, digestBytes_ofCells]⟩

/-! ## The statement -/

theorem digestBytes_of_cells {d : Digest256} {a b : E} (h : [a, b] = digestCells d) :
    digestBytes d = cellsBytes [a, b] := by
  rw [digestBytes_eq_cells]
  simp only [digestCells, List.cons.injEq, and_true] at h
  rw [h.1, h.2]

/-! ## Deferred claims of 24 cells -/

theorem readCells_of_readsAt {p : E} {cells : List E} (h : ReadsAt rd p cells) (hl : cells.length = 24) :
    readCells rd p 24 = cells := by
  rw [readCells_eq_memRun, ← hl, ← readsAt_memRun h]

theorem deferOfCells_cells {cells : List E} (hl : cells.length = 24) :
    (deferOfCells cells).toWords = cells := by
  have hb : bytecodeVars = 23 := rfl
  unfold deferOfCells BytecodeClaim.toWords
  rw [hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only
  rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]

theorem deferOfCells_point {cells : List E} (hl : cells.length = 24) :
    (deferOfCells cells).bytecodePoint.length = bytecodeVars := by
  simp [deferOfCells, hl, bytecodeVars]

theorem fixedOfCells_cells {f : BytecodeClaim} (hl : f.bytecodePoint.length = bytecodeVars) :
    fixedOfCells (BytecodeClaim.toWords f) = f := by
  have hb : bytecodeVars = 23 := rfl
  unfold fixedOfCells BytecodeClaim.toWords
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
  simp

end
end LeanVM.Guest.B1.Main

/-!
# `main`, soundly, its witness decoded

`Final.lean`'s `main_sound_C`, given `exponent_tables`' statement (B1-a), reads these. From a run of the body (`main_facts`), the children's records (`kid_rec`), the claim
tables' writers (`writers`), every slot its writer's (`Writers.onto`):

* the statement's digest (`own_digest`): the bytes `statement_digest` hashes are the decoded
  statement's (`statementDigest_of_parts`), and its two cells are the public input's;
* each child's statement's digest (`kid_digest`), so each child's proof is the deferring
  verifier's on the decoded child's statement (`verify_sub`'s contract);
* the raw signatures, each at the slot its mark is in, verify; every declared signature claim's
  holder, by the mark in its slot: a raw signature or the child whose segment holds the mark
  (`signatures_held`);
* the raw leanPCS statement, the statement its check wrote in the slot its mark is in, its
  opening proofs accepted; every declared statement's holder, likewise (`lean_pcs_held`); and the node's raw
  claims, at most a statement's (`raw_lean_pcs_capped`);
* the DA digest, by the slot `da_pick`: the direct DA check's claim, zeros, or a child's
  (`da_rel`);
* the deferred claim: the leaf's zero point, or the batching (`aggregate_claims`' contract).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader} {σ : Val} {K : ℕ → KidRec}

theorem digestBytes_decIv (σ : Val) :
    digestBytes (decIv σ) = cellsBytes [σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]"))] := digestBytes_ofCells _ _

theorem gLog_lg (σ : Val) (v : ℕ) : gLog (σ (.n v)) = lg σ v := (lg_eq_gLog σ v).symm

/-! ## The statement's digest -/

/-- The DA digest at the slot `da_pick` holds the cells `statement_digest` reads. -/
theorem pick_cells (MF : MainFacts C rd σ) :
    LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * lg σ (val% «main» "da_pick")) (σ (.n (val% «main» "own_0~2"))) ∧
      LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * lg σ (val% «main» "da_pick") + 1) (σ (.n (val% «main» "own_0~3"))) := by
  obtain ⟨h0, h1⟩ := MF.dacells
  rw [MF.picked, loadHolds_gen_pow_iff] at h0 h1
  rw [Nat.add_zero] at h0
  exact ⟨h0, h1⟩

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader} {σ : Val} {K : ℕ → KidRec}

/-! ## A child's statement's digest -/

/-- **Child `c`'s statement's digest** is the one its `statement_digest` call computes, the leanPCS
table's slots holding nothing past a statement's `40` bytes (`LeanPcsPadZero`). -/
theorem kid_digest (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c))
    {rx rs rp : ℕ → ℕ} {wX : List E → LeanXmssClaim × LeanXmss.Signature}
    {wS : List E → LeanSphincsClaim × Sphincs.Signature} {wP : List E → List OpenedLeanPcsClaim}
    (hR : RawSlots rd σ wX wS wP rx rs rp) (hW : MainWriters rd σ K rx rs rp)
    (hpad : LeanPcsPadZero rd σ) {c : ℕ} (hc : c < lg σ 9) :
    [(K c).p0, (K c).p1] = digestCells (statementDigest (decIv σ) (kidStmt rd σ c)) := by
  have k := hK c hc
  rw [kidStmt_eq MF hK hW hc]
  have hxd : digestBytes (claimListDigest LeanXmssClaim.bytes
      ((List.range ((K c).len 0)).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).slot 0 j))) =
      cellsBytes [(K c).c0 0, (K c).c1 0] := by
    rw [xmss_digest (p := σ (.n (val% «main» "lx_table"))) (o := (K c).slot 0)
      ((k.list 0 (by omega)).slotsHold fun j hj => kid_off MF hK hR hc (by omega) hj)
      (k.list 0 (by omega)).tops]
    exact digestBytes_of_cells (k.list 0 (by omega)).dig
  have hsd : digestBytes (claimListDigest LeanSphincsClaim.bytes
      ((List.range ((K c).len 1)).map fun j =>
        sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).slot 1 j))) =
      cellsBytes [(K c).c0 1, (K c).c1 1] := by
    rw [sphincs_digest (p := σ (.n (val% «main» "lean_sphincs_table"))) (o := (K c).slot 1)
      ((k.list 1 (by omega)).slotsHold fun j hj => kid_off MF hK hR hc (by omega) hj)
      (k.list 1 (by omega)).tops]
    exact digestBytes_of_cells (k.list 1 (by omega)).dig
  have hpp : ∀ j < (K c).len 2, LeanPcsPadAt rd (σ (.n (val% «main» "pc_table"))) ((K c).slot 2 j) :=
    fun j hj => hpad _ (by rw [(slots_eq MF).2.2]; exact (kid_w MF hK hc (r := 2) (by omega) hj).slot_lt)
  have hpd : digestBytes (claimListDigest leanPcsStatementBytes
      ((List.range ((K c).len 2)).map fun j => leanPcsAt rd (σ (.n (val% «main» "pc_table"))) ((K c).slot 2 j))) =
      cellsBytes [(K c).c0 2, (K c).c1 2] := by
    rw [lean_pcs_digest (p := σ (.n (val% «main» "pc_table"))) (o := (K c).slot 2)
      ((k.list 2 (by omega)).slotsHold fun j hj => kid_off MF hK hR hc (by omega) hj) hpp]
    exact digestBytes_of_cells (k.list 2 (by omega)).dig
  have hda := (daDigestAt_of_loads k.da0 k.da1).2
  have hdef :
      (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)).toWords = (K c).defer := by
    rw [readCells_of_readsAt k.defreads k.deflen]; exact deferOfCells_cells k.deflen
  have hst := statementDigest_of_parts (iv := decIv σ)
    (s := ⟨⟨(List.range ((K c).len 0)).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).slot 0 j),
        (List.range ((K c).len 1)).map fun j =>
          sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).slot 1 j),
        (List.range ((K c).len 2)).map fun j => leanPcsAt rd (σ (.n (val% «main» "pc_table"))) ((K c).slot 2 j),
        daDigestAt rd σ c⟩,
       deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)⟩)
    (digestBytes_decIv σ) hxd hsd hpd hda hdef
  rw [k.pdig, hst]

end
end LeanVM.Guest.B1.Main

/-!
# The raw signatures and the declared claims' holders

`signatures_held`: the decoded witness (`decWit`) holds the decoded claims (`decStmt`), as
`SignatureClaimsHeld` asks. The `j`-th raw leanXMSS signature is read at the slot holding the mark
`j` (`slotOf`, the writer's slot `slOf … j`, `slotOf_raw`; no other writer stores a raw
signature's mark, `slot_raw`): its writer's check is at that slot (`CalleesWC.xmss`), so it
verifies its slot's claim (`xmss_raw_verify`); likewise for leanSPHINCS at the mark `n_raw_x + j`
(`sphincs_raw_verify`). A slot of region `r` has its writer (`Writers.onto`), of that region: a raw
check of the region, at the slot holding its mark (`raw_slotOf`), or an entry of a child's list of
the region (`writer`). Every holder's reading is its slot's read back (`xmssAt`, `kidStmt_eq`) and
the declared slots are distinct, so the declared readings are a sub-multiset of the holders'
(`map_range_subperm`, `covered_of`): `xmss_covered`, `sphincs_covered`.

Every cell of a claim list the guest hashes has a zero top limb (`MainFacts.xlist`), so the five cells
of each declared claim's slot are canonical and the claim's bytes are its slot's cells
(`bytes_ofClaim`), which `statement_digest` hashes: `own_digest`.

`lean_pcs_held`: the same argument on the third region. The `j`-th raw leanPCS statement is the one in
the slot holding the mark `n_raw_x + n_raw_s + j` (`rawLeanPcsSlot`, `rawLeanPcsSlot_eq`); by its check's
contract (`CalleesWC.leanPcs`, read in `raw_slots`) the cells in the statement's slot hold the statement
of its claims and every opening proof is accepted (`lean_pcs_raw_out`). A node has at most one
(`MainFacts.rawpOne`), whose claims the decoder names (`rawLeanPcsClaims`): their statement is the one
in its slot (`lean_pcs_raw_statement`), every opening proof accepted (`lean_pcs_raw_verify`), and they are at most
`LeanPcs.maxClaimsPerStatement` (`raw_lean_pcs_capped`).
The declared statements are covered as the claims are, on the third region (`lean_pcs_covered`). A
list's hash absorbs a slot's `80` bytes, so the digests are the
decoded statements' on slots holding nothing past a statement's `40` bytes (`LeanPcsPadZero`, which
`own_digest` and `kid_digest` take): `main_loop6` checks every slot of the table (`leanPcsPadZero`).

`da_rel`: the DA digest at the slot `da_pick` is, with the direct DA check, the
node's own slot, the digest of the claim `da_verify` returns (`CalleesWC.da` opens it); without it,
the node's own slot's zeros or child `da_pick`'s digest.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader} {σ : Val} {Kr : ℕ → KidRec}

/-- **The claim at a slot**, from the loads of its cells (`Sig.ClaimAt`). -/
theorem slot_claimAt {p : E} {k : ℕ} {c : Claim} (h : Sig.ClaimAt rd (p * gen ^ (slotCells * k)) c) :
    claimAt rd p k = c := by
  unfold claimAt
  apply Vector.ext
  intro i hi
  have hl := (loadHolds_mul_gen_pow _ _ _ _ _).mp (h i hi)
  rw [Vector.getElem_ofFn, cellAt_eq_memAt, memAt_of_load (k := slotLen * k + i) hl]
  simp [List.getD_eq_getElem?_getD, hi]

/-- **The claims of distinct slots are a sub-multiset of their holders' claims**: when every slot
below `n` is in the list `S` of the holders' slots, the claims of the slots below `n` are a
sub-multiset of the holders' claims, each holder's claim its slot's. -/
theorem map_range_subperm {α : Type} {n : ℕ} {S : List ℕ} (F : ℕ → α) (h : ∀ k < n, k ∈ S) :
    ((List.range n).map F).Subperm (S.map F) := by
  obtain ⟨l, hp, hs⟩ := List.nodup_range.subperm fun k hk => h k (List.mem_range.mp hk)
  exact ⟨l.map F, hp.map F, hs.map F⟩

/-- A decoded child's statement, an equation to rewrite with, so that the kernel never unfolds `kidStmt`. -/
theorem decKid_statement {wV : List E → Proof} (c : ℕ) : (decKid rd σ wV c).statement = kidStmt rd σ c :=
  rfl

section Held

variable (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (Kr c)) {rx rs rp : ℕ → ℕ}
  (hW : MainWriters rd σ Kr rx rs rp)
include MF hW

/-- **The slot of a region holding a raw writer's mark** is its writer's, relative to the region
`[lo, lo + len)` its slot lies in. -/
theorem slotOf_raw {lo len m : ℕ} (hm : m < (segsOf σ Kr).raws)
    (h1 : lo ≤ slOf σ Kr rx rs rp m) (h2 : slOf σ Kr rx rs rp m < lo + len)
    (hlen : lo + len ≤ LXS σ + LSS σ + LPS σ) :
    slotOf rd σ lo len m = slOf σ Kr rx rs rp m - lo := by
  have hRT := (segsOf σ Kr).a_mono (Nat.zero_le (segsOf σ Kr).NC)
  rw [hW.total, Segs.a.eq_1] at hRT
  unfold slotOf
  refine find_unique (by omega) ?_ (fun t ht hp => ?_)
  · simp only [markOf_eq MF, decide_eq_true_eq, Nat.add_sub_cancel' h1]
    rw [markAt_sl hW (by omega), (segsOf σ Kr).wmark_raw hm]
  · simp only [markOf_eq MF, decide_eq_true_eq] at hp
    have := slot_raw hW (show lo + t < LXS σ + LSS σ + LPS σ by omega) hm hp
    omega

/-- **The writer of slot `k` of region `r`** (`Writers.onto`): a raw check, at the slot holding its mark, or an
entry of a child's list. -/
theorem writer {r k : ℕ} (hr : r ≤ 2) (hk : k < byRegion (LXS σ) (LSS σ) (LPS σ) r) :
    (∃ j < byRegion (lg σ 2) (lg σ 5) (lg σ 8) r,
        slotOf rd σ (regionLo (LXS σ) (LSS σ) r) (byRegion (LXS σ) (LSS σ) (LPS σ) r)
          ((segsOf σ Kr).rawLo r + j) = k) ∨
      ∃ c < lg σ 9, ∃ j < (Kr c).len r, (Kr c).slot r j = k := by
  have hend := regionLo_end (X := LXS σ) (Y := LSS σ) (Z := LPS σ) hr
  obtain ⟨m, hm, hsm⟩ := hW.onto (regionLo (LXS σ) (LSS σ) r + k) (by omega)
  have hreg : (segsOf σ Kr).region m = r :=
    (hW.reg m hm).unique ⟨by omega, by omega⟩ (region_le _ _) hr
  rcases (segsOf σ Kr).raw_or_entry (by rw [hW.total]; exact hm) with
    ⟨r', hr', j, hj, rfl⟩ | ⟨c, hc, r', hr', j, hj, rfl⟩
  · -- a raw check of the slot's region
    obtain ⟨hlt, e⟩ := (segsOf σ Kr).raw hr' hj
    rw [e] at hreg
    subst hreg
    refine Or.inl ⟨j, hj, ?_⟩
    rw [slotOf_raw MF hW hlt (by omega) (by omega) hend, hsm, Nat.add_sub_cancel_left]
  · -- an entry of a child's list of the slot's region
    rw [((segsOf σ Kr).entry hc hr' hj).2] at hreg
    subst hreg
    have := slOf_kid (σ := σ) (K := Kr) (rx := rx) (rs := rs) (rp := rp) hc hr' hj
    exact Or.inr ⟨c, hc, j, hj, by omega⟩

variable {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature}
  {wS : List E → LeanSphincsClaim × Sphincs.Signature}
  {wP : List E → List OpenedLeanPcsClaim}
  {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof}
  {wA : List E → BatchingHints}

include hK in
/-- **The offset of raw check `j` of region `r` is that of the slot holding its mark.** -/
theorem raw_slotOf (hR : RawSlots rd σ wX wS wP rx rs rp) {r j : ℕ} (hr : r ≤ 2)
    (hj : j < byRegion (lg σ 2) (lg σ 5) (lg σ 8) r) :
    slotCells * slotOf rd σ (regionLo (LXS σ) (LSS σ) r) (byRegion (LXS σ) (LSS σ) (LPS σ) r)
      ((segsOf σ Kr).rawLo r + j) = byRegion rx rs rp r j := by
  have hs := slOf_raw (σ := σ) (K := Kr) (rx := rx) (rs := rs) (rp := rp) hr hj
  -- the check's slot is in its region
  have h1 : regionLo (LXS σ) (LSS σ) r ≤ slOf σ Kr rx rs rp ((segsOf σ Kr).rawLo r + j) := by
    rw [hs]; exact Nat.le_add_right _ _
  have h2 : slOf σ Kr rx rs rp ((segsOf σ Kr).rawLo r + j) <
      regionLo (LXS σ) (LSS σ) r + byRegion (LXS σ) (LSS σ) (LPS σ) r := by
    rw [hs]; exact Nat.add_lt_add_left (hR.win (K := Kr) hr hj).slot_lt _
  rw [slotOf_raw MF hW ((segsOf σ Kr).raw hr hj).1 h1 h2 (regionLo_end hr), hs, Nat.add_sub_cancel_left]
  exact raw_off MF hK hR hr hj

include hK in
/-- **The claim at a raw leanXMSS check's slot is the one its check writes**, the slot the one
holding its mark. -/
theorem xmss_raw_claim (hR : RawSlots rd σ wX wS wP rx rs rp) {j : ℕ} (hj : j < lg σ 2) :
    (rawXmss σ wX j).1.toClaim = claimAt rd (σ (.n (val% «main» "lx_table"))) (slotOf rd σ 0 (LXS σ) j) := by
  have hq := raw_slotOf MF hK hW hR (r := 0) (by omega) hj
  simp only [regionLo_eq, byRegion_eq, segsOf_rawLo, Nat.zero_add] at hq
  rw [slot_claimAt (c := (rawXmss σ wX j).1.toClaim)]
  rw [hq]; exact claimAt_of_xmssOut (hR.x j hj).2

include hK in
/-- **The claim at a raw leanSPHINCS check's slot is the one its check writes**, the slot the one
holding its mark `n_raw_x + j`. -/
theorem sphincs_raw_claim (hR : RawSlots rd σ wX wS wP rx rs rp) {j : ℕ} (hj : j < lg σ 5) :
    (rawSphincs σ wS j).1.toClaim =
      claimAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (slotOf rd σ (LXS σ) (LSS σ) (lg σ 2 + j)) := by
  have hq := raw_slotOf MF hK hW hR (r := 1) (by omega) hj
  simp only [regionLo_eq, byRegion_eq, segsOf_rawLo] at hq
  rw [slot_claimAt (c := (rawSphincs σ wS j).1.toClaim)]
  rw [hq]; exact claimAt_of_sphincsOut (hR.s j hj).2

omit MF hW in
/-- **Every raw leanXMSS signature verifies its claim.** -/
theorem xmss_raw_verify (hm : MemOk rd) (MF : MainFacts C rd σ)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wP wD wV wA).xmssSignatures,
      LeanXmss.verify raw.1.1 raw.1.2 raw.2 = true := by
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hraw
  rw [List.mem_range, nRawX_eq] at hj
  obtain ⟨s, -, -, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj)) _ _ _ rfl
  rw [LeanXmss.verify_eq_verifyWithKeccak]
  exact hout.2

omit MF hW in
/-- **Every raw leanSPHINCS signature verifies its claim.** -/
theorem sphincs_raw_verify (hm : MemOk rd) (MF : MainFacts C rd σ)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wP wD wV wA).sphincsSignatures,
      Sphincs.verify raw.1.1 raw.1.2 raw.2 = true := by
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hraw
  rw [List.mem_range, nRawS_eq] at hj
  have hc := cw.sphincs _ (MF.raws j hj)
  have e : rawSphincs σ wS j = wS (gen ^ j :: rawSArgs σ) := rfl
  generalize wS (gen ^ j :: rawSArgs σ) = r at hc e
  rw [rawSArgs] at hc
  obtain ⟨s, -, -, hout⟩ := rawS_of_out hm hc
  rw [e]
  rw [Sphincs.verify_eq_verifyWithKeccak]
  exact hout.2 hm MF.bytes

/-! ### The raw leanPCS statement -/

include hK

omit hK hW in
/-- The slot of the raw leanPCS statement `j`, in the regions' sizes. -/
theorem rawLeanPcsSlot_region (j : ℕ) :
    rawLeanPcsSlot rd σ j = slotOf rd σ (LXS σ + LSS σ) (LPS σ) (lg σ 2 + lg σ 5 + j) := by
  obtain ⟨eX, eS, eP⟩ := slots_eq MF
  unfold rawLeanPcsSlot
  rw [nRawX_eq, nRawS_eq, eX, eS, eP]

/-- **A raw leanPCS statement's offset is that of the slot holding its mark** (`rawLeanPcsSlot`). -/
theorem rawLeanPcsSlot_eq (hR : RawSlots rd σ wX wS wP rx rs rp) {j : ℕ} (hj : j < lg σ 8) :
    slotLen * rawLeanPcsSlot rd σ j = rp j := by
  have hq := raw_slotOf MF hK hW hR (r := 2) (by omega) hj
  simp only [regionLo_eq, byRegion_eq, segsOf_rawLo] at hq
  rw [rawLeanPcsSlot_region MF]
  exact hq

/-- **Every raw leanPCS statement's check**: the first three cells of its slot hold the statement
of the claims `wP` names at the call's words, every opening proof accepted (`RawSlots.p`, from
`CalleesWC.leanPcs`). -/
theorem lean_pcs_raw_out (hR : RawSlots rd σ wX wS wP rx rs rp) {j : ℕ} (hj : j < lg σ 8) :
    LeanPcs.LeanPcsStatementOut rd
      (σ (.n (val% «main» "pc_table")) * gen ^ (slotLen * rawLeanPcsSlot rd σ j))
      (wP [σ (.n (val% «main» "pc_table")) * gen ^ (slotLen * rawLeanPcsSlot rd σ j), tabsW σ]) := by
  rw [rawLeanPcsSlot_eq MF hK hW hR hj]
  exact (hR.p j hj).2

/-- **The raw leanPCS statement is the statement of the decoded claims**: with a raw statement, the
one its check wrote in its slot; without one, the decoded claims are none and have no statement. -/
theorem lean_pcs_raw_statement (hR : RawSlots rd σ wX wS wP rx rs rp) :
    (LeanPcs.statement ((rawLeanPcsClaims rd σ wP).map (·.1))).toList =
      (List.range (nRawP σ)).map fun j =>
        leanPcsAt rd (σ (.n (val% «main» "pc_table"))) (rawLeanPcsSlot rd σ j) := by
  unfold rawLeanPcsClaims
  rw [nRawP_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp MF.rawpOne with h0 | h1
  · rw [h0, ite_eq_right (by decide), List.map_nil, LeanPcs.statement_nil]
    rfl
  · rw [h1, ite_eq_left rfl, leanPcsArgs, (leanPcsAt_of_out (lean_pcs_raw_out MF hK hW hR (by omega))).1,
      List.range_one]
    rfl

/-- **Every opening proof of the decoded raw leanPCS claims is accepted.** -/
theorem lean_pcs_raw_verify (hR : RawSlots rd σ wX wS wP rx rs rp) :
    ∀ opening ∈ (decWit σ rd wX wS wP wD wV wA).leanPcsClaims,
      LeanPcs.verify opening.1 opening.2 = true := by
  show ∀ opening ∈ rawLeanPcsClaims rd σ wP, _
  unfold rawLeanPcsClaims
  rw [nRawP_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp MF.rawpOne with h0 | h1
  · rw [h0, ite_eq_right (by decide)]
    exact fun _ h => absurd h List.not_mem_nil
  · rw [h1, ite_eq_left rfl, leanPcsArgs]
    exact (leanPcsAt_of_out (lean_pcs_raw_out MF hK hW hR (by omega))).2

/-- **A node's raw leanPCS claims are at most `LeanPcs.maxClaimsPerStatement`**: those of its one
raw statement, whose count the check bounds. -/
theorem raw_lean_pcs_capped (hR : RawSlots rd σ wX wS wP rx rs rp) :
    (decWit σ rd wX wS wP wD wV wA).leanPcsClaims.length ≤ LeanPcs.maxClaimsPerStatement := by
  show (rawLeanPcsClaims rd σ wP).length ≤ _
  unfold rawLeanPcsClaims
  rw [nRawP_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp MF.rawpOne with h0 | h1
  · rw [h0, ite_eq_right (by decide)]
    exact Nat.zero_le _
  · rw [h1, ite_eq_left rfl, leanPcsArgs]
    exact (lean_pcs_raw_out MF hK hW hR (by omega)).length.2

omit hK hW in
/-- **The decoded statement's digest** is the one `statement_digest` computes: the hashed cells'
top limbs are zero, so each declared claim's bytes are its slot's cells', and each declared leanPCS
statement's are its slot's cells' when the slot holds nothing past them (`LeanPcsPadZero`). -/
theorem own_digest (hpad : LeanPcsPadZero rd σ) :
    [σ (.n (val% «main» "own_0")), σ (.n (val% «main» "own_1"))] =
      digestCells (statementDigest (decIv σ) (decStmt σ rd)) := by
  obtain ⟨cells, hlen, hreads, hrets⟩ := (statement_digest_sound rd _ _ MF.stmt)
  obtain ⟨cx, hlx, hrx, hdx, htx⟩ := MF.xlist
  obtain ⟨cs, hls, hrs, hds, hts⟩ := MF.slist
  obtain ⟨cp, hlp, hrp, hdp, -⟩ := MF.plist
  have hx := xmss_digest_id (slotsHold_of_slotsAt hrx hlx) htx
  have hs := sphincs_digest_id (slotsHold_of_slotsAt hrs hls) hts
  have hp := lean_pcs_digest_id (slotsHold_of_slotsAt hrp hlp)
    fun j hj => hpad j (by have := (slots_eq MF).2.2; have := (regions_eq σ).2.2; omega)
  obtain ⟨p0, p1⟩ := pick_cells MF
  have eXd : (decStmt σ rd).claims.xmss =
      (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eSd : (decStmt σ rd).claims.sphincs =
      (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have ePd : (decStmt σ rd).claims.leanPcs =
      (List.range (lg σ 6)).map (leanPcsAt rd (σ (.n (val% «main» "pc_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eD : (decStmt σ rd).claims.daDigest = daDigestAt rd σ (lg σ (val% «main» "da_pick")) := by
    unfold decStmt; simp only [gLog_lg]
  have hdef : (decStmt σ rd).deferredClaim.toWords = cells := by
    unfold decStmt; simp only; rw [readCells_of_readsAt hreads hlen]; exact deferOfCells_cells hlen
  have hxd : digestBytes (claimListDigest LeanXmssClaim.bytes (decStmt σ rd).claims.xmss) =
      cellsBytes [σ (.n (val% «main» "xd_0")), σ (.n (val% «main» "xd_1"))] := by
    rw [eXd, hx]; exact digestBytes_of_cells hdx
  have hsd : digestBytes (claimListDigest LeanSphincsClaim.bytes (decStmt σ rd).claims.sphincs) =
      cellsBytes [σ (.n (val% «main» "sd_0")), σ (.n (val% «main» "sd_1"))] := by
    rw [eSd, hs]; exact digestBytes_of_cells hds
  have hpd : digestBytes (claimListDigest leanPcsStatementBytes (decStmt σ rd).claims.leanPcs) =
      cellsBytes [σ (.n (val% «main» "pd_0")), σ (.n (val% «main» "pd_1"))] := by
    rw [ePd, hp]; exact digestBytes_of_cells hdp
  have hda : digestBytes (decStmt σ rd).claims.daDigest =
      cellsBytes [σ (.n (val% «main» "own_0~2")), σ (.n (val% «main» "own_0~3"))] := by
    rw [eD]; exact (daDigestAt_of_loads p0 p1).2
  rw [hrets.2, statementDigest_of_parts (digestBytes_decIv σ) hxd hsd hpd hda hdef]

omit hK in
/-- **The readings of region `r`'s first `n` slots are a sub-multiset of their holders'**, for a reading `F` of
a slot: every slot of the region is a raw check's, the slot holding its mark, or an entry's of a child's list
(`writer`), the slots below `n` are distinct, and each holder's reading is its slot's (`hraw`, `hkid`). -/
theorem covered_of {α : Type} {F : ℕ → α} {π : NodeStatement → List α} {raws : List α} {r n : ℕ}
    (hr : r ≤ 2) (hn : n ≤ byRegion (LXS σ) (LSS σ) (LPS σ) r)
    (hraw : raws = ((List.range (byRegion (lg σ 2) (lg σ 5) (lg σ 8) r)).map fun j =>
      slotOf rd σ (regionLo (LXS σ) (LSS σ) r) (byRegion (LXS σ) (LSS σ) (LPS σ) r)
        ((segsOf σ Kr).rawLo r + j)).map F)
    (hkid : ∀ c < lg σ 9, π (kidStmt rd σ c) = (List.range ((Kr c).len r)).map fun j => F ((Kr c).slot r j)) :
    ((List.range n).map F).Subperm
      (raws ++ ((decWit σ rd wX wS wP wD wV wA).children.map fun k => π k.statement).flatten) := by
  have eC : (decWit σ rd wX wS wP wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the children's readings, each its slot's
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map fun k => π k.statement).flatten =
      (((List.range (lg σ 9)).map fun c => (List.range ((Kr c).len r)).map ((Kr c).slot r)).flatten).map F := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement, hkid c (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [hraw, eC, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  rcases writer MF hW hr (k := k) (by omega) with ⟨j, hj, hjk⟩ | ⟨c, hc, j, hj, hjk⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩)
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩⟩)

/-- **Every declared leanXMSS claim, with its multiplicity, is a raw check's claim or in a child's
list.** -/
theorem xmss_covered (hR : RawSlots rd σ wX wS wP rx rs rp) :
    (decStmt σ rd).claims.xmss.Subperm
      (((List.range (nRawX σ)).map (rawXmss σ wX)).map (·.1) ++
        ((decWit σ rd wX wS wP wD wV wA).children.map (·.statement.claims.xmss)).flatten) := by
  have eD : (decStmt σ rd).claims.xmss =
      (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  rw [eD]
  refine covered_of MF hW (π := fun s => s.claims.xmss) (r := 0) (by omega)
    (show lg σ 0 ≤ LXS σ from Nat.le_add_right _ _) ?_
    fun c hc => congrArg (fun s : NodeStatement => s.claims.xmss) (kidStmt_eq MF hK hW hc)
  -- the raw signatures' claims, each its slot's
  simp only [regionLo_eq, byRegion_eq, segsOf_rawLo, Nat.zero_add]
  rw [List.map_map, List.map_map, nRawX_eq]
  exact List.map_congr_left fun j hj => by
    rw [Function.comp_apply, Function.comp_apply, xmssAt, ← xmss_raw_claim MF hK hW hR (List.mem_range.mp hj),
      LeanXmssClaim.ofClaim_toClaim]

/-- **Every declared leanSPHINCS claim, with its multiplicity, is a raw check's claim or in a
child's list.** -/
theorem sphincs_covered (hR : RawSlots rd σ wX wS wP rx rs rp) :
    (decStmt σ rd).claims.sphincs.Subperm
      (((List.range (nRawS σ)).map (rawSphincs σ wS)).map (·.1) ++
        ((decWit σ rd wX wS wP wD wV wA).children.map (·.statement.claims.sphincs)).flatten) := by
  have eD : (decStmt σ rd).claims.sphincs =
      (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  rw [eD]
  refine covered_of MF hW (π := fun s => s.claims.sphincs) (r := 1) (by omega)
    (show lg σ 3 ≤ LSS σ from Nat.le_add_right _ _) ?_
    fun c hc => congrArg (fun s : NodeStatement => s.claims.sphincs) (kidStmt_eq MF hK hW hc)
  -- the raw signatures' claims, each its slot's
  simp only [regionLo_eq, byRegion_eq, segsOf_rawLo]
  rw [List.map_map, List.map_map, nRawS_eq]
  exact List.map_congr_left fun j hj => by
    rw [Function.comp_apply, Function.comp_apply, sphincsAt,
      ← sphincs_raw_claim MF hK hW hR (List.mem_range.mp hj), LeanSphincsClaim.ofClaim_toClaim]

/-- **The decoded witness holds the decoded signature claims** (`SignatureClaimsHeld`): the raw
signatures' claims are the ones their checks write (`xmss_raw_claim`, `sphincs_raw_claim`). -/
theorem signatures_held (hm : MemOk rd) (hR : RawSlots rd σ wX wS wP rx rs rp)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    SignatureClaimsHeld (decStmt σ rd) (decWit σ rd wX wS wP wD wV wA) :=
  ⟨xmss_raw_verify hm MF cw, sphincs_raw_verify hm MF cw, xmss_covered MF hK hW hR,
    sphincs_covered MF hK hW hR⟩

/-- **Every declared leanPCS statement, with its multiplicity, is the raw statement or in a
child's list.** -/
theorem lean_pcs_covered (hR : RawSlots rd σ wX wS wP rx rs rp) :
    (decStmt σ rd).claims.leanPcs.Subperm
      ((LeanPcs.statement ((rawLeanPcsClaims rd σ wP).map (·.1))).toList ++
        ((decWit σ rd wX wS wP wD wV wA).children.map (·.statement.claims.leanPcs)).flatten) := by
  have eD : (decStmt σ rd).claims.leanPcs =
      (List.range (lg σ 6)).map (leanPcsAt rd (σ (.n (val% «main» "pc_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  rw [eD, lean_pcs_raw_statement MF hK hW hR]
  refine covered_of MF hW (π := fun s => s.claims.leanPcs) (r := 2) (by omega)
    (show lg σ 6 ≤ LPS σ from Nat.le_add_right _ _) ?_
    fun c hc => congrArg (fun s : NodeStatement => s.claims.leanPcs) (kidStmt_eq MF hK hW hc)
  -- the raw statement, its slot's
  simp only [regionLo_eq, byRegion_eq, segsOf_rawLo]
  rw [List.map_map, nRawP_eq]
  exact List.map_congr_left fun j _ => by
    rw [Function.comp_apply, rawLeanPcsSlot_region MF]

/-- **The decoded witness holds the decoded leanPCS statements** (`LeanPcsStatementsHeld`): every
opening proof of the raw statement's claims is accepted (`lean_pcs_raw_verify`), and the declared statements
are covered as the signature claims are, on the third region (`lean_pcs_covered`), the raw one the
statement of its claims (`lean_pcs_raw_statement`). -/
theorem lean_pcs_held (hR : RawSlots rd σ wX wS wP rx rs rp) :
    LeanPcsStatementsHeld (decStmt σ rd) (decWit σ rd wX wS wP wD wV wA) :=
  ⟨lean_pcs_raw_verify MF hK hW hR, lean_pcs_covered MF hK hW hR⟩

omit hK hW in
/-- **Every slot of the leanPCS table holds nothing past a statement's `40` bytes** (`LeanPcsPadZero`):
`main_loop6` checks each one (`MainFacts.leanPcsPad`). -/
theorem leanPcsPadZero : LeanPcsPadZero rd σ :=
  fun s hs => MF.leanPcsPad s (by have := (slots_eq MF).2.2; have := (regions_eq σ).2.2; omega)

omit hK hW in
/-- **The DA digest**: with the direct DA check, the digest of the claim it returns, which the
decoded matrix opens; without it, zeros or a child's. -/
theorem da_rel {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature}
    {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List OpenedLeanPcsClaim}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    (∀ c m, (decWit σ rd wX wS wP wD wV wA).daMatrix = some (c, m) →
      (decStmt σ rd).claims.daDigest = daClaimDigest c ∧ m.Opens c.daRoot c.membershipChallenge) ∧
    ((decWit σ rd wX wS wP wD wV wA).daMatrix = none → (decStmt σ rd).claims.daDigest = zeroDigest ∨
      ∃ c ∈ (decWit σ rd wX wS wP wD wV wA).children,
        c.statement.claims.daDigest = (decStmt σ rd).claims.daDigest) := by
  have eD : (decStmt σ rd).claims.daDigest = daDigestAt rd σ (lg σ (val% «main» "da_pick")) := by
    unfold decStmt; simp only [gLog_lg]
  obtain ⟨-, hpl, hp1⟩ := MF.pick
  have h7 := MF.direct.2
  have hown := MF.own
  by_cases hd : lg σ 10 = 1
  · have hdec : (decWit σ rd wX wS wP wD wV wA).daMatrix =
        some (dvClaim σ, wD [tabsW σ] [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))]) := by
      unfold decWit; simp only [nDirect_eq, hd, ↓reduceIte]
    refine ⟨fun c m h => ?_, fun h => (by rw [hdec] at h; cases h)⟩
    rw [hdec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hcall, l0, l1⟩ := MF.da hd
    rw [hown, loadHolds_gen_pow_iff, Nat.add_zero] at l0
    rw [hown, loadHolds_gen_pow_iff] at l1
    have hcw : Da.CountWords rd (tabsW σ) := fun v hv =>
      MF.bytes v (lt_of_le_of_lt hv (by decide))
    obtain ⟨root, z, hop, hrets⟩ := cw.da _ hcall hcw
    simp only [digestCells, List.cons_append, List.nil_append, List.cons.injEq] at hrets
    obtain ⟨r0, r1, r2, -⟩ := hrets
    have hdv : dvClaim σ = ⟨root, z⟩ := by
      unfold dvClaim
      rw [r0, r1, r2, digestOfCells_scalars]
    refine ⟨?_, by rw [hdv]; exact hop⟩
    rw [eD, hp1 hd, (daDigestAt_of_loads l0 l1).1, digestOfCells_scalars]
    unfold daClaimDigest
    rw [hdv]
    congr 1
    rw [show [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")),
        E.ofLimbs ((σ (.n (val% «main» "z"))).limb 0) ((σ (.n (val% «main» "z"))).limb 1) 0,
        ofK ((σ (.n (val% «main» "z"))).limb 2)] =
      [(digestHalves root).1, (digestHalves root).2] ++ [E.ofLimbs (z.limb 0) (z.limb 1) 0, ofK (z.limb 2)] by
        rw [r0, r1, r2]; rfl,
      cellsBytes, List.flatMap_append, ← cellsBytes, ← digestBytes_eq_cells]
    simp [Keccak.cellBytes, E.toBytes, List.append_assoc]
    decide +kernel
  · have hd0 : lg σ 10 = 0 := by omega
    have hdec : (decWit σ rd wX wS wP wD wV wA).daMatrix = none := by
      unfold decWit; simp only [nDirect_eq, hd, ↓reduceIte]
    refine ⟨fun c m h => (by rw [hdec] at h; cases h), fun _ => ?_⟩
    rcases Nat.lt_or_ge (lg σ (val% «main» "da_pick")) (lg σ 9) with hlt | hge
    · show _ ∨ ∃ c ∈ (List.range (nKids σ)).map (decKid rd σ wV), _
      refine Or.inr ⟨decKid rd σ wV (lg σ (val% «main» "da_pick")),
        List.mem_map.mpr ⟨lg σ (val% «main» "da_pick"), List.mem_range.mpr (by rw [nKids_eq]; exact hlt), rfl⟩, ?_⟩
      rw [eD]; rfl
    · have hpe : lg σ (val% «main» "da_pick") = lg σ 9 := by omega
      obtain ⟨z0, z1⟩ := MF.daz hd0
      rw [hown, loadHolds_gen_pow_iff, Nat.add_zero] at z0
      rw [hown, loadHolds_gen_pow_iff] at z1
      refine Or.inl ?_
      rw [eD, hpe, (daDigestAt_of_loads z0 z1).1, digestOfCells_zero]

end Held

end
end LeanVM.Guest.B1.Main
