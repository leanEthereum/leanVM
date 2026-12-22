/-
  LeanVM.Guest.B1.Main.Holders

  The raw signatures, by their marks, and the holders of `main`'s declared claims, by the marks in
  their slots: a raw signature's or the child's whose segment holds the mark; and the DA digest at
  the slot `da_pick`.
-/

module

import LeanVM.Guest.ValRef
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

* `SlotsHold`, `claimAt_slots`: slots holding cells, `nc` a slot, are the cells (`claimAt` at
  `claimCells`);
* `claim_digest`, `xmss_digest`, `sphincs_digest`: a list of claims read at slots whose cells are
  `cells`, whose top limbs are zero, hashes as `cells` (`bytes_ofClaim`);
* `pcs_digest`: a list of leanPCS statements read at slots whose cells are `cells`, the slots'
  padding lanes zero (`PcsPadAt`), hashes as `cells`;
* `daDigestAt_of_loads`: a DA digest slot of `da_digests` of two loads, its bytes theirs;
* `deferOfCells_cells`, `fixedOfCells_cells`, `readCells_of_readsAt`: the deferred claims of
  `24` cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader}

/-! ## Slots -/

/-- The slots `o j`, `j < n`, of the table at `p` hold `cells`, `nc` cells a slot. -/
def SlotsHold (nc : ℕ) (rd : Reader) (p : E) (o : ℕ → ℕ) (n : ℕ) (cells : List E) : Prop :=
  cells.length = nc * n ∧ ∀ j < n, ∀ i < nc,
    LoadHolds rd p (nc * o j + i) (cells.getD (nc * j + i) 0)

theorem slotsHold_of_readsAt {nc : ℕ} {p : E} {n : ℕ} {cells : List E} (h : ReadsAt rd p cells)
    (hl : cells.length = nc * n) : SlotsHold nc rd p id n cells := by
  refine ⟨hl, fun j hj i hi => ?_⟩
  have := h (nc * j + i) (by rw [hl]; exact cell_lt hj hi)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact cell_lt hj hi),
    Option.getD_some]

/-- A child's list's slots hold its cells. -/
theorem KidList.slotsHold {nc : ℕ} {table region base limit d0 d1 : E} {n : ℕ} {mono : Bool}
    {o : ℕ → ℕ} {cells : List E}
    (h : KidList nc rd table region base limit n mono o cells d0 d1) :
    SlotsHold nc rd table o n cells :=
  ⟨h.len, fun j hj i hi => (h.entry j hj).2.2 i hi⟩

/-- A slot's five cells. -/
theorem claimAt_slots {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E}
    (h : SlotsHold claimCells rd p o n cells)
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
    {cells : List E}
    (h : SlotsHold claimCells rd p o n cells) (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest bytes ((List.range n).map fun j => ofClaim (claimAt rd p (o j))) =
      keccak256 (cellsBytes cells) := by
  unfold claimListDigest claimListPreimage
  rw [← claims_bytes cells n h.1, List.flatMap_map, List.flatMap_map, List.flatMap_def, List.flatMap_def]
  refine congrArg (fun l => keccak256 (List.flatten l)) (List.map_congr_left fun j hj => ?_)
  rw [claimAt_slots h (List.mem_range.mp hj)]
  exact hb _ (canonical_slot ht)

theorem xmss_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E}
    (h : SlotsHold claimCells rd p o n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanXmssClaim.bytes ((List.range n).map fun j => xmssAt rd p (o j)) =
      keccak256 (cellsBytes cells) :=
  claim_digest (ofClaim := LeanXmssClaim.ofClaim) (fun _ hc => LeanXmssClaim.bytes_ofClaim hc) h ht

theorem sphincs_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E}
    (h : SlotsHold claimCells rd p o n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanSphincsClaim.bytes ((List.range n).map fun j => sphincsAt rd p (o j)) =
      keccak256 (cellsBytes cells) :=
  claim_digest (ofClaim := LeanSphincsClaim.ofClaim) (fun _ hc => LeanSphincsClaim.bytes_ofClaim hc) h ht

theorem xmss_digest_id {p : E} {n : ℕ} {cells : List E}
    (h : SlotsHold claimCells rd p id n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanXmssClaim.bytes ((List.range n).map (xmssAt rd p)) = keccak256 (cellsBytes cells) :=
  xmss_digest h ht

theorem sphincs_digest_id {p : E} {n : ℕ} {cells : List E}
    (h : SlotsHold claimCells rd p id n cells)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanSphincsClaim.bytes ((List.range n).map (sphincsAt rd p)) =
      keccak256 (cellsBytes cells) :=
  sphincs_digest h ht

/-- **A list of leanPCS statements read at the slots `o j` of a table hashes as the slots' cells**
when every slot's padding lane is zero (`PcsPadAt`): a slot is read as its first `40` bytes, and
its statement's `48` bytes in the list end with `8` zeros. -/
theorem pcs_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E}
    (h : SlotsHold pcsCells rd p o n cells) (hpad : ∀ j < n, PcsPadAt rd p (o j)) :
    claimListDigest pcsStatementBytes ((List.range n).map fun j => pcsAt rd p (o j)) =
      keccak256 (cellsBytes cells) := by
  have hcells : ∀ j < n, pcsAt rd p (o j) =
      pcsStatementOfCells ((List.range 3).map fun i ↦ cells.getD (3 * j + i) 0) := by
    intro j hj
    unfold pcsAt
    refine congrArg pcsStatementOfCells (List.map_congr_left fun i hi => ?_)
    rw [cellAt_eq_memAt, memAt_of_load (h.2 j hj i (List.mem_range.mp hi))]
  have hp : ∀ j < n, (cells.getD (3 * j + 2) 0).limb 1 = 0 := by
    intro j hj
    have := hpad j hj
    unfold PcsPadAt at this
    rwa [cellAt_eq_memAt, memAt_of_load (h.2 j hj 2 (by decide))] at this
  unfold claimListDigest claimListPreimage
  rw [← pcs_bytes cells n h.1 hp]
  refine congrArg (fun l : List LeanPcs.Statement => keccak256 (l.flatMap pcsStatementBytes))
    (List.map_congr_left fun j hj => hcells j (List.mem_range.mp hj))

theorem pcs_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold pcsCells rd p id n cells)
    (hpad : ∀ j < n, PcsPadAt rd p j) :
    claimListDigest pcsStatementBytes ((List.range n).map (pcsAt rd p)) =
      keccak256 (cellsBytes cells) :=
  pcs_digest h hpad

/-- **The slots of a child's leanPCS list have zero padding lanes**: the list's cells do
(`KidList.pad`), and the slots hold them. -/
theorem KidList.padAt {table region base limit d0 d1 : E} {n : ℕ} {mono : Bool} {o : ℕ → ℕ}
    {cells : List E} (h : KidList pcsCells rd table region base limit n mono o cells d0 d1) :
    ∀ j < n, PcsPadAt rd table (o j) := by
  intro j hj
  unfold PcsPadAt
  rw [cellAt_eq_memAt, memAt_of_load ((h.entry j hj).2.2 2 (by decide))]
  exact h.pad.limb1 j hj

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

`Final.lean`'s `main_sound_C`, given `exponent_tables`' statement (B1-a), reads these. From a run of the body (`main_facts`), the children's records (`kid_rec`), the coverage
table's writers (`writers`), every slot its writer's (`Writers.onto`):

* the statement's digest (`own_digest`): the bytes `statement_digest` hashes are the decoded
  statement's (`statementDigest_of_parts`), and its two cells are the public input's;
* each child's statement's digest (`kid_digest`), so each child's proof is the deferring
  verifier's on the decoded child's statement (`verify_sub`'s contract);
* the raw signatures, each at the slot its mark is in, verify; every declared signature claim's
  holder, by the mark in its slot: a raw signature or the child whose segment holds the mark
  (`signatures_held`);
* the raw leanPCS statements, each the statement its check wrote in the slot its mark is in, its
  openings accepted; every declared statement's holder, likewise (`pcs_held`); and the node's raw
  openings counted by the chain `pcs_opened` (`opened_eq`, `raw_pcs_capped`);
* the DA digest, by the slot `da_pick`: the direct DA check's claim, zeros, or a child's
  (`da_rel`);
* the deferred claim: the leaf's zero point, or the batching (`aggregate_claims`' contract).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader} {σ : Val} {K : ℕ → KidRec}

/-! ## A child's statement's digest -/

/-- **Child `c`'s statement's digest** is the one its `statement_digest` call computes, its leanPCS
list's slots' padding lanes zero (`PcsPadZero`). -/
theorem kid_digest (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c))
    {rx rs rp : ℕ → ℕ}
    (hW : Writers rd (σ (.n (val% «main» "cover"))) (segsOf σ K) (LXS σ) (LSS σ) (LPS σ)
      (slOf σ K rx rs rp))
    (hpad : PcsPadZero rd σ) {c : ℕ} (hc : c < lg σ 9) :
    [(K c).p0, (K c).p1] = digestCells (statementDigest (decIv σ) (kidStmt rd σ c)) := by
  have k := hK c hc
  rw [kidStmt_eq MF hK hW hc]
  have hxd : digestBytes (claimListDigest LeanXmssClaim.bytes
      ((List.range (K c).ex).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).ox j))) =
      cellsBytes [(K c).cx0, (K c).cx1] := by
    rw [xmss_digest k.xlist.slotsHold k.xlist.tops]; exact digestBytes_of_cells k.xlist.dig
  have hsd : digestBytes (claimListDigest LeanSphincsClaim.bytes
      ((List.range (K c).es).map fun j => sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).os j))) =
      cellsBytes [(K c).cs0, (K c).cs1] := by
    rw [sphincs_digest k.slist.slotsHold k.slist.tops]; exact digestBytes_of_cells k.slist.dig
  have hpp : ∀ j < (K c).ep, PcsPadAt rd (σ (.n (val% «main» "pc_table"))) ((K c).op j) :=
    fun j hj => hpad _ (Or.inr ⟨c, by rw [nKids_eq]; exact hc, by
      rw [kidPcsSlots_eq MF hK hW hc]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩)
  have hpd : digestBytes (claimListDigest pcsStatementBytes
      ((List.range (K c).ep).map fun j => pcsAt rd (σ (.n (val% «main» "pc_table"))) ((K c).op j))) =
      cellsBytes [(K c).cp0, (K c).cp1] := by
    rw [pcs_digest k.plist.slotsHold hpp]; exact digestBytes_of_cells k.plist.dig
  have hda := (daDigestAt_of_loads k.da0 k.da1).2
  have hdef :
      (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)).toWords = (K c).defer := by
    rw [readCells_of_readsAt k.defreads k.deflen]; exact deferOfCells_cells k.deflen
  have hst := statementDigest_of_parts (iv := decIv σ)
    (s := ⟨⟨(List.range (K c).ex).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).ox j),
        (List.range (K c).es).map fun j => sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).os j),
        (List.range (K c).ep).map fun j => pcsAt rd (σ (.n (val% «main» "pc_table"))) ((K c).op j),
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
(`sphincs_raw_verify`). A slot has its writer `m` (`Writers.onto`); in the leanXMSS region the
writer is a raw leanXMSS signature (`m < RX`, the `m`-th raw signature, at that slot) or a
child's claim (the child `kid m`, whose rebuilt list holds the slot's claim at entry
`m - a (kid m)`): `xmss_writer`. Every holder's claim is its slot's read back (`xmssAt`,
`kidStmt_eq`) and the declared claims' slots are distinct, so the declared claims are a
sub-multiset of the holders' (`map_range_subperm`): `xmss_covered`; likewise for leanSPHINCS.

Every cell of a claim list the guest hashes has a zero top limb (`MainFacts.xlist`), so the five cells
of each declared claim's slot are canonical and the claim's bytes are its slot's cells
(`bytes_ofClaim`), which `statement_digest` hashes: `own_digest`.

`pcs_held`: the same argument on the third region. The `j`-th raw leanPCS statement is the one in
the slot holding the mark `n_raw_x + n_raw_s + j` (`rawPcsSlot`, `rawPcsSlot_eq`); its check's
contract (`CalleesWC.pcs`) holds at the word the call returned (`pcs_raw_call`), `g^(its claims)`,
so the chain `pcs_opened`'s cells are powers of `g` (`opened_pow`), each at most the last, which is
range-checked (`opened_le`). The decoder names the returned word by the exponents of two cells of
the chain (`rawPcsRets`), which is that word (`pcs_raw_step`), so the cells in the statement's slot
hold the statement of its claims and every opening is accepted (`pcs_raw_out`, `pcs_raw_verify`).
The chain's cell `j` holds `g^(the claims opened before statement j)` (`opened_eq`), so the node's
raw openings are at most `PCS_MAX_OPENINGS` (`raw_pcs_capped`).
A slot of the third region has its writer, a raw statement or an entry of a child's list
(`pcs_writer`, `pcs_covered`). A list's hash absorbs a slot's `48` bytes, so the digests are the
decoded statements' on zero padding lanes (`PcsPadZero`, which `own_digest` and `kid_digest`
take): a slot of a child's list has one by `child_claim_list_digest`'s check, a slot a raw check
wrote has one, and every declared slot is one or the other (`pcsPadZero`).

`da_rel`: the DA digest at the slot `da_pick` is, with the direct DA check, the
node's own slot, the digest of the claim `da_verify` returns (`CalleesWC.da` opens it); without it,
the node's own slot's zeros or child `da_pick`'s digest.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader} {σ : Val} {Kr : ℕ → KidRec}

/-- **The claim at a slot**, from the loads of its cells (`Sig.ClaimAt`). -/
theorem slot_claimAt {p : E} {k : ℕ} {c : Claim} (h : Sig.ClaimAt rd (p * gen ^ (claimCells * k)) c) :
    claimAt rd p k = c := by
  unfold claimAt
  apply Vector.ext
  intro i hi
  have hl := (loadHolds_mul_gen_pow _ _ _ _ _).mp (h i hi)
  rw [Vector.getElem_ofFn, cellAt_eq_memAt, memAt_of_load (k := 5 * k + i) hl]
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
  (hW : Writers rd (σ (.n (val% «main» "cover"))) (segsOf σ Kr) (LXS σ) (LSS σ) (LPS σ) (slOf σ Kr rx rs rp))
include MF hW

omit MF in
/-- The raw writers' marks lie below the table's size. -/
theorem raw_le_total : lg σ 2 + lg σ 5 + lg σ 8 ≤ LXS σ + LSS σ + LPS σ := by
  have h := (segsOf σ Kr).a_mono (Nat.zero_le (segsOf σ Kr).NC)
  rw [hW.total, Segs.a.eq_1, segsOf_raws] at h
  exact h

omit MF in
/-- **The slot of a region holding a raw writer's mark** is its writer's, relative to the region
`[lo, lo + len)` its slot lies in. -/
theorem slotOf_raw {lo len m : ℕ} (hm : m < lg σ 2 + lg σ 5 + lg σ 8)
    (h1 : lo ≤ slOf σ Kr rx rs rp m) (h2 : slOf σ Kr rx rs rp m < lo + len)
    (hlen : lo + len ≤ LXS σ + LSS σ + LPS σ) :
    slotOf rd σ lo len m = slOf σ Kr rx rs rp m - lo := by
  have hRT := raw_le_total hW
  unfold slotOf
  refine find_unique (by omega) ?_ (fun t ht hp => ?_)
  · simp only [markOf_eq, decide_eq_true_eq, Nat.add_sub_cancel' h1]
    rw [markAt_sl hW (by omega), (segsOf σ Kr).wmark_raw (by rw [segsOf_raws]; omega)]
  · simp only [markOf_eq, decide_eq_true_eq] at hp
    have := slot_raw hW (show lo + t < LXS σ + LSS σ + LPS σ by omega)
      (by rw [segsOf_raws]; omega) hp
    omega

omit MF in
/-- The writer of a mark at or past the raw writers is a child's, in its segment. -/
theorem mark_kid {m : ℕ} (h0 : lg σ 2 + lg σ 5 + lg σ 8 ≤ m) (hm : m < LXS σ + LSS σ + LPS σ) :
    (segsOf σ Kr).kid m < lg σ 9 ∧ (segsOf σ Kr).a ((segsOf σ Kr).kid m) ≤ m ∧
      m < (segsOf σ Kr).a ((segsOf σ Kr).kid m) +
        ((Kr ((segsOf σ Kr).kid m)).ex + (Kr ((segsOf σ Kr).kid m)).es +
          (Kr ((segsOf σ Kr).kid m)).ep) := by
  have := (segsOf σ Kr).kid_spec (m := m) (by rw [Segs.a.eq_1, segsOf_raws]; exact h0)
    (by rw [hW.total]; exact hm)
  rwa [segsOf_NC, Segs.a_succ, segsOf_ex, segsOf_es, segsOf_ep] at this

/-- **The writer of leanXMSS slot `k`** (`Writers.onto`): a raw signature, at the slot holding its
mark, or a child's claim. -/
theorem xmss_writer {k : ℕ} (hk : k < LXS σ) :
    (∃ j < lg σ 2, slotOf rd σ 0 (lxSlots σ) j = k) ∨
      ∃ c < lg σ 9, ∃ j < (Kr c).ex, (Kr c).ox j = k := by
  have hT := total_lt MF
  have hR := regions_eq σ
  obtain ⟨m, hm, hsm⟩ := hW.onto k (by omega)
  have hr0 : (segsOf σ Kr).region m = 0 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).1.mp (by omega)
  by_cases hraw : m < lg σ 2 + lg σ 5 + lg σ 8
  · have h := ((segsOf σ Kr).raw_of_region (by rw [segsOf_raws]; exact hraw)).1 hr0
    rw [segsOf_RX] at h
    refine Or.inl ⟨m, h, ?_⟩
    rw [lxSlots_eq MF, slotOf_raw hW hraw (by omega) (by omega) (by omega), hsm, Nat.sub_zero]
  · obtain ⟨hc, h1, h2⟩ := mark_kid hW (by omega) hm
    have hj := ((segsOf σ Kr).region_kid (by rw [segsOf_NC]; exact hc) h1
      (by rw [Segs.a_succ, segsOf_ex, segsOf_es, segsOf_ep]; exact h2)).1.mp hr0
    rw [segsOf_ex] at hj
    refine Or.inr ⟨_, hc, m - (segsOf σ Kr).a ((segsOf σ Kr).kid m), by omega, ?_⟩
    rw [← slOf_x (rx := rx) (rs := rs) (rp := rp) hc (by omega), Nat.add_sub_cancel' h1, hsm]

/-- **The writer of leanSPHINCS slot `k`**: a raw signature, at the slot holding its mark
`n_raw_x + j`, or a child's claim. -/
theorem sphincs_writer {k : ℕ} (hk : k < LSS σ) :
    (∃ j < lg σ 5, slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j) = k) ∨
      ∃ c < lg σ 9, ∃ j < (Kr c).es, (Kr c).os j = k := by
  have hT := total_lt MF
  have hR := regions_eq σ
  obtain ⟨m, hm, hsm⟩ := hW.onto (LXS σ + k) (by omega)
  have hr1 : (segsOf σ Kr).region m = 1 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).2.1.mp (by omega)
  by_cases hraw : m < lg σ 2 + lg σ 5 + lg σ 8
  · have h := ((segsOf σ Kr).raw_of_region (by rw [segsOf_raws]; exact hraw)).2.1 hr1
    rw [segsOf_RX, segsOf_RS] at h
    refine Or.inl ⟨m - lg σ 2, by omega, ?_⟩
    rw [nRawX_eq, Nat.add_sub_cancel' h.1, lxSlots_eq MF, lsSlots_eq MF,
      slotOf_raw hW hraw (by omega) (by omega) (by omega), hsm, Nat.add_sub_cancel_left]
  · obtain ⟨hc, h1, h2⟩ := mark_kid hW (by omega) hm
    have hj := ((segsOf σ Kr).region_kid (by rw [segsOf_NC]; exact hc) h1
      (by rw [Segs.a_succ, segsOf_ex, segsOf_es, segsOf_ep]; exact h2)).2.1.mp hr1
    rw [segsOf_ex, segsOf_es] at hj
    refine Or.inr ⟨_, hc, m - (segsOf σ Kr).a ((segsOf σ Kr).kid m) -
      (Kr ((segsOf σ Kr).kid m)).ex, by omega, ?_⟩
    have := slOf_s (σ := σ) (K := Kr) (rx := rx) (rs := rs) (rp := rp) hc
      (j := m - (segsOf σ Kr).a ((segsOf σ Kr).kid m) - (Kr ((segsOf σ Kr).kid m)).ex) (by omega)
    rw [show (segsOf σ Kr).a ((segsOf σ Kr).kid m) + (Kr ((segsOf σ Kr).kid m)).ex +
        (m - (segsOf σ Kr).a ((segsOf σ Kr).kid m) - (Kr ((segsOf σ Kr).kid m)).ex) = m by omega,
      hsm] at this
    omega

/-- **The writer of leanPCS slot `k`**: a raw statement, at the slot holding its mark
`n_raw_x + n_raw_s + j` (`rawPcsSlot`), or an entry of a child's list. -/
theorem pcs_writer {k : ℕ} (hk : k < LPS σ) :
    (∃ j < lg σ 8, rawPcsSlot rd σ j = k) ∨ ∃ c < lg σ 9, ∃ j < (Kr c).ep, (Kr c).op j = k := by
  have hT := total_lt MF
  have hR := regions_eq σ
  obtain ⟨m, hm, hsm⟩ := hW.onto (LXS σ + LSS σ + k) (by omega)
  have hr2 : (segsOf σ Kr).region m = 2 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).2.2.mp (by omega)
  by_cases hraw : m < lg σ 2 + lg σ 5 + lg σ 8
  · have h := ((segsOf σ Kr).raw_of_region (by rw [segsOf_raws]; exact hraw)).2.2 hr2
    rw [segsOf_RX, segsOf_RS] at h
    refine Or.inl ⟨m - lg σ 2 - lg σ 5, by omega, ?_⟩
    unfold rawPcsSlot
    rw [nRawX_eq, nRawS_eq, show lg σ 2 + lg σ 5 + (m - lg σ 2 - lg σ 5) = m by omega,
      lxSlots_eq MF, lsSlots_eq MF, pcSlots_eq MF,
      slotOf_raw hW hraw (by omega) (by omega) le_rfl, hsm, Nat.add_sub_cancel_left]
  · obtain ⟨hc, h1, h2⟩ := mark_kid hW (by omega) hm
    have hj := ((segsOf σ Kr).region_kid (by rw [segsOf_NC]; exact hc) h1
      (by rw [Segs.a_succ, segsOf_ex, segsOf_es, segsOf_ep]; exact h2)).2.2.mp hr2
    rw [segsOf_ex, segsOf_es] at hj
    refine Or.inr ⟨_, hc, m - (segsOf σ Kr).a ((segsOf σ Kr).kid m) -
      (Kr ((segsOf σ Kr).kid m)).ex - (Kr ((segsOf σ Kr).kid m)).es, by omega, ?_⟩
    have := slOf_p (σ := σ) (K := Kr) (rx := rx) (rs := rs) (rp := rp) hc
      (j := m - (segsOf σ Kr).a ((segsOf σ Kr).kid m) - (Kr ((segsOf σ Kr).kid m)).ex -
        (Kr ((segsOf σ Kr).kid m)).es) (by omega)
    rw [show (segsOf σ Kr).a ((segsOf σ Kr).kid m) + (Kr ((segsOf σ Kr).kid m)).ex +
        (Kr ((segsOf σ Kr).kid m)).es + (m - (segsOf σ Kr).a ((segsOf σ Kr).kid m) -
          (Kr ((segsOf σ Kr).kid m)).ex - (Kr ((segsOf σ Kr).kid m)).es) = m by omega,
      hsm] at this
    omega

variable {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature}
  {wS : List E → LeanSphincsClaim × Sphincs.Signature}
  {wP : List E → List E → List (Bytes × Proof)}
  {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof}
  {wA : List E → BatchingHints}

/-- **The claim at a raw leanXMSS check's slot is the one its check writes**, the slot the one
holding its mark. -/
theorem xmss_raw_claim (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) {j : ℕ}
    (hj : j < lg σ 2) :
    (rawXmss σ wX j).1.toClaim = claimAt rd (σ (.n (val% «main» "lx_table"))) (slotOf rd σ 0 (lxSlots σ) j) := by
  have hT := total_lt MF
  have hR := regions_eq σ
  obtain ⟨s, hbl, hl, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj).1) _ _ _ _ rfl
  have hsLXS := belowLog_lt (by omega) MF.lxs hbl
  have hsj : s = slOf σ Kr rx rs rp j :=
    hW.uniq_raw (by omega) (by rw [segsOf_raws]; omega) hl
  have hslot : slotOf rd σ 0 (lxSlots σ) j = s := by
    rw [lxSlots_eq MF, slotOf_raw hW (by omega) (by omega) (by omega) (by omega), ← hsj,
      Nat.sub_zero]
  rw [hslot, slot_claimAt (claimAt_of_xmssOut hout)]
  rfl

/-- **The claim at a raw leanSPHINCS check's slot is the one its check writes**, the slot the one
holding its mark `n_raw_x + j`. -/
theorem sphincs_raw_claim (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) {j : ℕ}
    (hj : j < lg σ 5) :
    (rawSphincs σ wS j).1.toClaim =
      claimAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j)) := by
  have hT := total_lt MF
  have hR := regions_eq σ
  have hc := cw.sphincs _ (MF.raws j hj).1
  have e : rawSphincs σ wS j = wS (gen ^ j :: l3Args σ) := rfl
  generalize wS (gen ^ j :: l3Args σ) = r at hc e
  rw [l3Args, MF.spcov] at hc
  obtain ⟨s, hbl, hl, hout⟩ := rawS_of_out hm hc
  have hsLSS := belowLog_lt (by omega) MF.lss hbl
  rw [MF.lxs, (MF.counts 2 (by simp)).1, ← pow_add, ← pow_add, loadHolds_mul_gen_pow,
    Nat.add_zero] at hl
  have hsj := hW.uniq_raw (by omega) (by rw [segsOf_raws]; omega) hl
  have hslot : slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j) = s := by
    rw [nRawX_eq, lxSlots_eq MF, lsSlots_eq MF,
      slotOf_raw hW (by omega) (by omega) (by omega) (by omega)]
    omega
  rw [hslot, slot_claimAt (claimAt_of_sphincsOut hout), e]

omit MF hW in
/-- **Every raw leanXMSS signature verifies its claim.** -/
theorem xmss_raw_verify (hm : MemOk rd) (MF : MainFacts C rd σ)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wP wD wV wA).xmssSignatures,
      LeanXmss.verify raw.1.1 raw.1.2 raw.2 = true := by
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hraw
  rw [List.mem_range, nRawX_eq] at hj
  obtain ⟨s, -, -, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj).1) _ _ _ _ rfl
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
  have hc := cw.sphincs _ (MF.raws j hj).1
  have e : rawSphincs σ wS j = wS (gen ^ j :: l3Args σ) := rfl
  generalize wS (gen ^ j :: l3Args σ) = r at hc e
  rw [l3Args, MF.spcov] at hc
  obtain ⟨s, -, -, hout⟩ := rawS_of_out hm hc
  rw [e]
  rw [Sphincs.verify_eq_verifyWithKeccak]
  exact hout.2 hm MF.bytes

/-! ### The raw leanPCS statements -/

/-- **The slot a raw leanPCS statement's iteration range-checks** is the one holding its mark
(`rawPcsSlot`). -/
theorem rawPcsSlot_eq {j s : ℕ} (hj : j < lg σ 8) (hs : s < LPS σ)
    (hl : LoadHolds rd (σ (.n (val% «main» "pc_cover")) * gen ^ s) 0
      (σ (.n (val% «main» "meta[2]")) * σ (.n (val% «main» "meta[5]")) * gen ^ j)) :
    rawPcsSlot rd σ j = s := by
  have hT := total_lt MF
  have hR := regions_eq σ
  rw [pccov_eq MF, (MF.counts 2 (by simp)).1, (MF.counts 5 (by simp)).1, mul_assoc, ← pow_add,
    ← pow_add, ← pow_add, loadHolds_gen_pow_iff, Nat.add_zero] at hl
  have hsj := hW.uniq_raw (by omega) (by rw [segsOf_raws]; omega) hl
  unfold rawPcsSlot
  rw [nRawX_eq, nRawS_eq, lxSlots_eq MF, lsSlots_eq MF, pcSlots_eq MF,
    slotOf_raw hW (by omega) (by omega) (by omega) le_rfl]
  omega

/-- **A raw leanPCS statement's call, at the word it returned**, given the chain's cell before it:
the three cells at its slot hold the statement of the claims `wP` names at the call's words, every
opening accepted (`CalleesWC.pcs`), the returned word is `g^(their number)`, and the chain's next
cell is the cell before times it. -/
theorem pcs_raw_call (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) {j A : ℕ}
    (hj : j < lg σ 8) (hA : LoadHolds rd (pcsOpened σ) j (gen ^ A)) :
    ∃ nc : E, Pcs.PcsStatementOut rd
        (σ (.n (val% «main» "pc_table")) * gen ^ (pcsCells * rawPcsSlot rd σ j))
        (wP (pcsArgs rd σ j) [nc]) ∧
      nc = gen ^ (wP (pcsArgs rd σ j) [nc]).length ∧
      LoadHolds rd (pcsOpened σ) (j + 1) (gen ^ A * nc) := by
  have hT := total_lt MF
  have hR := regions_eq σ
  obtain ⟨s, nc, base, hbl, hl, hcall, hb0, hb1⟩ := MF.rawp j hj
  have hs := belowLog_lt (by omega) MF.pcs hbl
  have hslot : rawPcsSlot rd σ j = s := rawPcsSlot_eq MF hW hj (by omega) hl
  rw [loadHolds_gen_pow_iff, Nat.add_zero] at hb0
  rw [loadHolds_gen_pow_iff] at hb1
  rw [loadHolds_unique hb0 hA] at hb1
  have hpre : Pcs.PcsPre rd [σ (.n (val% «main» "pc_table")) * gen ^ (pcsCells * s), tabsW σ] := by
    rw [tabsW, word_winTab]; exact Pcs.pcsPre_of_exp MF.win MF.split
  obtain ⟨hr, hout⟩ := cw.pcs _ _ hcall hpre
  unfold Pcs.pcsRets at hr
  refine ⟨nc, ?_, ?_, hb1⟩
  · rw [pcsArgs, hslot]; exact hout
  · rw [pcsArgs, hslot]; exact (List.cons.inj hr).1

/-- **The chain `pcs_opened`'s cells are powers of `g`**: cell `j`'s exponent is at most
`LeanPcs.maxClaimsPerStatement · j`. -/
theorem opened_pow (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    ∀ j ≤ lg σ 8, ∃ A ≤ LeanPcs.maxClaimsPerStatement * j,
      LoadHolds rd (pcsOpened σ) j (gen ^ A) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, Nat.le_refl _, by rw [pow_zero]; exact MF.opened0⟩
  | succ j ih =>
    intro hj
    obtain ⟨A, hA, hl⟩ := ih (by omega)
    obtain ⟨nc, hout, hnc, hnext⟩ := pcs_raw_call MF hW cw (by omega) hl
    have := hout.length.2
    rw [hnc, ← pow_add] at hnext
    exact ⟨_, by rw [Nat.mul_succ]; omega, hnext⟩

/-- **Every cell of the chain holds at most `g^PCS_MAX_OPENINGS`**: its exponent is at most the
last cell's, which `main` range-checks. -/
theorem opened_le (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    ∀ d j, j + d = lg σ 8 → ∀ A ≤ LeanPcs.maxClaimsPerStatement * j,
      LoadHolds rd (pcsOpened σ) j (gen ^ A) → A ≤ pcsMaxOpenings := by
  have h8 := (MF.counts 8 (by simp)).2
  have hM : LeanPcs.maxClaimsPerStatement ≤ 2 ^ 16 := by decide
  have hcap : pcsMaxOpenings < 2 ^ 32 := by decide
  have hsmall : ∀ j ≤ lg σ 8, ∀ A ≤ LeanPcs.maxClaimsPerStatement * j, A < 2 ^ 64 - 1 := by
    intro j hj A hA
    have : LeanPcs.maxClaimsPerStatement * j ≤ 2 ^ 16 * 2 ^ 32 := Nat.mul_le_mul hM (by omega)
    omega
  intro d
  induction d with
  | zero =>
    intro j hj A hA hl
    obtain rfl : j = lg σ 8 := by omega
    obtain ⟨e, he, hN⟩ := MF.openedN
    rw [gen_pow_inj (hsmall _ le_rfl A hA) (by omega) (loadHolds_unique hl hN)]
    exact he
  | succ d ih =>
    intro j hj A hA hl
    obtain ⟨nc, hout, hnc, hnext⟩ := pcs_raw_call MF hW cw (by omega) hl
    have := hout.length.2
    rw [hnc, ← pow_add] at hnext
    have := ih (j + 1) (by omega) _ (by rw [Nat.mul_succ]; omega) hnext
    omega

/-- **A raw leanPCS statement's check, given the chain's cell before it**: the three cells at its
slot hold the statement of its claims, every opening accepted (`Pcs.PcsStatementOut`, from
`CalleesWC.pcs` at the words `rawPcs` reads: the call's returned word is `g` to the difference of
the exponents of the chain's cells), and the chain's next cell counts its claims in. -/
theorem pcs_raw_step (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) {j A : ℕ}
    (hj : j < lg σ 8) (hAle : A ≤ LeanPcs.maxClaimsPerStatement * j)
    (hA : LoadHolds rd (pcsOpened σ) j (gen ^ A)) :
    Pcs.PcsStatementOut rd
        (σ (.n (val% «main» "pc_table")) * gen ^ (pcsCells * rawPcsSlot rd σ j))
        (rawPcs rd σ wP j).2 ∧
      LoadHolds rd (pcsOpened σ) (j + 1) (gen ^ (A + (rawPcs rd σ wP j).2.length)) := by
  obtain ⟨nc, hout, hnc, hnext⟩ := pcs_raw_call MF hW cw hj hA
  have hlen := hout.length.2
  have hnext' := hnext
  rw [hnc, ← pow_add] at hnext'
  have hcap : pcsMaxOpenings < 2 ^ 34 := by decide
  have h0 := opened_le MF hW cw (lg σ 8 - j) j (by omega) A hAle hA
  have h1 := opened_le MF hW cw (lg σ 8 - (j + 1)) (j + 1) (by omega) _
    (by rw [Nat.mul_succ]; omega) hnext'
  have hrets : rawPcsRets rd σ j = [nc] := by
    unfold rawPcsRets
    rw [cellAt_eq_memAt, memAt_of_load hnext', memAt_of_load hA, gLog_gen_pow (by omega),
      gLog_gen_pow (by omega), Nat.add_sub_cancel_left, ← hnc]
  have hw : (rawPcs rd σ wP j).2 = wP (pcsArgs rd σ j) [nc] := by
    show wP (pcsArgs rd σ j) (rawPcsRets rd σ j) = _
    rw [hrets]
  rw [hw]
  exact ⟨hout, hnext'⟩

/-- The claims the raw leanPCS statements before the `j`-th open. -/
noncomputable def openedBefore (rd : Reader) (σ : Val)
    (wP : List E → List E → List (Bytes × Proof)) (j : ℕ) : ℕ :=
  ((List.range j).map fun i => (rawPcs rd σ wP i).2.length).sum

omit MF hW in
theorem openedBefore_succ (j : ℕ) :
    openedBefore rd σ wP (j + 1) = openedBefore rd σ wP j + (rawPcs rd σ wP j).2.length := by
  unfold openedBefore
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- **The chain `pcs_opened`**: its cell `j` holds `g^(the claims opened before statement j)`. -/
theorem opened_eq (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    ∀ j ≤ lg σ 8, openedBefore rd σ wP j ≤ LeanPcs.maxClaimsPerStatement * j ∧
      LoadHolds rd (pcsOpened σ) j (gen ^ openedBefore rd σ wP j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have := MF.opened0
    rw [show openedBefore rd σ wP 0 = 0 by simp [openedBefore], pow_zero]
    exact ⟨Nat.le_refl _, this⟩
  | succ j ih =>
    intro hj
    obtain ⟨hle, hl⟩ := ih (by omega)
    obtain ⟨hout, hnext⟩ := pcs_raw_step MF hW cw (by omega) hle hl
    have := hout.length.2
    rw [openedBefore_succ]
    exact ⟨by rw [Nat.mul_succ]; omega, hnext⟩

/-- **Every raw leanPCS statement's check**: the cells at its slot hold the statement of its
claims, every opening accepted. -/
theorem pcs_raw_out (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) {j : ℕ}
    (hj : j < lg σ 8) :
    Pcs.PcsStatementOut rd
      (σ (.n (val% «main» "pc_table")) * gen ^ (pcsCells * rawPcsSlot rd σ j))
      (rawPcs rd σ wP j).2 :=
  (pcs_raw_step MF hW cw hj (opened_eq MF hW cw j (by omega)).1
    (opened_eq MF hW cw j (by omega)).2).1

/-- **Every raw leanPCS statement is the statement of its claims, each opening accepted.** -/
theorem pcs_raw_verify (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wP wD wV wA).pcsStatements,
      LeanPcs.statement (raw.2.map (·.1)) = some raw.1 ∧
        ∀ opening ∈ raw.2, LeanPcs.verify opening.1 opening.2 = true := by
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hraw
  rw [List.mem_range, nRawP_eq] at hj
  rw [rawPcs_fst]
  exact pcsAt_of_out (pcs_raw_out MF hW cw hj)

/-- **A node's raw leanPCS openings are at most `PCS_MAX_OPENINGS`**: the chain's last cell holds
`g^(their number)`, and `main` range-checks it. -/
theorem raw_pcs_capped (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    RawPcsCapped pcsMaxOpenings (decWit σ rd wX wS wP wD wV wA) := by
  obtain ⟨hle, hl⟩ := opened_eq MF hW cw (lg σ 8) le_rfl
  have e1 : ((decWit σ rd wX wS wP wD wV wA).pcsStatements.map (·.2.length)).sum =
      openedBefore rd σ wP (lg σ 8) := by
    show (((List.range (nRawP σ)).map (rawPcs rd σ wP)).map (·.2.length)).sum = _
    rw [nRawP_eq, List.map_map, openedBefore]
    rfl
  rw [RawPcsCapped, e1]
  exact opened_le MF hW cw 0 (lg σ 8) (Nat.add_zero _) _ hle hl

include hK

omit hK hW in
/-- **The decoded statement's digest** is the one `statement_digest` computes: the hashed cells'
top limbs are zero, so each declared claim's bytes are its slot's cells', and each declared leanPCS
statement's are its slot's cells' on a zero padding lane (`PcsPadZero`). -/
theorem own_digest (hpad : PcsPadZero rd σ) :
    [σ (.n (val% «main» "own_0")), σ (.n (val% «main» "own_1"))] =
      digestCells (statementDigest (decIv σ) (decStmt σ rd)) := by
  obtain ⟨cells, hlen, hreads, hrets⟩ := (statement_digest_sound rd _ _ MF.stmt)
  obtain ⟨cx, hlx, hrx, hdx, htx⟩ := MF.xlist
  obtain ⟨cs, hls, hrs, hds, hts⟩ := MF.slist
  obtain ⟨cp, hlp, hrp, hdp, -⟩ := MF.plist
  have hx := xmss_digest_id (slotsHold_of_readsAt hrx hlx) htx
  have hs := sphincs_digest_id (slotsHold_of_readsAt hrs hls) hts
  have hp := pcs_digest_id (slotsHold_of_readsAt hrp hlp)
    fun j hj => hpad j (Or.inl (by rw [gLog_lg]; exact hj))
  obtain ⟨p0, p1⟩ := pick_cells MF
  have eXd : (decStmt σ rd).claims.xmss =
      (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eSd : (decStmt σ rd).claims.sphincs =
      (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have ePd : (decStmt σ rd).claims.pcs =
      (List.range (lg σ 6)).map (pcsAt rd (σ (.n (val% «main» "pc_table")))) := by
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
  have hpd : digestBytes (claimListDigest pcsStatementBytes (decStmt σ rd).claims.pcs) =
      cellsBytes [σ (.n (val% «main» "pd_0")), σ (.n (val% «main» "pd_1"))] := by
    rw [ePd, hp]; exact digestBytes_of_cells hdp
  have hda : digestBytes (decStmt σ rd).claims.daDigest =
      cellsBytes [σ (.n (val% «main» "own_0~2")), σ (.n (val% «main» "own_0~3"))] := by
    rw [eD]; exact (daDigestAt_of_loads p0 p1).2
  rw [hrets.2, statementDigest_of_parts (digestBytes_decIv σ) hxd hsd hpd hda hdef]

/-- **Every declared leanXMSS claim, with its multiplicity, is a raw check's claim or in a child's
list.** -/
theorem xmss_covered (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    (decStmt σ rd).claims.xmss.Subperm
      (((List.range (nRawX σ)).map (rawXmss σ wX)).map (·.1) ++
        ((decWit σ rd wX wS wP wD wV wA).children.map (·.statement.claims.xmss)).flatten) := by
  have hT := total_lt MF
  have hR := regions_eq σ
  have eD : (decStmt σ rd).claims.xmss = (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eC : (decWit σ rd wX wS wP wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawX σ)).map (rawXmss σ wX)).map (·.1) =
      ((List.range (lg σ 2)).map (slotOf rd σ 0 (lxSlots σ))).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    rw [List.map_map, List.map_map, nRawX_eq]
    exact List.map_congr_left fun j hj => by
      rw [Function.comp_apply, Function.comp_apply, xmssAt, ← xmss_raw_claim MF hW hm cw (List.mem_range.mp hj),
        LeanXmssClaim.ofClaim_toClaim]
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.xmss)).flatten =
      (((List.range (lg σ 9)).map fun c => (List.range (Kr c).ex).map (Kr c).ox).flatten).map
        (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement,
      kidStmt_eq MF hK hW (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [eD, eC, e1, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  rcases xmss_writer MF hW (k := k) (by omega) with ⟨j, hj, hjk⟩ | ⟨c, hc, j, hj, hjk⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩)
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩⟩)

/-- **Every declared leanSPHINCS claim, with its multiplicity, is a raw check's claim or in a
child's list.** -/
theorem sphincs_covered (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    (decStmt σ rd).claims.sphincs.Subperm
      (((List.range (nRawS σ)).map (rawSphincs σ wS)).map (·.1) ++
        ((decWit σ rd wX wS wP wD wV wA).children.map (·.statement.claims.sphincs)).flatten) := by
  have hT := total_lt MF
  have hR := regions_eq σ
  have eD : (decStmt σ rd).claims.sphincs = (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eC : (decWit σ rd wX wS wP wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawS σ)).map (rawSphincs σ wS)).map (·.1) =
      ((List.range (lg σ 5)).map (fun j => slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j))).map
        (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    rw [List.map_map, List.map_map, nRawS_eq]
    exact List.map_congr_left fun j hj => by
      rw [Function.comp_apply, Function.comp_apply, sphincsAt,
        ← sphincs_raw_claim MF hW hm cw (List.mem_range.mp hj), LeanSphincsClaim.ofClaim_toClaim]
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.sphincs)).flatten =
      (((List.range (lg σ 9)).map fun c => (List.range (Kr c).es).map (Kr c).os).flatten).map
        (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement,
      kidStmt_eq MF hK hW (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [eD, eC, e1, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  rcases sphincs_writer MF hW (k := k) (by omega) with ⟨j, hj, hjk⟩ | ⟨c, hc, j, hj, hjk⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩)
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩⟩)

/-- **The decoded witness holds the decoded signature claims** (`SignatureClaimsHeld`): the raw
signatures' claims are the ones their checks write (`xmss_raw_claim`, `sphincs_raw_claim`). -/
theorem signatures_held (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    SignatureClaimsHeld (decStmt σ rd) (decWit σ rd wX wS wP wD wV wA) :=
  ⟨xmss_raw_verify hm MF cw, sphincs_raw_verify hm MF cw, xmss_covered MF hK hW hm cw,
    sphincs_covered MF hK hW hm cw⟩

/-- **Every declared leanPCS statement, with its multiplicity, is a raw statement or in a child's
list.** -/
theorem pcs_covered :
    (decStmt σ rd).claims.pcs.Subperm
      (((List.range (nRawP σ)).map (rawPcs rd σ wP)).map (·.1) ++
        ((decWit σ rd wX wS wP wD wV wA).children.map (·.statement.claims.pcs)).flatten) := by
  have hT := total_lt MF
  have hR := regions_eq σ
  have eD : (decStmt σ rd).claims.pcs =
      (List.range (lg σ 6)).map (pcsAt rd (σ (.n (val% «main» "pc_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eC : (decWit σ rd wX wS wP wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' statements, each its slot's: the raw statements', then each child's list's
  have e1 : ((List.range (nRawP σ)).map (rawPcs rd σ wP)).map (·.1) =
      ((List.range (lg σ 8)).map (rawPcsSlot rd σ)).map (pcsAt rd (σ (.n (val% «main» "pc_table")))) := by
    rw [List.map_map, List.map_map, nRawP_eq]
    exact List.map_congr_left fun j _ => by
      rw [Function.comp_apply, Function.comp_apply, rawPcs_fst]
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.pcs)).flatten =
      (((List.range (lg σ 9)).map fun c => (List.range (Kr c).ep).map (Kr c).op).flatten).map
        (pcsAt rd (σ (.n (val% «main» "pc_table")))) := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement,
      kidStmt_eq MF hK hW (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [eD, eC, e1, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  rcases pcs_writer MF hW (k := k) (by omega) with ⟨j, hj, hjk⟩ | ⟨c, hc, j, hj, hjk⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩)
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hjk⟩⟩)

/-- **The decoded witness holds the decoded leanPCS statements** (`PcsStatementsHeld`): each raw
statement is the one its check wrote in its slot (`pcs_raw_verify`), and the declared statements
are covered as the signature claims are, on the third region (`pcs_covered`). -/
theorem pcs_held (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    PcsStatementsHeld (decStmt σ rd) (decWit σ rd wX wS wP wD wV wA) :=
  ⟨pcs_raw_verify MF hW cw, pcs_covered MF hK hW⟩

/-- **The leanPCS entries the lists hash have zero padding lanes** (`PcsPadZero`). A slot of a
child's list has one by `child_claim_list_digest`'s check of each entry's last cell
(`KidList.padAt`). A declared slot's writer (`pcs_writer`) is a raw statement's check, which wrote
the statement's cells there (`Pcs.PcsStatementOut`, `pcsStatementCells_pad`), or an entry of a
child's list. -/
theorem pcsPadZero (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) :
    PcsPadZero rd σ := by
  have hkids : ∀ c < nKids σ, ∀ s ∈ kidPcsSlots rd σ c,
      PcsPadAt rd (σ (.n (val% «main» "pc_table"))) s := by
    intro c hc s hs
    rw [nKids_eq] at hc
    rw [kidPcsSlots_eq MF hK hW hc] at hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    exact (hK c hc).plist.padAt j (List.mem_range.mp hj)
  have hcl : ∀ st : LeanPcs.Statement, (LeanVM.Guest.Prover.pcsStatementCells st).length = 3 :=
    fun st => by
      simp [LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes,
        length_pcsStatementBytes]
  rintro s (hs | ⟨c, hc, hs⟩)
  · rw [gLog_lg] at hs
    rcases pcs_writer MF hW (k := s) (show s < lg σ 6 + lg σ 7 by omega) with
      ⟨j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
    · obtain ⟨st, -, hr, -⟩ := pcs_raw_out MF hW cw hj
      have hl := hr 2 (by rw [hcl]; decide)
      rw [loadHolds_gen_pow_iff] at hl
      unfold PcsPadAt
      rw [cellAt_eq_memAt, memAt_of_load hl]
      have := pcsStatementCells_pad st
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcl]; decide),
        Option.getD_some] at this
    · refine hkids c (by rw [nKids_eq]; exact hc) _ ?_
      rw [kidPcsSlots_eq MF hK hW hc]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  · exact hkids c hc s hs

omit hK hW in
/-- **The DA digest**: with the direct DA check, the digest of the claim it returns, which the
decoded matrix opens; without it, zeros or a child's. -/
theorem da_rel {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature}
    {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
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
