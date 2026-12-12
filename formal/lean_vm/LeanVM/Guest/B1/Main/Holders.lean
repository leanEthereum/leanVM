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
import LeanVM.Guest.B1.Sig.ClaimRaw
import LeanVM.Guest.B1.Digest.Range
import Mathlib.Tactic.IntervalCases

/-!
# Decoded digests

* `SlotsHold`, `claimAt_slots`: slots holding cells, `claimCells` a slot, are the cells
  (`claimAt`);
* `claim_digest`, `xmss_digest`, `sphincs_digest`: a list of claims read at slots whose cells are
  `cells`, each claim canonical, hashes as `cells` (`bytes_ofClaim`);
* `daDigestAt_of_loads`: a DA digest slot of `da_digests` of two loads, its bytes theirs;
* `statementDigest_parts`: a statement's digest from the bytes of its header cells and deferred
  cells (`stmtBytes`);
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

/-- The slots `o j`, `j < n`, of the table at `p` hold `cells`, `claimCells` a slot. -/
def SlotsHold (rd : Reader) (p : E) (o : ℕ → ℕ) (n : ℕ) (cells : List E) : Prop :=
  cells.length = claimCells * n ∧ ∀ j < n, ∀ i < claimCells,
    LoadHolds rd p (claimCells * o j + i) (cells.getD (claimCells * j + i) 0)

private theorem claimCells_lt {j n i : ℕ} (hj : j < n) (hi : i < claimCells) :
    claimCells * j + i < claimCells * n := by
  have e : claimCells = 5 := rfl
  rw [e] at hi ⊢; omega

theorem slotsHold_of_readsAt {p : E} {n : ℕ} {cells : List E} (h : ReadsAt rd p cells)
    (hl : cells.length = claimCells * n) : SlotsHold rd p id n cells := by
  refine ⟨hl, fun j hj i hi => ?_⟩
  have := h (claimCells * j + i) (by rw [hl]; exact claimCells_lt hj hi)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact claimCells_lt hj hi),
    Option.getD_some]

/-- A slot's five cells. -/
theorem claimAt_slots {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells)
    {j : ℕ} (hj : j < n) :
    claimAt rd p (o j) = Vector.ofFn fun i : Fin 5 ↦ cells.getD (5 * j + i) 0 := by
  unfold claimAt
  congr 1
  funext i
  rw [cellAt_eq_memAt, memAt_of_load (h.2 j hj i i.isLt)]

/-- A cell of cells with zero top limbs, or the default, has a zero top limb. -/
theorem getD_top {cells : List E} (ht : ∀ x ∈ cells, x.limb 2 = 0) (m : ℕ) : (cells.getD m 0).limb 2 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : cells[m]? with
  | none => exact limb_zero 2
  | some x => exact ht x (List.mem_of_getElem? h)

/-- A slot's cells whose last cell is in `K` and whose top limbs are zero are canonical. -/
theorem canonical_slot {cells : List E} {n j : ℕ} (hc : CellsCanonical cells n)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) (hj : j < n) :
    Canonical (Vector.ofFn fun i : Fin 5 ↦ cells.getD (5 * j + i) 0) := by
  have e : claimCells = 5 := rfl
  have h := hc j hj
  rw [e] at h
  exact And.intro (by simpa using h.1) fun i => by simpa using getD_top ht (5 * j + i)

/-- **A list of claims read at the slots `o j` of a table hashes as the slots' cells** when each
claim is canonical, for a reading `ofClaim` whose canonical claims' bytes are their cells'. -/
theorem claim_digest {α : Type} {ofClaim : Claim → α} {bytes : α → List UInt8}
    (hb : ∀ c, Canonical c → bytes (ofClaim c) = Node.cellBytes c) {p : E} {o : ℕ → ℕ} {n : ℕ}
    {cells : List E} (h : SlotsHold rd p o n cells) (hc : CellsCanonical cells n)
    (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest bytes ((List.range n).map fun j => ofClaim (claimAt rd p (o j))) =
      keccak256 (cellsBytes cells) := by
  unfold claimListDigest claimListPreimage
  rw [← claims_bytes cells n h.1, List.flatMap_map, List.flatMap_map, List.flatMap_def, List.flatMap_def]
  refine congrArg (fun l => keccak256 (List.flatten l)) (List.map_congr_left fun j hj => ?_)
  rw [claimAt_slots h (List.mem_range.mp hj)]
  exact hb _ (canonical_slot hc ht (List.mem_range.mp hj))

theorem xmss_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells)
    (hc : CellsCanonical cells n) (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanXmssClaim.bytes ((List.range n).map fun j => xmssAt rd p (o j)) =
      keccak256 (cellsBytes cells) :=
  claim_digest (ofClaim := LeanXmssClaim.ofClaim) (fun _ hc => LeanXmssClaim.bytes_ofClaim hc) h hc ht

theorem sphincs_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells)
    (hc : CellsCanonical cells n) (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanSphincsClaim.bytes ((List.range n).map fun j => sphincsAt rd p (o j)) =
      keccak256 (cellsBytes cells) :=
  claim_digest (ofClaim := LeanSphincsClaim.ofClaim) (fun _ hc => LeanSphincsClaim.bytes_ofClaim hc) h hc ht

theorem xmss_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold rd p id n cells)
    (hc : CellsCanonical cells n) (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanXmssClaim.bytes ((List.range n).map (xmssAt rd p)) = keccak256 (cellsBytes cells) :=
  xmss_digest h hc ht

theorem sphincs_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold rd p id n cells)
    (hc : CellsCanonical cells n) (ht : ∀ x ∈ cells, x.limb 2 = 0) :
    claimListDigest LeanSphincsClaim.bytes ((List.range n).map (sphincsAt rd p)) =
      keccak256 (cellsBytes cells) :=
  sphincs_digest h hc ht

/-- Slots whose claims are canonical hold canonical cells. -/
theorem cellsCanonical_of_slots {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E}
    (h : SlotsHold rd p o n cells) (hc : ∀ j < n, Canonical (claimAt rd p (o j))) :
    CellsCanonical cells n := fun j hj => by
  have h' := hc j hj
  rw [claimAt_slots h hj] at h'
  have e : claimCells = 5 := rfl
  rw [e]
  exact And.intro (by simpa using h'.1) (by simpa using h'.2 4)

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

theorem cellsBytes_eight (a b c d e f g h : E) :
    cellsBytes [a, b, c, d, e, f, g, h] =
      cellsBytes [a, b] ++ cellsBytes [c, d] ++ cellsBytes [e, f] ++ cellsBytes [g, h] := by
  simp [cellsBytes]

/-- **A statement's digest from its parts**: the header cells' bytes and the 24 deferred cells. -/
theorem statementDigest_parts {iv : Digest256} {s : NodeStatement} {s0 s1 x0 x1 y0 y1 d0 d1 : E}
    {defer : List E} (hiv : digestBytes iv = cellsBytes [s0, s1])
    (hx : digestBytes (claimListDigest LeanXmssClaim.bytes s.claims.xmss) = cellsBytes [x0, x1])
    (hs : digestBytes (claimListDigest LeanSphincsClaim.bytes s.claims.sphincs) = cellsBytes [y0, y1])
    (hda : digestBytes s.claims.daDigest = cellsBytes [d0, d1])
    (hdef : s.deferredClaim.toWords = defer) :
    statementDigest iv s = keccak256 (stmtBytes [s0, s1, x0, x1, y0, y1, d0, d1] defer) := by
  unfold statementDigest statementPreimage stmtBytes
  rw [hiv, hx, hs, hda, hdef, cellsBytes_eight]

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
  statement's (`statementDigest_parts`), and its two cells are the public input's;
* each child's statement's digest (`kid_digest`), so each child's proof is the deferring
  verifier's on the decoded child's statement (`verify_sub`'s contract);
* the raw signatures, each at the slot its mark is in, verify; every declared signature claim's
  holder, by the mark in its slot: a raw signature or the child whose segment holds the mark
  (`signatures_held`);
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

/-- **Child `c`'s statement's digest** is the one its `statement_digest` call computes. -/
theorem kid_digest (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c))
    {rx rs : ℕ → ℕ} (hW : Writers rd (σ (.n (val% «main» "cover"))) (segsOf σ K) (LXS σ) (LSS σ) (slOf σ K rx rs))
    {c : ℕ}
    (hc : c < lg σ 6) :
    [(K c).p0, (K c).p1] = digestCells (statementDigest (decIv σ) (kidStmt rd σ c)) := by
  have k := hK c hc
  rw [kidStmt_eq MF hK hW hc]
  have hx := xmss_digest (o := (K c).ox) (n := (K c).ex) (p := σ (.n (val% «main» "lx_table")))
    ⟨k.xlen, fun j hj i hi => (k.xrec j hj).2.2 i hi⟩ k.xcanon k.xtops
  have hs := sphincs_digest (o := (K c).os) (n := (K c).es) (p := σ (.n (val% «main» "lean_sphincs_table")))
    ⟨k.slen, fun j hj i hi => (k.srec j hj).2.2 i hi⟩ k.scanon k.stops
  have hxd : digestBytes (claimListDigest LeanXmssClaim.bytes
      ((List.range (K c).ex).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).ox j))) =
      cellsBytes [(K c).cx0, (K c).cx1] := by
    rw [hx]; exact digestBytes_of_cells k.xdig
  have hsd : digestBytes (claimListDigest LeanSphincsClaim.bytes
      ((List.range (K c).es).map fun j => sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).os j))) =
      cellsBytes [(K c).cs0, (K c).cs1] := by
    rw [hs]; exact digestBytes_of_cells k.sdig
  have hda := (daDigestAt_of_loads k.da0 k.da1).2
  have hdef :
      (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)).toWords = (K c).defer := by
    rw [readCells_of_readsAt k.defreads k.deflen]; exact deferOfCells_cells k.deflen
  have hst := statementDigest_parts (iv := decIv σ)
    (s := ⟨⟨(List.range (K c).ex).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).ox j),
        (List.range (K c).es).map fun j => sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).os j),
        daDigestAt rd σ c⟩,
       deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)⟩)
    (digestBytes_decIv σ) hxd hsd hda hdef
  rw [k.pdig, hst]

end
end LeanVM.Guest.B1.Main

/-!
# The raw signatures and the declared claims' holders

`signatures_held`: the decoded witness (`decWit`) holds the decoded claims (`decStmt`), as
`SignatureClaimsHeld` asks. The `j`-th raw leanXMSS signature is read at the slot holding the mark
`j` (`slotOf`, the writer's slot `slOf … j`, `slotOf_lx`; no other writer stores a raw
signature's mark, `slot_raw`): its writer's check is at that slot (`CalleesWC.xmss`), so it
verifies its slot's claim (`xmss_raw_verify`); likewise for leanSPHINCS at the mark `n_raw_x + j`
(`sphincs_raw_verify`). A slot has its writer `m` (`Writers.onto`); in the leanXMSS region the
writer is a raw leanXMSS signature (`m < RX`, the `m`-th raw signature, at that slot) or a
child's claim (the child `kid m`, whose rebuilt list holds the slot's claim at entry
`m - a (kid m)`): `xmss_writer`. Every holder's claim is its slot's read back (`xmssAt`,
`kidStmt_eq`) and the declared claims' slots are distinct, so the declared claims are a
sub-multiset of the holders' (`map_range_subperm`): `xmss_covered`; likewise for leanSPHINCS.

Every slot's five cells are canonical (`xmss_canonical`): a raw check writes its claim's `toClaim`
(`lxRaw_cells`), and a child's claim list asserts its claims canonical (`KidOk.xcanon`). So the
declared claims' bytes are their slots' cells (`bytes_ofClaim`), which `statement_digest` hashes:
`own_digest`.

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

theorem region_raw (S : Segs) (m : ℕ) :
    (m < S.RX → S.region m = 0) ∧ (S.RX ≤ m → m < S.RX + S.RS → S.region m = 1) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩ <;> unfold Segs.region
  · rw [ite_pos' h]
  · rw [ite_neg' (by omega), ite_pos' h2]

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

variable (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (Kr c)) {rx rs : ℕ → ℕ}
  (hW : Writers rd (σ (.n (val% «main» "cover"))) (segsOf σ Kr) (LXS σ) (LSS σ) (slOf σ Kr rx rs))
include MF hW

omit MF in
/-- The raw signatures' marks lie below the table's size. -/
theorem raw_le_total : lg σ 2 + lg σ 5 ≤ LXS σ + LSS σ := by
  have h := (segsOf σ Kr).a_mono (Nat.zero_le (segsOf σ Kr).NC)
  rw [hW.total, Segs.a.eq_1, segsOf_RX, segsOf_RS] at h
  exact h

/-- The slot of the leanXMSS region holding a raw signature's mark is its writer's. -/
theorem slotOf_lx {m : ℕ} (hm : m < lg σ 2 + lg σ 5) (hr : slOf σ Kr rx rs m < LXS σ) :
    slotOf rd σ 0 (lxSlots σ) m = slOf σ Kr rx rs m := by
  have hT := hW.small
  have hRT := raw_le_total hW
  unfold slotOf
  rw [lxSlots_eq MF]
  refine find_unique hr ?_ (fun t ht hp => ?_)
  · simp only [Nat.zero_add, markOf_eq, decide_eq_true_eq]
    rw [markAt_sl hW (by omega), (segsOf σ Kr).wmark_raw (by rw [segsOf_RX, segsOf_RS]; omega)]
  · simp only [Nat.zero_add, markOf_eq, decide_eq_true_eq] at hp
    exact slot_raw hW (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hp

/-- The slot of the leanSPHINCS region holding a raw signature's mark is its writer's, less the
leanXMSS region. -/
theorem slotOf_ls {m : ℕ} (hm : m < lg σ 2 + lg σ 5) (h1 : LXS σ ≤ slOf σ Kr rx rs m)
    (h2 : slOf σ Kr rx rs m < LXS σ + LSS σ) :
    slotOf rd σ (lxSlots σ) (lsSlots σ) m = slOf σ Kr rx rs m - LXS σ := by
  have hRT := raw_le_total hW
  unfold slotOf
  rw [lxSlots_eq MF, lsSlots_eq MF]
  refine find_unique (by omega) ?_ (fun t ht hp => ?_)
  · simp only [markOf_eq, decide_eq_true_eq, Nat.add_sub_cancel' h1]
    rw [markAt_sl hW (by omega), (segsOf σ Kr).wmark_raw (by rw [segsOf_RX, segsOf_RS]; omega)]
  · simp only [markOf_eq, decide_eq_true_eq] at hp
    have := slot_raw hW (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hp
    omega

omit MF in
/-- The writer of a mark at or past the raw writers is a child's, in its segment. -/
theorem mark_kid {m : ℕ} (h0 : (segsOf σ Kr).a 0 ≤ m) (hm : m < LXS σ + LSS σ) :
    (segsOf σ Kr).kid m < lg σ 6 ∧ (segsOf σ Kr).a ((segsOf σ Kr).kid m) ≤ m ∧
      m < (segsOf σ Kr).a ((segsOf σ Kr).kid m + 1) := by
  have := (segsOf σ Kr).kid_spec h0 (by rw [hW.total]; exact hm)
  rwa [segsOf_NC] at this

/-- **The writer of leanXMSS slot `k`** (`Writers.onto`): a raw signature, at the slot holding its
mark, or a child's claim. -/
theorem xmss_writer {k : ℕ} (hk : k < LXS σ) :
    (∃ j < lg σ 2, slotOf rd σ 0 (lxSlots σ) j = k) ∨
      ∃ c < lg σ 6, ∃ j < (Kr c).ex, (Kr c).ox j = k := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  obtain ⟨m, hm, hsm⟩ := hW.onto k (by omega)
  have hr0 : (segsOf σ Kr).region m = 0 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).1.mp (by omega)
  obtain ⟨rr0, rr1⟩ := region_raw (segsOf σ Kr) m
  simp only [segsOf_RX, segsOf_RS] at rr0 rr1
  by_cases hraw : m < lg σ 2
  · exact Or.inl ⟨m, hraw, by rw [slotOf_lx MF hW (m := m) (by omega) (by omega), hsm]⟩
  · have h0 : (segsOf σ Kr).a 0 ≤ m := by
      rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]
      by_contra hlt
      rw [rr1 (by omega) (by omega)] at hr0
      omega
    obtain ⟨hc, h1, h2⟩ := mark_kid hW h0 hm
    set c := (segsOf σ Kr).kid m
    have hj := (region_kid' (by rw [segsOf_NC]; exact hc) h1 h2).1.mp hr0
    rw [segsOf_ex] at hj
    refine Or.inr ⟨c, hc, m - (segsOf σ Kr).a c, by omega, ?_⟩
    rw [← slOf_x (rx := rx) (rs := rs) hc (by omega), Nat.add_sub_cancel' h1, hsm]

/-- **The writer of leanSPHINCS slot `k`**: a raw signature, at the slot holding its mark
`n_raw_x + j`, or a child's claim. -/
theorem sphincs_writer {k : ℕ} (hk : k < LSS σ) :
    (∃ j < lg σ 5, slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j) = k) ∨
      ∃ c < lg σ 6, ∃ j < (Kr c).es, (Kr c).os j = k := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  obtain ⟨m, hm, hsm⟩ := hW.onto (LXS σ + k) (by omega)
  have hr1 : (segsOf σ Kr).region m = 1 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).2.mp (by omega)
  obtain ⟨rr0, rr1⟩ := region_raw (segsOf σ Kr) m
  simp only [segsOf_RX, segsOf_RS] at rr0 rr1
  have hRX : lg σ 2 ≤ m := by by_contra h; rw [rr0 (by omega)] at hr1; omega
  by_cases hraw : m < lg σ 2 + lg σ 5
  · refine Or.inl ⟨m - lg σ 2, by omega, ?_⟩
    rw [nRawX_eq, Nat.add_sub_cancel' hRX, slotOf_ls MF hW (m := m) hraw (by omega) (by omega),
      hsm, Nat.add_sub_cancel_left]
  · have h0 : (segsOf σ Kr).a 0 ≤ m := by
      rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]; omega
    obtain ⟨hc, h1, h2⟩ := mark_kid hW h0 hm
    set c := (segsOf σ Kr).kid m
    have hj := (region_kid' (by rw [segsOf_NC]; exact hc) h1 h2).2.mp hr1
    rw [segsOf_ex, segsOf_es] at hj
    refine Or.inr ⟨c, hc, m - (segsOf σ Kr).a c - (Kr c).ex, by omega, ?_⟩
    have := slOf_s (σ := σ) (K := Kr) (rx := rx) (rs := rs) hc
      (j := m - (segsOf σ Kr).a c - (Kr c).ex) (by omega)
    rw [show (segsOf σ Kr).a c + (Kr c).ex + (m - (segsOf σ Kr).a c - (Kr c).ex) = m by omega,
      hsm] at this
    omega

variable {bytecode : List K} {wX : List E → List E × LeanXmss.SignatureFields}
  {wS : List E → List E × Sphincs.Signature}
  {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof}
  {wA : List E → BatchingHints}

/-- **The claim at a raw leanXMSS check's slot is the one its check writes** (`lxRaw`), the slot
the one holding its mark. -/
theorem xmss_raw_claim (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) {j : ℕ}
    (hj : j < lg σ 2) :
    Sig.lxRaw (rawXmss σ wX j).1 = claimAt rd (σ (.n (val% «main» "lx_table"))) (slotOf rd σ 0 (lxSlots σ) j) := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have hRT := raw_le_total hW
  obtain ⟨s, hbl, hl, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj).1) _ _ _ _ _ rfl
  have hsLXS := belowLog_lt (by omega) MF.lxs hbl
  have hsj : s = slOf σ Kr rx rs j :=
    hW.uniq_raw (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hl
  have hslot : slotOf rd σ 0 (lxSlots σ) j = s := by
    rw [slotOf_lx MF hW (by omega) (by rw [← hsj]; exact hsLXS), hsj]
  rw [hslot, slot_claimAt hout.1]
  rfl

/-- **The claim at a raw leanSPHINCS check's slot is the one its check writes** (`spRaw`), the
slot the one holding its mark `n_raw_x + j`. -/
theorem sphincs_raw_claim (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) {j : ℕ}
    (hj : j < lg σ 5) :
    Sig.spRaw (rawSphincs σ wS j).1 =
      claimAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j)) := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have hRT := raw_le_total hW
  have hc := cw.sphincs _ (MF.raws j hj).1
  have e : rawSphincs σ wS j = wS (gen ^ j :: l3Args σ) := rfl
  generalize wS (gen ^ j :: l3Args σ) = r at hc e
  rw [l3Args, MF.spcov] at hc
  obtain ⟨s, hbl, hl, hout⟩ := rawS_of_out hm hc
  have hsLSS := belowLog_lt (by omega) MF.lss hbl
  rw [MF.lxs, (MF.counts 2 (by simp)).1, ← pow_add, ← pow_add, loadHolds_mul_gen_pow,
    Nat.add_zero] at hl
  have hsj := hW.uniq_raw (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hl
  have hslot : slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j) = s := by
    rw [nRawX_eq, slotOf_ls MF hW (by omega) (by omega) (by omega)]
    omega
  rw [hslot, slot_claimAt hout.1, e]

omit MF hW in
/-- **Every raw leanXMSS signature verifies its claim**: its cells are the claim's, and its check
verifies the claim of its cells. -/
theorem xmss_raw_verify (hm : MemOk rd) (MF : MainFacts C rd σ)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wD wV wA).xmssSignatures,
      LeanXmss.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true := by
  intro raw hraw
  obtain ⟨r, hr, rfl⟩ := mem_sigsXmss hraw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range, nRawX_eq] at hj
  obtain ⟨s, -, -, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj).1) _ _ _ _ _ rfl
  exact hout.2.2 _ _ (LeanXmssClaim.cells_ofCells hout.2.1).symm hm MF.bytes

omit MF hW in
/-- **Every raw leanSPHINCS signature verifies its claim.** -/
theorem sphincs_raw_verify (hm : MemOk rd) (MF : MainFacts C rd σ)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wD wV wA).sphincsSignatures,
      Sphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true := by
  intro raw hraw
  obtain ⟨r, hr, rfl⟩ := mem_sigsSphincs hraw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range, nRawS_eq] at hj
  have hc := cw.sphincs _ (MF.raws j hj).1
  have e : rawSphincs σ wS j = wS (gen ^ j :: l3Args σ) := rfl
  generalize wS (gen ^ j :: l3Args σ) = r at hc e
  rw [l3Args, MF.spcov] at hc
  obtain ⟨s, -, -, hout⟩ := rawS_of_out hm hc
  rw [e]
  exact hout.2.2 _ _ (LeanSphincsClaim.cells_ofCells hout.2.1).symm hm MF.bytes

omit MF hW in
/-- **A raw leanXMSS check's cells are a claim's.** -/
theorem xmss_raw_cells (hm : MemOk rd) (MF : MainFacts C rd σ)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    ∀ r ∈ (List.range (nRawX σ)).map (rawXmss σ wX), ∃ c : LeanXmssClaim, c.cells = r.1 := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range, nRawX_eq] at hj
  obtain ⟨s, -, -, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj).1) _ _ _ _ _ rfl
  exact hout.2.1

omit MF hW in
/-- **A raw leanSPHINCS check's cells are a claim's.** -/
theorem sphincs_raw_cells (hm : MemOk rd) (MF : MainFacts C rd σ)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    ∀ r ∈ (List.range (nRawS σ)).map (rawSphincs σ wS), ∃ c : LeanSphincsClaim, c.cells = r.1 := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range, nRawS_eq] at hj
  have hc := cw.sphincs _ (MF.raws j hj).1
  have e : rawSphincs σ wS j = wS (gen ^ j :: l3Args σ) := rfl
  generalize wS (gen ^ j :: l3Args σ) = r at hc e
  rw [l3Args, MF.spcov] at hc
  obtain ⟨s, -, -, hout⟩ := rawS_of_out hm hc
  rw [e]
  exact hout.2.1

include hK

/-- **Every leanXMSS slot's claim is canonical**: a raw check writes a claim's `toClaim`
(`lxRaw_cells`), and a child's claim is canonical (`KidOk.xcanon`). -/
theorem xmss_canonical (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) {k : ℕ} (hk : k < LXS σ) :
    Canonical (claimAt rd (σ (.n (val% «main» "lx_table"))) k) := by
  rcases xmss_writer MF hW hk with ⟨j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [← xmss_raw_claim MF hW hm cw hj]
    obtain ⟨cl, hcl⟩ := xmss_raw_cells hm MF cw _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by rw [nRawX_eq]; exact hj), rfl⟩)
    rw [← hcl, Sig.lxRaw_cells]
    exact LeanXmssClaim.canonical_toClaim cl
  · have kk := hK c hc
    rw [claimAt_slots (o := (Kr c).ox) ⟨kk.xlen, fun j hj i hi => (kk.xrec j hj).2.2 i hi⟩ hj]
    exact canonical_slot kk.xcanon kk.xtops hj

/-- **Every leanSPHINCS slot's claim is canonical** (`spRaw_cells`, `KidOk.scanon`). -/
theorem sphincs_canonical (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) {k : ℕ} (hk : k < LSS σ) :
    Canonical (claimAt rd (σ (.n (val% «main» "lean_sphincs_table"))) k) := by
  rcases sphincs_writer MF hW hk with ⟨j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [← sphincs_raw_claim MF hW hm cw hj]
    obtain ⟨cl, hcl⟩ := sphincs_raw_cells hm MF cw _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by rw [nRawS_eq]; exact hj), rfl⟩)
    rw [← hcl, Sig.spRaw_cells]
    exact LeanSphincsClaim.canonical_toClaim cl
  · have kk := hK c hc
    rw [claimAt_slots (o := (Kr c).os) ⟨kk.slen, fun j hj i hi => (kk.srec j hj).2.2 i hi⟩ hj]
    exact canonical_slot kk.scanon kk.stops hj

/-- **The decoded statement's digest** is the one `statement_digest` computes: each declared
claim's slot is canonical (`xmss_canonical`, `sphincs_canonical`), so its claim's bytes are its
cells'. -/
theorem own_digest (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    [σ (.n (val% «main» "own_0")), σ (.n (val% «main» "own_1"))] =
      digestCells (statementDigest (decIv σ) (decStmt σ rd)) := by
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  obtain ⟨cells, hlen, hreads, hrets⟩ := (statement_digest_sound rd _ _ MF.stmt)
  obtain ⟨cx, hlx, hrx, hdx, htx⟩ := MF.xlist
  obtain ⟨cs, hls, hrs, hds, hts⟩ := MF.slist
  have hX := slotsHold_of_readsAt hrx hlx
  have hS := slotsHold_of_readsAt hrs hls
  have hx := xmss_digest_id hX
    (cellsCanonical_of_slots hX fun j hj => xmss_canonical MF hK hW hm cw (k := j) (by omega)) htx
  have hs := sphincs_digest_id hS
    (cellsCanonical_of_slots hS fun j hj => sphincs_canonical MF hK hW hm cw (k := j) (by omega)) hts
  obtain ⟨p0, p1⟩ := pick_cells MF
  have eXd : (decStmt σ rd).claims.xmss =
      (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eSd : (decStmt σ rd).claims.sphincs =
      (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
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
  have hda : digestBytes (decStmt σ rd).claims.daDigest =
      cellsBytes [σ (.n (val% «main» "own_0~2")), σ (.n (val% «main» "own_0~3"))] := by
    rw [eD]; exact (daDigestAt_of_loads p0 p1).2
  rw [hrets.2, statementDigest_parts (digestBytes_decIv σ) hxd hsd hda hdef]

/-- **Every declared leanXMSS claim, with its multiplicity, is a raw check's claim or in a child's
list.** -/
theorem xmss_covered (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    (decStmt σ rd).claims.xmss.Subperm
      (((List.range (nRawX σ)).map (rawXmss σ wX)).map (fun r => LeanXmssClaim.ofClaim (Sig.lxRaw r.1)) ++
        ((decWit σ rd wX wS wD wV wA).children.map (·.statement.claims.xmss)).flatten) := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eD : (decStmt σ rd).claims.xmss = (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eC : (decWit σ rd wX wS wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawX σ)).map (rawXmss σ wX)).map (fun r => LeanXmssClaim.ofClaim (Sig.lxRaw r.1)) =
      ((List.range (lg σ 2)).map (slotOf rd σ 0 (lxSlots σ))).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    rw [List.map_map, List.map_map, nRawX_eq]
    exact List.map_congr_left fun j hj =>
      congrArg LeanXmssClaim.ofClaim (xmss_raw_claim MF hW hm cw (List.mem_range.mp hj))
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.xmss)).flatten =
      (((List.range (lg σ 6)).map fun c => (List.range (Kr c).ex).map (Kr c).ox).flatten).map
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
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    (decStmt σ rd).claims.sphincs.Subperm
      (((List.range (nRawS σ)).map (rawSphincs σ wS)).map
          (fun r => LeanSphincsClaim.ofClaim (Sig.spRaw r.1)) ++
        ((decWit σ rd wX wS wD wV wA).children.map (·.statement.claims.sphincs)).flatten) := by
  have hT := MF.total.2
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have eD : (decStmt σ rd).claims.sphincs = (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eC : (decWit σ rd wX wS wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawS σ)).map (rawSphincs σ wS)).map
        (fun r => LeanSphincsClaim.ofClaim (Sig.spRaw r.1)) =
      ((List.range (lg σ 5)).map (fun j => slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j))).map
        (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    rw [List.map_map, List.map_map, nRawS_eq]
    exact List.map_congr_left fun j hj =>
      congrArg LeanSphincsClaim.ofClaim (sphincs_raw_claim MF hW hm cw (List.mem_range.mp hj))
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.sphincs)).flatten =
      (((List.range (lg σ 6)).map fun c => (List.range (Kr c).es).map (Kr c).os).flatten).map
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
signatures' claims are the ones their checks write, read back (`sigsXmss_claims`). -/
theorem signatures_held (hm : MemOk rd)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    SignatureClaimsHeld (decStmt σ rd) (decWit σ rd wX wS wD wV wA) :=
  ⟨xmss_raw_verify hm MF cw, sphincs_raw_verify hm MF cw,
    (xmss_covered MF hK hW hm cw).trans
      (by rw [← sigsXmss_claims (xmss_raw_cells hm MF cw)]; exact .refl _),
    (sphincs_covered MF hK hW hm cw).trans
      (by rw [← sigsSphincs_claims (sphincs_raw_cells hm MF cw)]; exact .refl _)⟩

omit hK hW in
/-- **The DA digest**: with the direct DA check, the digest of the claim it returns, which the
decoded matrix opens; without it, zeros or a child's. -/
theorem da_rel {bytecode : List K} {wX : List E → List E × LeanXmss.SignatureFields}
    {wS : List E → List E × Sphincs.Signature}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wD wV wA) :
    (∀ c m, (decWit σ rd wX wS wD wV wA).daMatrix = some (c, m) →
      (decStmt σ rd).claims.daDigest = daClaimDigest c ∧ m.Opens c.daRoot c.membershipChallenge) ∧
    ((decWit σ rd wX wS wD wV wA).daMatrix = none → (decStmt σ rd).claims.daDigest = zeroDigest ∨
      ∃ c ∈ (decWit σ rd wX wS wD wV wA).children,
        c.statement.claims.daDigest = (decStmt σ rd).claims.daDigest) := by
  have eD : (decStmt σ rd).claims.daDigest = daDigestAt rd σ (lg σ (val% «main» "da_pick")) := by
    unfold decStmt; simp only [gLog_lg]
  obtain ⟨-, hpl, hp1⟩ := MF.pick
  have h7 := MF.direct.2
  have hown := MF.own
  by_cases hd : lg σ 7 = 1
  · have hdec : (decWit σ rd wX wS wD wV wA).daMatrix =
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
  · have hd0 : lg σ 7 = 0 := by omega
    have hdec : (decWit σ rd wX wS wD wV wA).daMatrix = none := by
      unfold decWit; simp only [nDirect_eq, hd, ↓reduceIte]
    refine ⟨fun c m h => (by rw [hdec] at h; cases h), fun _ => ?_⟩
    rcases Nat.lt_or_ge (lg σ (val% «main» "da_pick")) (lg σ 6) with hlt | hge
    · show _ ∨ ∃ c ∈ (List.range (nKids σ)).map (decKid rd σ wV), _
      refine Or.inr ⟨decKid rd σ wV (lg σ (val% «main» "da_pick")),
        List.mem_map.mpr ⟨lg σ (val% «main» "da_pick"), List.mem_range.mpr (by rw [nKids_eq]; exact hlt), rfl⟩, ?_⟩
      rw [eD]; rfl
    · have hpe : lg σ (val% «main» "da_pick") = lg σ 6 := by omega
      obtain ⟨z0, z1⟩ := MF.daz hd0
      rw [hown, loadHolds_gen_pow_iff, Nat.add_zero] at z0
      rw [hown, loadHolds_gen_pow_iff] at z1
      refine Or.inl ?_
      rw [eD, hpe, (daDigestAt_of_loads z0 z1).1, digestOfCells_zero]

end Held

end
end LeanVM.Guest.B1.Main
