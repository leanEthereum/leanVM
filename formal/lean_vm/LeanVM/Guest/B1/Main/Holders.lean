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
public import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.B1.Digest.Range
import Mathlib.Tactic.IntervalCases

/-!
# Decoded digests

* `slotCells_of_loads`: a slot's six cells, from six loads;
* `xmss_digest`, `sphincs_digest`: a list of claims decoded at slots whose cells are `cells`, six
  a slot, their values' tails canonical, hashes as `cells`;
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

theorem slotCells_of_loads {p : E} {o : ℕ} {v : ℕ → E}
    (h : ∀ i < 6, LoadHolds rd p (6 * o + i) (v i)) :
    slotCells rd p o = [v 0, v 1, v 2, v 3, v 4, v 5] := by
  simp only [slotCells, readCells_eq_memRun, memRun, List.range_succ, List.range_zero,
    List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  have hl : ∀ k < 6, memAt rd (p * gen ^ (6 * o)) k = v k := fun k hk =>
    memAt_of_load ((loadHolds_mul_gen_pow rd p _ _ _).mpr (h k hk))
  rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega), hl 4 (by omega),
    hl 5 (by omega)]

/-- The tail cells of the slots of `cells`, six a slot, are canonical (`TailCanon`): each value's
last two bytes and zeros. -/
def TailsCanon (cells : List E) (n : ℕ) : Prop :=
  ∀ j < n, TailCanon (cells.getD (6 * j + 1) 0) ∧ TailCanon (cells.getD (6 * j + 3) 0)

/-- The slots `o j`, `j < n`, of the table at `p` hold `cells`, six a slot, their values' tails
canonical. -/
def SlotsHold (rd : Reader) (p : E) (o : ℕ → ℕ) (n : ℕ) (cells : List E) : Prop :=
  cells.length = 6 * n ∧ (∀ j < n, ∀ i < 6, LoadHolds rd p (6 * o j + i) (cells.getD (6 * j + i) 0)) ∧
    TailsCanon cells n

theorem slotsHold_of_readsAt {p : E} {n : ℕ} {cells : List E} (h : ReadsAt rd p cells)
    (hl : cells.length = 6 * n) (hc : TailsCanon cells n) : SlotsHold rd p id n cells := by
  refine ⟨hl, fun j hj i hi => ?_, hc⟩
  have := h (6 * j + i) (by omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- **Slots with canonical tail cells hold canonical cells**: the cells loaded at slots `o j` of
the table at `p`, each slot's tails canonical (`Sig.ClaimTailsAt`). -/
theorem tailsCanon_of_slots {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E}
    (hld : ∀ j < n, ∀ i < 6, LoadHolds rd p (6 * o j + i) (cells.getD (6 * j + i) 0))
    (ht : ∀ j < n, Sig.ClaimTailsAt rd (p * gen ^ (6 * o j))) : TailsCanon cells n := by
  intro j hj
  have l : ∀ i < 6, LoadHolds rd (p * gen ^ (6 * o j)) i (cells.getD (6 * j + i) 0) := fun i hi =>
    (loadHolds_mul_gen_pow rd p _ _ _).mpr (hld j hj i hi)
  obtain ⟨h1, h3⟩ := ht j hj _ _ _ _ (l 0 (by omega)) (l 1 (by omega)) (l 2 (by omega)) (l 3 (by omega))
  exact ⟨tailCanon_of_eq h1, tailCanon_of_eq h3⟩

/-- `tailsCanon_of_slots` for a list read from `p`. -/
theorem tailsCanon_of_readsAt {p : E} {n : ℕ} {cells : List E} (h : ReadsAt rd p cells)
    (hl : cells.length = 6 * n) (ht : ∀ j < n, Sig.ClaimTailsAt rd (p * gen ^ (6 * j))) :
    TailsCanon cells n :=
  tailsCanon_of_slots (o := id) (fun j hj i hi => by
    have := h (6 * j + i) (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]) ht

/-- **Every slot of the leanXMSS table holds canonical tail cells**: a declared claim's, pinned
where its list is hashed, or a duplicate's, pinned by `main_loop0`. -/
theorem lx_tails {C : CallRel} {rd : Reader} {σ : Val} (MF : MainFacts C rd σ) {s : ℕ} (hs : s < lg σ 0 + lg σ 1) :
    Sig.ClaimTailsAt rd (σ (.n (val% «main» "lx_table")) * gen ^ (6 * s)) := by
  by_cases h : s < lg σ 0
  · exact MF.xtails MF.bytes s h
  · obtain ⟨i, rfl⟩ : ∃ i, s = lg σ 0 + i := ⟨s - lg σ 0, by omega⟩
    have := MF.xdup i (by omega) MF.bytes
    rwa [(MF.counts 0 (by simp)).1, ← pow_add, ← pow_mul, mul_comm (lg σ 0 + i) 6] at this

/-- **Every slot of the leanSPHINCS table holds canonical tail cells**, as `lx_tails`. -/
theorem ls_tails {C : CallRel} {rd : Reader} {σ : Val} (MF : MainFacts C rd σ) {s : ℕ} (hs : s < lg σ 3 + lg σ 4) :
    Sig.ClaimTailsAt rd (σ (.n (val% «main» "lean_sphincs_table")) * gen ^ (6 * s)) := by
  by_cases h : s < lg σ 3
  · exact MF.stails MF.bytes s h
  · obtain ⟨i, rfl⟩ : ∃ i, s = lg σ 3 + i := ⟨s - lg σ 3, by omega⟩
    have := MF.sdup i (by omega) MF.bytes
    rwa [(MF.counts 3 (by simp)).1, ← pow_add, ← pow_mul, mul_comm (lg σ 3 + i) 6] at this

theorem slotCells_slots {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells)
    {j : ℕ} (hj : j < n) :
    slotCells rd p (o j) = [cells.getD (6 * j) 0, cells.getD (6 * j + 1) 0,
      cells.getD (6 * j + 2) 0, cells.getD (6 * j + 3) 0, cells.getD (6 * j + 4) 0,
      cells.getD (6 * j + 5) 0] :=
  slotCells_of_loads (v := fun i => cells.getD (6 * j + i) 0) (h.2.1 j hj)

/-- A slot's six cells, as the list's window. -/
theorem slot_window {cells : List E} {n j : ℕ} (hl : cells.length = 6 * n) (hj : j < n) :
    (cells.drop (6 * j)).take 6 = [cells.getD (6 * j) 0, cells.getD (6 * j + 1) 0,
      cells.getD (6 * j + 2) 0, cells.getD (6 * j + 3) 0, cells.getD (6 * j + 4) 0,
      cells.getD (6 * j + 5) 0] := by
  have hj6 : 6 * j + 6 ≤ cells.length := by omega
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_cons, List.length_nil] at h2
  have hlt : 6 * j + i < cells.length := by omega
  simp only [List.getElem_take, List.getElem_drop]
  interval_cases i <;>
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (show 6 * j < cells.length by omega)]

/-- A list of claims decoded at the slots `o j` of a table hashes as the slots' cells, when the
decoding of each slot is its cells' bytes at canonical tails. -/
theorem claims_digest {α : Type} (dec : E → E → E → E → E → E → α) (bytes : α → List UInt8)
    (hb : ∀ a b c d e f, TailCanon b → TailCanon d → bytes (dec a b c d e f) = cellsBytes [a, b, c, d, e, f])
    {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells) :
    ((List.range n).map fun j => let c := slotCells rd p (o j)
      dec (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0)).flatMap bytes =
        cellsBytes cells := by
  rw [← flatMap_slots dec bytes cells n h.1 fun s hs => by
    rw [slot_window h.1 hs]
    exact hb _ _ _ _ _ _ (h.2.2 s hs).1 (h.2.2 s hs).2]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [slotCells_slots h (List.mem_range.mp hj)]
  rfl

theorem xmss_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells) :
    claimListDigest xmssClaimValues ((List.range n).map fun j => xmssAt rd p (o j)) =
      keccak256 (cellsBytes cells) := by
  unfold claimListDigest claimListPreimage
  exact congrArg keccak256 (claims_digest Sig.xmssClaimOf (claimBytes xmssClaimValues)
    (fun a b c d e f hb hd => claimBytes_xmssClaimOf a b c d e f hb hd) h)

theorem sphincs_digest {p : E} {o : ℕ → ℕ} {n : ℕ} {cells : List E} (h : SlotsHold rd p o n cells) :
    claimListDigest sphincsClaimValues ((List.range n).map fun j => sphincsAt rd p (o j)) =
      keccak256 (cellsBytes cells) := by
  unfold claimListDigest claimListPreimage
  exact congrArg keccak256 (claims_digest Sig.sphincsClaimOf (claimBytes sphincsClaimValues)
    (fun a b c d e f hb hd => claimBytes_sphincsClaimOf a b c d e f hb hd) h)

theorem xmss_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold rd p id n cells) :
    claimListDigest xmssClaimValues ((List.range n).map (xmssAt rd p)) =
      keccak256 (cellsBytes cells) :=
  xmss_digest h

theorem sphincs_digest_id {p : E} {n : ℕ} {cells : List E} (h : SlotsHold rd p id n cells) :
    claimListDigest sphincsClaimValues ((List.range n).map (sphincsAt rd p)) =
      keccak256 (cellsBytes cells) :=
  sphincs_digest h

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
    (hx : digestBytes (claimListDigest xmssClaimValues s.claims.xmss) =
      cellsBytes [x0, x1])
    (hs : digestBytes (claimListDigest sphincsClaimValues s.claims.sphincs) =
      cellsBytes [y0, y1])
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

/-- **The decoded statement's digest** is the one `statement_digest` computes. -/
theorem own_digest (MF : MainFacts C rd σ) :
    [σ (.n (val% «main» "own_0")), σ (.n (val% «main» "own_1"))] = digestCells (statementDigest (decIv σ) (decStmt σ rd)) := by
  obtain ⟨cells, hlen, hreads, hrets⟩ := statement_digest_sound rd _ _ MF.stmt
  obtain ⟨cx, hlx, hrx, hdx⟩ := MF.xlist
  obtain ⟨cs, hls, hrs, hds⟩ := MF.slist
  have hx := xmss_digest_id (slotsHold_of_readsAt hrx hlx
    (tailsCanon_of_readsAt hrx hlx (MF.xtails MF.bytes)))
  have hs := sphincs_digest_id (slotsHold_of_readsAt hrs hls
    (tailsCanon_of_readsAt hrs hls (MF.stails MF.bytes)))
  obtain ⟨p0, p1⟩ := pick_cells MF
  have eX : (decStmt σ rd).claims.xmss = (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eS : (decStmt σ rd).claims.sphincs =
      (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eD : (decStmt σ rd).claims.daDigest = daDigestAt rd σ (lg σ (val% «main» "da_pick")) := by
    unfold decStmt; simp only [gLog_lg]
  have hdef : (decStmt σ rd).deferredClaim.toWords = cells := by
    unfold decStmt; simp only; rw [readCells_of_readsAt hreads hlen]; exact deferOfCells_cells hlen
  have hxd : digestBytes (claimListDigest xmssClaimValues (decStmt σ rd).claims.xmss) =
      cellsBytes [σ (.n (val% «main» "xd_0")), σ (.n (val% «main» "xd_1"))] := by
    rw [eX, hx]; exact digestBytes_of_cells hdx
  have hsd : digestBytes (claimListDigest sphincsClaimValues (decStmt σ rd).claims.sphincs) =
      cellsBytes [σ (.n (val% «main» "sd_0")), σ (.n (val% «main» "sd_1"))] := by
    rw [eS, hs]; exact digestBytes_of_cells hds
  have hda : digestBytes (decStmt σ rd).claims.daDigest = cellsBytes [σ (.n (val% «main» "own_0~2")), σ (.n (val% «main» "own_0~3"))] := by
    rw [eD]; exact (daDigestAt_of_loads p0 p1).2
  rw [hrets, statementDigest_parts (digestBytes_decIv σ) hxd hsd hda hdef]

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
  have hT := MF.total.2
  have hx := xmss_digest (o := (K c).ox) (n := (K c).ex) (p := σ (.n (val% «main» "lx_table")))
    ⟨k.xlen, fun j hj i hi => (k.xrec j hj).2.2 i hi, tailsCanon_of_slots
      (fun j hj i hi => (k.xrec j hj).2.2 i hi) fun j hj => lx_tails MF (by
        obtain ⟨L, hL, he, hlt⟩ := (k.xrec j hj).1
        rw [MF.lxs] at he
        have := gen_pow_inj' (by omega) (by omega) he
        omega)⟩
  have hs := sphincs_digest (o := (K c).os) (n := (K c).es) (p := σ (.n (val% «main» "lean_sphincs_table")))
    ⟨k.slen, fun j hj i hi => (k.srec j hj).2.2 i hi, tailsCanon_of_slots
      (fun j hj i hi => (k.srec j hj).2.2 i hi) fun j hj => ls_tails MF (by
        obtain ⟨L, hL, he, hlt⟩ := (k.srec j hj).1
        rw [MF.lss] at he
        have := gen_pow_inj' (by omega) (by omega) he
        omega)⟩
  have hxd : digestBytes (claimListDigest xmssClaimValues
      ((List.range (K c).ex).map fun j => xmssAt rd (σ (.n (val% «main» "lx_table"))) ((K c).ox j))) =
      cellsBytes [(K c).cx0, (K c).cx1] := by
    rw [hx]; exact digestBytes_of_cells k.xdig
  have hsd : digestBytes (claimListDigest sphincsClaimValues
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
(`sphincs_raw_verify`). A declared claim's slot has its writer `m` (`Writers.onto`); in the
leanXMSS region the writer is a raw leanXMSS signature (`m < RX`, the `m`-th raw signature, at
that slot) or a child's claim (the child `kid m`, whose rebuilt list holds the slot's claim at
entry `m - a (kid m)`, `kidStmt_eq`). Every holder's claim is its slot's and the declared claims'
slots are distinct, so the declared claims are a sub-multiset of the holders'
(`map_range_subperm`): `xmss_covered`; likewise for leanSPHINCS.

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

/-- Claims at slots: `slotCells` of six loads. -/
theorem slot_claimAt {p : E} {k : ℕ} {a b c d e f : E}
    (h : Sig.ClaimAt rd (p * gen ^ (6 * k)) a b c d e f) : slotCells rd p k = [a, b, c, d, e, f] := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact slotCells_of_loads (rd := rd) (p := p) (o := k) (v := fun i => [a, b, c, d, e, f].getD i 0)
    (fun i hi => by
      rw [← loadHolds_mul_gen_pow]
      interval_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5)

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

variable {bytecode : List K} {wX : List E → LeanXmss.SignatureFields}
    {wS : E → Sphincs.SignatureFields}
  {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof}
  {wA : List E → BatchingHints}

/-- **Every raw leanXMSS signature verifies its claim.** -/
theorem xmss_raw_verify (hm : MemOk rd) (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wD wV wA).xmssSignatures,
      LeanXmss.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have hRT := raw_le_total hW
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ :=
    List.mem_map.mp (show raw ∈ (List.range (nRawX σ)).map (rawXmss rd σ wX) from hraw)
  rw [List.mem_range, nRawX_eq] at hj
  obtain ⟨s, hbl, hl, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj).1) _ _ _ _ rfl
  have hsLXS := belowLog_lt (by omega) MF.lxs hbl
  have hsj : s = slOf σ Kr rx rs j :=
    hW.uniq_raw (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hl
  have hslot : slotOf rd σ 0 (lxSlots σ) j = s := by
    rw [slotOf_lx MF hW (by omega) (by rw [← hsj]; exact hsLXS), hsj]
  obtain ⟨a, b, c, d, e, f, hat, -, -, hv⟩ := hout (lx_tails MF (by omega))
  simp only [rawXmss, hslot]
  unfold xmssAt
  rw [slot_claimAt hat]
  exact hv

/-- **Every raw leanSPHINCS signature verifies its claim.** -/
theorem sphincs_raw_verify (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wD wV wA).sphincsSignatures,
      Sphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have hRT := raw_le_total hW
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ :=
    List.mem_map.mp (show raw ∈ (List.range (nRawS σ)).map (rawSphincs rd σ wS) from hraw)
  rw [List.mem_range, nRawS_eq] at hj
  obtain ⟨s, hbl, hl, hcall⟩ := MF.raws j hj
  have hsLSS := belowLog_lt (by omega) MF.lss hbl
  rw [MF.lxs, (MF.counts 2 (by simp)).1, ← pow_add, ← pow_add, loadHolds_mul_gen_pow,
    Nat.add_zero] at hl
  have hsj := hW.uniq_raw (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hl
  have hslot : slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j) = s := by
    rw [nRawX_eq, slotOf_ls MF hW (by omega) (by omega) (by omega)]
    omega
  obtain ⟨a, b, c, d, e, f, hat, -, -, hv⟩ := cw.sphincs _ hcall MF.bytes (ls_tails MF (by omega))
  simp only [rawSphincs, hslot]
  unfold sphincsAt
  rw [slot_claimAt hat]
  exact hv

include hK

/-- **Every declared leanXMSS claim, with its multiplicity, is a raw signature's or in a child's
list.** -/
theorem xmss_covered :
    (decStmt σ rd).claims.xmss.Subperm ((decWit σ rd wX wS wD wV wA).xmssSignatures.map (·.1) ++
      ((decWit σ rd wX wS wD wV wA).children.map (·.statement.claims.xmss)).flatten) := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have eD : (decStmt σ rd).claims.xmss = (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eR : (decWit σ rd wX wS wD wV wA).xmssSignatures = (List.range (nRawX σ)).map (rawXmss rd σ wX) := rfl
  have eC : (decWit σ rd wX wS wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawX σ)).map (rawXmss rd σ wX)).map (·.1) =
      ((List.range (lg σ 2)).map (slotOf rd σ 0 (lxSlots σ))).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    rw [List.map_map, List.map_map, nRawX_eq]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, rawXmss]
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.xmss)).flatten =
      (((List.range (lg σ 6)).map fun c => (List.range (Kr c).ex).map (Kr c).ox).flatten).map
        (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement,
      kidStmt_eq MF hK hW (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [eD, eR, eC, e1, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  -- declared slot `k`'s writer: a raw signature, or a child's claim
  obtain ⟨m, hm, hsm⟩ := hW.onto k (by omega)
  have hr0 : (segsOf σ Kr).region m = 0 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).1.mp (by omega)
  obtain ⟨rr0, rr1⟩ := region_raw (segsOf σ Kr) m
  simp only [segsOf_RX, segsOf_RS] at rr0 rr1
  by_cases hraw : m < lg σ 2
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hraw, ?_⟩)
    rw [slotOf_lx MF hW (m := m) (by omega) (by omega), hsm]
  · have h0 : (segsOf σ Kr).a 0 ≤ m := by
      rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]
      by_contra hlt
      rw [rr1 (by omega) (by omega)] at hr0
      omega
    obtain ⟨hc, h1, h2⟩ := mark_kid hW h0 hm
    set c := (segsOf σ Kr).kid m
    have hj := (region_kid' (by rw [segsOf_NC]; exact hc) h1 h2).1.mp hr0
    rw [segsOf_ex] at hj
    refine List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨m - (segsOf σ Kr).a c, List.mem_range.mpr (by omega), ?_⟩⟩)
    rw [← slOf_x (rx := rx) (rs := rs) hc (by omega), Nat.add_sub_cancel' h1, hsm]

/-- **Every declared leanSPHINCS claim, with its multiplicity, is a raw signature's or in a child's
list.** -/
theorem sphincs_covered :
    (decStmt σ rd).claims.sphincs.Subperm ((decWit σ rd wX wS wD wV wA).sphincsSignatures.map (·.1) ++
      ((decWit σ rd wX wS wD wV wA).children.map (·.statement.claims.sphincs)).flatten) := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have eD : (decStmt σ rd).claims.sphincs = (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eR : (decWit σ rd wX wS wD wV wA).sphincsSignatures = (List.range (nRawS σ)).map (rawSphincs rd σ wS) := rfl
  have eC : (decWit σ rd wX wS wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawS σ)).map (rawSphincs rd σ wS)).map (·.1) =
      ((List.range (lg σ 5)).map (fun j => slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j))).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    rw [List.map_map, List.map_map, nRawS_eq]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, rawSphincs]
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.sphincs)).flatten =
      (((List.range (lg σ 6)).map fun c => (List.range (Kr c).es).map (Kr c).os).flatten).map
        (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement,
      kidStmt_eq MF hK hW (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [eD, eR, eC, e1, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  obtain ⟨m, hm, hsm⟩ := hW.onto (LXS σ + k) (by omega)
  have hr1 : (segsOf σ Kr).region m = 1 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).2.mp (by omega)
  obtain ⟨rr0, rr1⟩ := region_raw (segsOf σ Kr) m
  simp only [segsOf_RX, segsOf_RS] at rr0 rr1
  have hRX : lg σ 2 ≤ m := by by_contra h; rw [rr0 (by omega)] at hr1; omega
  by_cases hraw : m < lg σ 2 + lg σ 5
  · refine List.mem_append_left _
      (List.mem_map.mpr ⟨m - lg σ 2, List.mem_range.mpr (by omega), ?_⟩)
    rw [nRawX_eq, Nat.add_sub_cancel' hRX, slotOf_ls MF hW (m := m) hraw (by omega) (by omega),
      hsm, Nat.add_sub_cancel_left]
  · have h0 : (segsOf σ Kr).a 0 ≤ m := by
      rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]; omega
    obtain ⟨hc, h1, h2⟩ := mark_kid hW h0 hm
    set c := (segsOf σ Kr).kid m
    have hj := (region_kid' (by rw [segsOf_NC]; exact hc) h1 h2).2.mp hr1
    rw [segsOf_ex, segsOf_es] at hj
    refine List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨m - (segsOf σ Kr).a c - (Kr c).ex, List.mem_range.mpr (by omega), ?_⟩⟩)
    have := slOf_s (σ := σ) (K := Kr) (rx := rx) (rs := rs) hc
      (j := m - (segsOf σ Kr).a c - (Kr c).ex) (by omega)
    rw [show (segsOf σ Kr).a c + (Kr c).ex + (m - (segsOf σ Kr).a c - (Kr c).ex) = m by omega,
      hsm] at this
    omega

/-- **The decoded witness holds the decoded signature claims** (`SignatureClaimsHeld`). -/
theorem signatures_held (hm : MemOk rd) (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
    SignatureClaimsHeld (decStmt σ rd) (decWit σ rd wX wS wD wV wA) :=
  ⟨xmss_raw_verify MF hW hm cw, sphincs_raw_verify MF hW cw, xmss_covered MF hK hW,
    sphincs_covered MF hK hW⟩

omit hK hW in
/-- **The DA digest**: with the direct DA check, the digest of the claim it returns, which the
decoded matrix opens; without it, zeros or a child's. -/
theorem da_rel {bytecode : List K} {wX : List E → LeanXmss.SignatureFields}
    {wS : E → Sphincs.SignatureFields}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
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
        some (dvClaim σ, wD [σ (.n (val% «main» "byte_bits"))] [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))]) := by
      unfold decWit; simp only [nDirect_eq, hd, ↓reduceIte]
    refine ⟨fun c m h => ?_, fun h => (by rw [hdec] at h; cases h)⟩
    rw [hdec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hcall, l0, l1⟩ := MF.da hd
    rw [hown, loadHolds_gen_pow_iff, Nat.add_zero] at l0
    rw [hown, loadHolds_gen_pow_iff] at l1
    have hcw : Da.CountWords rd (σ (.n (val% «main» "byte_bits"))) := fun v hv =>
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
    rw [show [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z")), 0] =
      [(digestHalves root).1, (digestHalves root).2] ++ [z, 0] by rw [r0, r1, r2]; rfl,
      cellsBytes, List.flatMap_append, ← cellsBytes, ← digestBytes_eq_cells]
    have e0 : cellBytes (0 : E) = List.replicate 16 0 := by decide +kernel
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e0, List.append_assoc]
    rfl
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
