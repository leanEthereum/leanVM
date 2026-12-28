/-
  LeanVM.Guest.B1.Main.Interface

  The interface of B1 for `main` and `aggregate_claims`: what the batching of the children
  computes, what `main` asks of its callees, the decoders of the IV, the statement and the
  witness, and the statement that `main`'s run establishes `NodeRelation` of what they decode.
-/

module

public import LeanVM.Protocol.KeccakHash
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.CoreData
public import Security.GuestSoundness
public import LeanVM.Guest.ClaimCells
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.B1.VerifySub.Interface
public import LeanVM.Guest.B1.LeanPcs.Interface
public import LeanVM.Guest.B1.Main.ClaimParse
import LeanVM.Guest.B1.Common.Find
import LeanVM.Semantics.Lemmas
import LeanVM.Core.Value.Bits

/-!
# `main` and `aggregate_claims`: meanings

**`aggregate_claims`**: from the batching iv (`AGG_SEED_*`), the duplex sponge
absorbs the children's count and every child's words, squeezes the challenge `λ`, and one
sumcheck (`batch_sumcheck`) reduces the children's claims on the bytecode to the claim written at
`defer_stmt`: `batch` of the children whose words the memory holds (`ChildWordsAt`) returns that
claim, for the hints `bc_sumcheck_msgs` and `bc_star_hint` (`Aggregate.lean`'s
`MeaningAggregateClaimsW`).

**`main`**. Its callees with a witness, each through a witness function of the call's words
(`CalleesWC`, `LoopsC.lean`): the cells and the signature of a raw leanXMSS check (`main_loop3`)
or leanSPHINCS check (`main_loop4`) (`RawXOut`, `RawSOut`, `Decoders.lean`), the claims and
opening proofs `wP args` of the raw leanPCS statement (`verify_lean_pcs_statement`,
`LeanPcs.LeanPcsStatementOut`), the claim hashes `wM args` of the merge's two statements
(`merge_lean_pcs_statements`, `LeanPcs.MergeOut`), a matrix
`wD args rets` (`da_verify`, `Da.MatrixWitness.Opens`), a child's proof `wV args` (`verify_sub`:
`verifyDeferred` of the child's public input under the IV, its fresh claim at the call's pointer,
`VerifySubOut`), and the batching's hints `wA args` (`aggregate_claims`). The function's other
callees are the deterministic functions whose `…_Spec`s are stated in `Digest/Interface`,
`Digest/ClaimSpecs`, `Da/Interface`, `Bits/Meaning` (B1-a's `exponent_tables`) and here.

**The decoders** read `main`'s valuation and the memory:
* `decIv σ`: the IV `fiat_shamir_iv`;
* `decStmt σ rd`: the claims of the declared prefixes of the leanXMSS and leanSPHINCS tables, a
  slot's five cells (`claimAt`) read as a key and a message (`xmssAt`, `sphincsAt`), the statements
  of the declared prefix of the leanPCS table, a slot's five cells read as their first `40` bytes (`leanPcsAt`),
  the DA digest at the slot `da_pick` of `da_digests`, the deferred claim at `defer_stmt`;
* the children (child `c`'s statement read off the claim tables' marks: its three lists are the slots
  whose marks lie in its segment from its base `written[c]`, each list in its own table, by slot
  for a gap-walked list, else by mark, `kidStmt`; its fresh claim at `child_fresh · g^(24c)`; its
  proof `wV` at its `verify_sub` call's words, `decKid`); the witness, `decWit` (`Decoders.lean`), the merge's
  hashes `wM` at its call's words (`mergeArgs`: the slot holding its mark, `mergeSlot`).

**The statement** (`SoundVX.lean`'s `main_sound_C`): on a memory image, given the callees' contracts, a
run of `main`'s body whose public input cells hold the digest `D` gives `statementDigest (decIv σ)
(decStmt σ rd) = D` and `NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWit …)`. The decoded witness's raw leanPCS
claims are also at most `maxRawLeanPcsClaims` (`main_rawLeanPcsCapped_C`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## Reading the memory -/

/-- The index of `a` among the powers `g^i`, `i < 2^κ`, by a search: the first `i` with `a = g^i`
(`addressIndex?` on at most `2^63` words, `indexSearch_eq`), decided by evaluation. -/
def indexSearch (κ : ℕ) (a : K) : Option (Fin (2 ^ κ)) :=
  (List.finRange (2 ^ κ)).find? fun i ↦ decide (a = Parameters.addressOfIndex i)

theorem indexSearch_eq {κ : ℕ} (hκ : κ < 64) (a : K) : indexSearch κ a = addressIndex? κ a := by
  rcases h : indexSearch κ a with _ | i
  · unfold indexSearch at h
    exact (gLog?_eq_none_iff.mpr fun i hi ↦ by
      simpa [hi] using List.find?_eq_none.mp h i (List.mem_finRange i)).symm
  · unfold indexSearch at h
    have hi := List.find?_some h
    exact ((gLog?_spec hκ).mpr (of_decide_eq_true hi)).symm

/-- The exponent `i < 2^34` with `g^i` the word's low limb, `0` if there is none. Only the low limb
is read: a word whose `y` limb is nonzero gets the exponent of its low limb. -/
@[irreducible] noncomputable def gLog (x : E) : ℕ := ((indexSearch 34 (x.limb 0)).map Fin.val).getD 0

/-- On at most `2^63` words, the search is `addressIndex?`. -/
theorem gLog_gen_pow {e : ℕ} (he : e < 2 ^ 34) : gLog (gen ^ e) = e := by
  unfold gLog
  rw [indexSearch_eq (by decide), Value.gen_pow_eq_ofK, limb_ofK]
  simp only [Fin.isValue, Fin.val_zero, ↓reduceIte]
  rw [(gLog?_spec (κ := 34) (by decide) (i := ⟨e, he⟩)).mpr rfl]
  rfl

/-- The digest of two cells, their limbs its four words (`digestFromHalves`). -/
def digestOfCells (a b : E) : Digest256 :=
  #v[(a.limb 0).lane, (a.limb 1).lane, (b.limb 0).lane, (b.limb 1).lane]

/-- The word at `p · g^k`, or `0`. -/
noncomputable def cellAt (rd : Reader) (p : E) (k : ℕ) : E :=
  (rd (p.limb 0 * Parameters.addressOfIndex k)).getD 0

/-- The `n` words from `p`. -/
noncomputable def readCells (rd : Reader) (p : E) (n : ℕ) : List E := (List.range n).map (cellAt rd p)

/-- `BYTECODE_VARS`. -/
abbrev bytecodeVars : ℕ := guest_const% BYTECODE_VARS

/-- A deferred claim of its `24` cells: the point, then the value. -/
def deferOfCells (cs : List E) : BytecodeClaim := ⟨cs.take bytecodeVars, cs.getD bytecodeVars 0⟩

/-- A proof's claim on the bytecode of its `24` cells (`defer_out`). -/
def fixedOfCells (cs : List E) : BytecodeClaim := ⟨cs.take bytecodeVars, cs.getD bytecodeVars 0⟩

/-! ## `aggregate_claims` -/

/-- **Child `c`'s words in memory**: its public input's two cells at `child_pi · g^(2c)`, its
proof's claim at `child_fresh · g^(24c)`, its statement's deferred claim at
`child_carried · g^(24c)`, both claims at `23` coordinates. -/
def ChildWordsAt (rd : Reader) (cpi cfresh ccarried : E) (c : ℕ) (cc : ChildClaims) : Prop :=
  cc.freshClaim.bytecodePoint.length = bytecodeVars ∧ cc.carriedClaim.bytecodePoint.length = bytecodeVars ∧
    LoadHolds rd cpi (2 * c) (digestHalves cc.publicInput).1 ∧
    LoadHolds rd cpi (2 * c + 1) (digestHalves cc.publicInput).2 ∧
    ReadsAt rd (cfresh * gen ^ (24 * c)) (BytecodeClaim.toWords cc.freshClaim) ∧
    ReadsAt rd (ccarried * gen ^ (24 * c)) cc.carriedClaim.toWords

/-! ## What `main` asks of its callees with a witness -/

/-- **What a `verify_sub` call establishes for the proof `π`** (B1-d's `verify_sub`): its first four cells hold
a public input and an IV, its sixth argument the child proof's claim on the bytecode (`23` coordinates, then the
value), and the deferring verifier accepts `π` for the public input under the iv. -/
def VerifySubOut (bytecode : List K) (rd : Reader) (args : List E) (π : Proof) : Prop :=
  ∃ pi0 pi1 s0 s1 gsq out, args = [pi0, pi1, s0, s1, gsq, out] ∧
    ∃ (iv pi : Digest256) (fresh : BytecodeClaim), (s0, s1) = digestHalves iv ∧
      (pi0, pi1) = digestHalves pi ∧ fresh.bytecodePoint.length = bytecodeVars ∧
      ReadsAt rd out (BytecodeClaim.toWords fresh) ∧ verifyDeferred bytecode iv pi fresh π = true

/-- **`verify_sub`'s statement, its proof named by `piOf`**: on a memory image of at most `2^32`
words, under a call relation
that unfolds at `V` and lies below `coreProgram.Rel`, a run of its body whose arguments hold the
exponent tables returns nothing, and its proof `piOf rd σ V` is accepted for the public input and
the IV of its arguments. -/
def SubSoundW (bytecode : List K) (piOf : Reader → Val → FrameMap → Proof) : Prop :=
  bytecode.length = 2 ^ bytecodeVars → ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader),
    rd = L.read →
    ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V → CallRel.Le C (coreProgram.Rel rd) →
      ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C rd σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets) →
        VerifySub.VerifySubPre rd ((fn% «verify_sub»).params.map σ) →
          rets = [] ∧ VerifySubOut bytecode rd ((fn% «verify_sub»).params.map σ) (piOf rd σ V)

/-! ## The decoders

`main`'s values, by name (`val% «main»`): the counts, each `g^count`: `meta[0]` to `meta[8]` (`n_lx`, `n_xdup`,
`n_raw_x`, `n_ls`, `n_sdup`, `n_raw_s`, `n_pc`, `n_pdup`, `n_raw_p`), `n_merge`, `n_children` and `n_direct_da`; the
region sizes `lx_slots_g`, `lean_sphincs_slots_g`, `pc_slots_g`; `fiat_shamir_iv[0]`, `fiat_shamir_iv[1]`; the exponent
table `g_squares`; the pointers `lx_table`, `lean_sphincs_table`, `pc_table`, `da_digests`, `child_pi`, `child_fresh`,
`child_carried`, `written`, `defer_stmt`; the direct DA check's words `root_0`, `root_1`, `z`; `da_pick`. -/

/-- `SLOT_CELLS`: a claim table's cells a slot, a claim's five, then its coverage mark. -/
abbrev slotLen : ℕ := guest_const% SLOT_CELLS

/-- The five claim cells of slot `s` of the table at `p`, from `p · g^(SLOT_CELLS s)`. -/
noncomputable def claimAt (rd : Reader) (p : E) (s : ℕ) : Claim :=
  Vector.ofFn fun i ↦ cellAt rd p (slotLen * s + i)

/-- The leanXMSS claim of slot `s` of the table at `p`: its five cells read as a key and a
message. -/
noncomputable def xmssAt (rd : Reader) (p : E) (s : ℕ) : LeanXmssClaim :=
  LeanXmssClaim.ofClaim (claimAt rd p s)

/-- The leanSPHINCS claim of slot `s` of the table at `p`. -/
noncomputable def sphincsAt (rd : Reader) (p : E) (s : ℕ) : LeanSphincsClaim :=
  LeanSphincsClaim.ofClaim (claimAt rd p s)

/-- The leanPCS statement of slot `s` of the table at `p`: its five cells read as their first `40`
bytes (`leanPcsStatementOfCells`). -/
noncomputable def leanPcsAt (rd : Reader) (p : E) (s : ℕ) : LeanPcs.Statement :=
  leanPcsStatementOfCells (claimAt rd p s).toList

/-- **The statement of slot `s` of the table at `p`**, when its first three cells are those a raw
check writes for the statement `st` (`LeanPcs.leanPcsWritten`): `st`. -/
theorem leanPcsAt_of_readsAt {rd : Reader} {p : E} {s : ℕ} {st : LeanPcs.Statement}
    (h : ReadsAt rd (p * gen ^ (slotLen * s)) (LeanPcs.leanPcsWritten st)) :
    leanPcsAt rd p s = st := by
  have hl : (LeanPcs.leanPcsWritten st).length = 3 := by
    rw [LeanPcs.leanPcsWritten_eq]
    simp [LeanVM.Guest.Prover.cellsOfBytes]
  have e : (claimAt rd p s).toList =
      LeanPcs.leanPcsWritten st ++ [cellAt rd p (slotLen * s + 3), cellAt rd p (slotLen * s + 4)] := by
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 ↦ ?_
    have h5 : i < 5 := by simpa using h1
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · have hi : i < (LeanPcs.leanPcsWritten st).length := by omega
      have hld := (loadHolds_mul_gen_pow rd p _ i _).mp (h i hi)
      rw [List.getElem_append_left hi]
      simp only [claimAt, Vector.getElem_toList, Vector.getElem_ofFn, cellAt]
      rw [hld.2, Option.getD_some]
    · rw [List.getElem_append_right (by omega)]
      simp only [claimAt, Vector.getElem_toList, Vector.getElem_ofFn, hl]
      obtain rfl | rfl : i = 3 ∨ i = 4 := by omega
      · rfl
      · rfl
  rw [leanPcsAt, e, LeanPcs.leanPcsWritten_eq, leanPcsStatementOfCells_written]

/-- **The statement in the slot a raw leanPCS check wrote** is the statement of its claims. -/
theorem leanPcsAt_of_out {rd : Reader} {p : E} {s : ℕ} {w : List OpenedLeanPcsClaim}
    (h : LeanPcs.LeanPcsStatementOut rd (p * gen ^ (slotLen * s)) w) :
    LeanPcs.statement (w.map (·.1)) = some (leanPcsAt rd p s) ∧
      ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true := by
  obtain ⟨st, hst, hr, hv, -⟩ := h
  rw [leanPcsAt_of_readsAt hr]
  exact ⟨hst, hv⟩

/-- **The three claim tables as one line**: place `p` of the line, the leanXMSS table's `X` places
first, then the leanSPHINCS table's `Y`, then the leanPCS table's, as a table and a place in it. -/
def lineAt (lxt lst lpt : E) (X Y p : ℕ) : E × ℕ :=
  if p < X then (lxt, p) else if p < X + Y then (lst, p - X) else (lpt, p - (X + Y))

theorem lineAt_x {lxt lst lpt : E} {X Y p : ℕ} (h : p < X) : lineAt lxt lst lpt X Y p = (lxt, p) := by
  unfold lineAt; rw [ite_pos' h]

theorem lineAt_s {lxt lst lpt : E} {X Y p : ℕ} (h : p < Y) : lineAt lxt lst lpt X Y (X + p) = (lst, p) := by
  unfold lineAt; rw [ite_neg' (by omega), ite_pos' (by omega), Nat.add_sub_cancel_left]

theorem lineAt_p {lxt lst lpt : E} {X Y p : ℕ} : lineAt lxt lst lpt X Y (X + Y + p) = (lpt, p) := by
  unfold lineAt; rw [ite_neg' (by omega), ite_neg' (by omega), Nat.add_sub_cancel_left]

/-- The mark cell of slot `s` of the tables' line (`lineAt`), the leanXMSS region's `lx` slots, then
the leanSPHINCS region's `ls`, then the leanPCS region's: the last cell of its slot in its table. -/
noncomputable def markCell (rd : Reader) (lxt lst lpt : E) (lx ls s : ℕ) : E :=
  cellAt rd (lineAt lxt lst lpt lx ls s).1 (slotLen * (lineAt lxt lst lpt lx ls s).2 + 5)

/-- The running count `written[c]`, as a log. -/
noncomputable def countOf (rd : Reader) (σ : Val) (c : ℕ) : ℕ := gLog (cellAt rd (σ (.n (val% «main» "written"))) c)

/-- The number of children. -/
noncomputable def nKids (σ : Val) : ℕ := gLog (σ (.n (val% «main» "n_children")))

/-- The region sizes, as logs: leanXMSS slots, leanSPHINCS slots, leanPCS slots. -/
noncomputable def lxSlots (σ : Val) : ℕ := gLog (σ (.n (val% «main» "lx_slots_g")))
noncomputable def lsSlots (σ : Val) : ℕ := gLog (σ (.n (val% «main» "lean_sphincs_slots_g")))
noncomputable def pcSlots (σ : Val) : ℕ := gLog (σ (.n (val% «main» "pc_slots_g")))

/-- The mark in slot `s`, as a log (`gLog` reads its low limb: a mark is `MARK = 1 + y²` times a power of `g`). -/
noncomputable def markOf (rd : Reader) (σ : Val) (s : ℕ) : ℕ :=
  gLog (markCell rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
    (σ (.n (val% «main» "pc_table"))) (lxSlots σ) (lsSlots σ) s)

/-- The slot of the region `[lo, lo + len)` holding the mark `e` (relative to `lo`). -/
noncomputable def slotOf (rd : Reader) (σ : Val) (lo len e : ℕ) : ℕ :=
  ((List.range len).find? fun s => decide (markOf rd σ (lo + s) = e)).getD 0

/-- The number of slots of the region `[lo, lo + len)` whose marks lie in `[a, b)`. -/
noncomputable def segCount (rd : Reader) (σ : Val) (lo len a b : ℕ) : ℕ :=
  ((List.range len).filter fun s => decide (a ≤ markOf rd σ (lo + s) ∧ markOf rd σ (lo + s) < b)).length

/-- The DA digest of slot `k` of `da_digests`: its two cells at `g^(2k)` (child `c`'s at `k = c`,
the node's own at `k = n_children`). -/
noncomputable def daDigestAt (rd : Reader) (σ : Val) (k : ℕ) : Digest256 :=
  digestOfCells (cellAt rd (σ (.n (val% «main» "da_digests"))) (2 * k)) (cellAt rd (σ (.n (val% «main» "da_digests"))) (2 * k + 1))

/-- **A child's list's slots** in the region `[lo, lo + len)` of the slots, its marks in
`[a, b)`: when as many of the region's slots hold the list's first mark `a` as hold a mark of
`[a, b)` (a gap-walked list, `child_claim_list_mono`, marks every claim with `a`; or a list of at
most one claim), the slots in slot order (the gap walk's slots strictly increase); else the slot
of each mark `a + j` in turn (`child_claim_list_any` marks claim `j` with `a + j`). -/
noncomputable def kidSlots (rd : Reader) (σ : Val) (lo len a b : ℕ) : List ℕ :=
  if segCount rd σ lo len a (a + 1) = segCount rd σ lo len a b then
    (List.range len).filter fun s => decide (a ≤ markOf rd σ (lo + s) ∧ markOf rd σ (lo + s) < b)
  else (List.range (segCount rd σ lo len a b)).map fun j => slotOf rd σ lo len (a + j)

/-- **Child `c`'s statement**, read off the claim tables' marks: of the marks in its segment
`[written[c], written[c + 1])`, the leanXMSS region's list, then the leanSPHINCS region's from
the mark after the leanXMSS ones, then the leanPCS region's from the mark after the leanSPHINCS
ones (`kidSlots`), each the claim or the statement of its slot; its DA digest at
`da_digests · g^(2c)`; its deferred claim at `child_carried · g^(24c)`. -/
noncomputable def kidStmt (rd : Reader) (σ : Val) (c : ℕ) : NodeStatement :=
  let a := countOf rd σ c
  let b := countOf rd σ (c + 1)
  let nx := segCount rd σ 0 (lxSlots σ) a b
  let ns := segCount rd σ (lxSlots σ) (lsSlots σ) (a + nx) b
  ⟨⟨(kidSlots rd σ 0 (lxSlots σ) a b).map (xmssAt rd (σ (.n (val% «main» "lx_table")))),
    (kidSlots rd σ (lxSlots σ) (lsSlots σ) (a + nx) b).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))),
    (kidSlots rd σ (lxSlots σ + lsSlots σ) (pcSlots σ) (a + nx + ns) b).map
      (leanPcsAt rd (σ (.n (val% «main» "pc_table")))),
    daDigestAt rd σ c⟩,
   deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)⟩

/-- **Slot `s` of the leanPCS table at `p` holds nothing past a statement's `40` bytes**: the
second lane of its third cell is zero, and so are its fourth and fifth cells, the `40` zero bytes
of the `80` its list hashes. -/
def LeanPcsPadAt (rd : Reader) (p : E) (s : ℕ) : Prop :=
  (cellAt rd p (slotLen * s + 2)).limb 1 = 0 ∧ cellAt rd p (slotLen * s + 3) = 0 ∧
    cellAt rd p (slotLen * s + 4) = 0

/-- **Every slot of the leanPCS table holds nothing past a statement's `40` bytes.** A list's hash absorbs a slot's `80`
bytes and a slot is read as its first `40` (`leanPcsAt`), so the two agree only on zero padding, which `main_loop6`
checks (`Holders.lean`'s `leanPcsPadZero`). -/
def LeanPcsPadZero (rd : Reader) (σ : Val) : Prop :=
  ∀ s < pcSlots σ, LeanPcsPadAt rd (σ (.n (val% «main» "pc_table"))) s

/-- The words of child `c`'s `verify_sub` call. -/
noncomputable def subArgs (rd : Reader) (σ : Val) (c : ℕ) : List E :=
  [cellAt rd (σ (.n (val% «main» "child_pi"))) (2 * c), cellAt rd (σ (.n (val% «main» "child_pi"))) (2 * c + 1), σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")),
    σ (.n (val% «main» "g_squares")), σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)]

/-- **Child `c`**: its statement (`kidStmt`), its fresh claim at `child_fresh · g^(24c)`, its
proof `wV` at its `verify_sub` call's words. -/
noncomputable def decKid (rd : Reader) (σ : Val) (wV : List E → Proof) (c : ℕ) : Child :=
  ⟨kidStmt rd σ c, fixedOfCells (readCells rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)) 24),
    wV (subArgs rd σ c)⟩

/-- **The iv**: the cells `fiat_shamir_iv`. -/
def decIv (σ : Val) : Digest256 := digestOfCells (σ (.n (val% «main» "fiat_shamir_iv[0]"))) (σ (.n (val% «main» "fiat_shamir_iv[1]")))

/-- **The statement**: the declared claims at the leanXMSS and leanSPHINCS tables, the declared
statements at the leanPCS table, the DA digest at the slot `da_pick` of `da_digests`, the deferred
claim at `defer_stmt`. -/
noncomputable def decStmt (σ : Val) (rd : Reader) : NodeStatement :=
  ⟨⟨(List.range (gLog (σ (.n (val% «main» "meta[0]"))))).map (xmssAt rd (σ (.n (val% «main» "lx_table")))),
    (List.range (gLog (σ (.n (val% «main» "meta[3]"))))).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))),
    (List.range (gLog (σ (.n (val% «main» "meta[6]"))))).map (leanPcsAt rd (σ (.n (val% «main» "pc_table")))),
    daDigestAt rd σ (gLog (σ (.n (val% «main» "da_pick"))))⟩,
   deferOfCells (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24)⟩

/-- The number of raw leanXMSS signatures, raw leanSPHINCS signatures, raw leanPCS statements
(`0` or `1`), merges (`0` or `1`), direct DA checks. -/
noncomputable def nRawX (σ : Val) : ℕ := gLog (σ (.n (val% «main» "meta[2]")))
noncomputable def nRawS (σ : Val) : ℕ := gLog (σ (.n (val% «main» "meta[5]")))
noncomputable def nRawP (σ : Val) : ℕ := gLog (σ (.n (val% «main» "meta[8]")))
noncomputable def nMerge (σ : Val) : ℕ := gLog (σ (.n (val% «main» "n_merge")))
noncomputable def nDirect (σ : Val) : ℕ := gLog (σ (.n (val% «main» "n_direct_da")))

/-- The DA claim `da_verify` returns: its root and its challenge. -/
noncomputable def dvClaim (σ : Val) : DaClaim :=
  ⟨digestOfCells (σ (.n (val% «main» "root_0"))) (σ (.n (val% «main» "root_1"))), σ (.n (val% «main» "z"))⟩

/-- **The slot of the raw leanPCS statement `j`**: the slot of the leanPCS region holding its mark
`n_raw_x + n_raw_s + j`, relative to the region (`main_loop5` writes the mark
`MARK · n_raw_x · n_raw_s · g^j` in the slot it checks the statement at). -/
noncomputable def rawLeanPcsSlot (rd : Reader) (σ : Val) (j : ℕ) : ℕ :=
  slotOf rd σ (lxSlots σ + lsSlots σ) (pcSlots σ) (nRawX σ + nRawS σ + j)

/-- `main`'s window table `tabs = g_squares · g^WIN_TAB_AT` (`exponent_tables`' bit windows), which
the compiler computes again at each of its uses. -/
def tabsW (σ : Val) : E := σ (.n (val% «main» "g_squares")) * word 133823759239872512 0

/-- `main_loop3`'s arguments after its counter: `n_raw_x`, `lx_last`, `lx_table`. -/
def rawXArgs (σ : Val) : List E :=
  [σ (.n (val% «main» "meta[2]")), σ (.n (val% «main» "lx_last_g")), σ (.n (val% «main» "lx_table"))]

/-- `main_loop4`'s arguments after its counter: `n_raw_s`, `lean_sphincs_last`, `sp_marks`,
`lean_sphincs_table`, `tabs`. -/
def rawSArgs (σ : Val) : List E :=
  [σ (.n (val% «main» "meta[5]")), σ (.n (val% «main» "lean_sphincs_last_g")), σ (.n (val% «main» "sp_marks")),
    σ (.n (val% «main» "lean_sphincs_table")), tabsW σ]

/-! ## The raw leanPCS statement's call -/

/-- The words of the raw leanPCS statement's `verify_lean_pcs_statement` call: its slot of the
leanPCS table, `pc_table · g^(SLOT_CELLS slot)`, and the window table. -/
noncomputable def leanPcsArgs (rd : Reader) (σ : Val) : List E :=
  [σ (.n (val% «main» "pc_table")) * gen ^ (slotLen * rawLeanPcsSlot rd σ 0), tabsW σ]

/-! ## The merge's call -/

/-- **The merged statement's slot**: the slot of the leanPCS region holding its mark
`n_raw_x + n_raw_s + n_raw_p`, relative to the region (`main_loop9` writes the mark
`MARK · n_raw_x · n_raw_s · n_raw_p` in the slot it writes the merged statement to). -/
noncomputable def mergeSlot (rd : Reader) (σ : Val) : ℕ :=
  slotOf rd σ (lxSlots σ + lsSlots σ) (pcSlots σ) (nRawX σ + nRawS σ + nRawP σ)

/-- The words of the merge's `merge_lean_pcs_statements` call at the offset `o` into the leanPCS table: its slot of
the table, the table, the offset of its last slot, the children's first mark over `MARK`, and the window table. -/
noncomputable def mergeArgsAt (σ : Val) (o : ℕ) : List E :=
  [σ (.n (val% «main» "pc_table")) * gen ^ o, σ (.n (val% «main» "pc_table")), σ (.n (val% «main» "pc_last_g")),
    σ (.n (val% «main» "child_marks_g")), tabsW σ]

/-- The words of the merge's `merge_lean_pcs_statements` call, at the merged statement's slot. -/
noncomputable def mergeArgs (rd : Reader) (σ : Val) : List E := mergeArgsAt σ (slotLen * mergeSlot rd σ)

/-! ## The functions, found -/

theorem find_main : coreProgram.find? fn_idx% «main» = some fn% «main» :=
  find% «main»

theorem find_aggregate_claims : coreProgram.find? fn_idx% «aggregate_claims» = some fn% «aggregate_claims»
    :=
  find% «aggregate_claims»

end
end LeanVM.Guest.B1.Main
