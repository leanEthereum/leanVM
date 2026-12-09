/-
  LeanVM.Guest.B1.Main.Interface

  The interface of B1 for `main` and `aggregate_claims`: what the batching of the children
  computes, what `main` asks of its callees, the decoders of the IV, the statement and the
  witness, and the statement that `main`'s run establishes `NodeRelation` of what they decode.
-/

module

public import LeanVM.Guest.B1.Sig.InterfaceP
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find

/-!
# `main` and `aggregate_claims`: meanings

**`aggregate_claims`**: from the batching iv (`AGG_SEED_*`), the duplex sponge
absorbs the children's count and every child's words, checks the proof of work on the hinted
nonce, squeezes the challenge `λ`, and one sumcheck (`batch_sumcheck`) reduces the children's
claims on the bytecode to the claim written at `defer_stmt`: `batch` of the children whose
words the memory holds (`ChildWordsAt`) returns that claim, for the hints `bc_sumcheck_msgs` (the
nonce first) and `bc_star_hint` (`Aggregate.lean`'s `MeaningAggregateClaimsW`), given the grind's window tables at
its last argument (`WinTabs`).

**`main`**. Its callees with a witness, each through a witness function of
the call's words (`CalleesWC`, `LoopsC.lean`): a leanXMSS signature `wX args` for the raw iteration of
`main_loop2` at `args` (the leanXMSS check is inline there: `Loop2Out`, its segment read
as `Sig.XmssOut` at its signer, its tail cells canonical), a leanSPHINCS signature `wS p` (`verify_sig_lean_sphincs`,
`Sig.SphincsOut`, with the byte table), a matrix `wD args rets` (`da_verify`, `Da.MatrixWitness.Opens`),
a child's proof `wV args` (`verify_sub`: `verifyDeferred` of the child's public input under the
IV, its fresh claim at the call's pointer, `VerifySubOut`), and the batching's hints
`wA args` (`aggregate_claims`). The function's other callees are the deterministic functions
whose `…_Spec`s are stated in `Digest/Interface`, `Da/Interface`, `Bits/Meaning` (B1-a's
`exponent_tables`) and here.

**The decoders** read `main`'s valuation and the memory:
* `decIv σ`: the IV `fiat_shamir_iv`;
* `decStmt σ rd`: the claims of the declared prefixes of the leanXMSS and leanSPHINCS tables
  (`Sig.xmssClaimOf`, `Sig.sphincsClaimOf`), the DA digest at the slot `da_pick` of `da_digests`,
  the deferred claim at `defer_stmt`;
* `decWit σ rd wX wS wD wV wA`: the children (child `c`'s statement read off the coverage table:
  its claims are the slots whose marks lie in its segment from its base `written[c]`, by slot
  for a gap-walked list, else by mark, `kidStmt`; its fresh
  claim at `child_fresh · g^(24c)`; its proof `wV` at its `verify_sub` call's words); the raw
  signatures, the `j`-th leanXMSS one at the slot holding the mark `j` (`slotOf`), its signature
  `wX` of `main_loop2`'s iteration `j` (`l2Args`), the `j`-th
  leanSPHINCS one at the slot holding `n_raw_x + j`, each with its slot's claim (`rawXmss`,
  `rawSphincs`); the matrix `da_verify` checks, with the claim it returns, when `n_direct_da = g`;
  and the batching's hints `wA`.

**The statement** (`Final.lean`'s `main_sound_C`): on a memory image, given the callees' contracts, a
run of `main`'s body whose public input cells hold the digest `D` gives `statementDigest (decIv σ)
(decStmt σ rd) = D` and `NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWit …)`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## Reading the memory -/

/-- The index of `a` among the powers `g^i`, `i < 2^κ`, by a search: the first `i` with `a = g^i`
(`addressIndex?` on at most `2^63` words, `indexSearch_eq`), decided by evaluation. -/
def indexSearch (κ : ℕ) (a : K) : Option (Fin (2 ^ κ)) :=
  (List.finRange (2 ^ κ)).find? fun i ↦ decide (a = Parameters.addressOfIndex i)

/-- The exponent `i < 2^34` with `g^i` the word's low limb, `0` if there is none. Only the low limb
is read: a word whose `y` limb is nonzero gets the exponent of its low limb. -/
@[irreducible] noncomputable def gLog (x : E) : ℕ := ((indexSearch 34 (x.limb 0)).map Fin.val).getD 0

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

/-- `main_loop2`'s body without its leanXMSS check (`Sig.xSeg`, from `p_lo`'s load to the
counter's step): its prelude, then its counter's self-call. -/
noncomputable def l2Cut : List Stmt :=
  (fn% «main_loop2»).body.take (pos% «main_loop2» "p_lo") ++
    ((fn% «main_loop2»).body.drop (pos% «main_loop2» "p_lo")).drop (span% «main_loop2» "p_lo" "s5#0")

/-- **A run of `main_loop2` at `args`, its leanXMSS check read as its meaning**: a valuation of its
parameters at which its body, and its body without the check (`l2Cut`), hold, and, when the claim
at the signer `lx_table · idx^6` holds canonical tail cells (`Sig.ClaimTailsAt`, which `main` pins
where it hashes the claim), `sig` verifies it. -/
def Loop2Out (C : CallRel) (rd : Reader) (args : List E) (sig : LeanXmss.SignatureFields) : Prop :=
  ∃ σ : Val, (fn% «main_loop2»).params.map σ = args ∧
    Stmt.HoldsList C rd σ (fn% «main_loop2»).body False (fun rs => rs = []) ∧
    Stmt.HoldsList C rd σ l2Cut False (fun rs => rs = []) ∧
    (Sig.ClaimTailsAt rd (σ (.n (val% «main_loop2» "s3#3"))) →
      Sig.XmssOut rd (σ (.n (val% «main_loop2» "s3#3"))) sig)

/-! ## The decoders

`main`'s values: the counts `n_lx = .n 0`, `n_xdup = .n 1`, `n_raw_x = .n 2`,
`n_ls = .n 3`, `n_sdup = .n 4`, `n_raw_s = .n 5`, `n_children = .n 6`, `n_direct_da = .n 7`
(each `g^count`); the region sizes `lx_slots = .n 22`, `ls_slots = .n 23`, `n_total = .n 24`;
`fiat_shamir_iv = .n 26, .n 27`; the exponent table `.n 46`; the pointers
`lx_table = .n 47`, `ls_table = .n 48`, `cover = .n 59`, and, by name (`val% «main»`),
`da_digests`, `child_pi`, `child_fresh`, `child_carried`, `written`, `defer_stmt`; the direct DA
check's words `root_0`, `root_1`, `z`; `da_pick`; the window tables `s61.e.s0#1`. -/

/-- The six cells of slot `s` of a table at `p` (`CLAIM_CELLS`). -/
noncomputable def slotCells (rd : Reader) (p : E) (s : ℕ) : List E := readCells rd (p * gen ^ (6 * s)) 6

/-- The leanXMSS claim of slot `s` of the table at `p`. -/
noncomputable def xmssAt (rd : Reader) (p : E) (s : ℕ) : LeanXmssClaim :=
  let c := slotCells rd p s
  Sig.xmssClaimOf (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0)

/-- The leanSPHINCS claim of slot `s` of the table at `p`. -/
noncomputable def sphincsAt (rd : Reader) (p : E) (s : ℕ) : LeanSphincsClaim :=
  let c := slotCells rd p s
  Sig.sphincsClaimOf (c.getD 0 0) (c.getD 1 0) (c.getD 2 0) (c.getD 3 0) (c.getD 4 0) (c.getD 5 0)

/-- The mark in coverage slot `s`, as a log. -/
noncomputable def markOf (rd : Reader) (σ : Val) (s : ℕ) : ℕ := gLog (cellAt rd (σ (.n (val% «main» "cover"))) s)

/-- The running count `written[c]`, as a log. -/
noncomputable def countOf (rd : Reader) (σ : Val) (c : ℕ) : ℕ := gLog (cellAt rd (σ (.n (val% «main» "written"))) c)

/-- The number of children. -/
noncomputable def nKids (σ : Val) : ℕ := gLog (σ (.n (val% «main» "meta[6]")))

/-- The slot of the region `[lo, lo + len)` holding the mark `e` (relative to `lo`). -/
noncomputable def slotOf (rd : Reader) (σ : Val) (lo len e : ℕ) : ℕ :=
  ((List.range len).find? fun s => decide (markOf rd σ (lo + s) = e)).getD 0

/-- The number of slots of the region `[lo, lo + len)` whose marks lie in `[a, b)`. -/
noncomputable def segCount (rd : Reader) (σ : Val) (lo len a b : ℕ) : ℕ :=
  ((List.range len).filter fun s => decide (a ≤ markOf rd σ (lo + s) ∧ markOf rd σ (lo + s) < b)).length

/-- The region sizes, as logs: leanXMSS slots, leanSPHINCS slots. -/
noncomputable def lxSlots (σ : Val) : ℕ := gLog (σ (.n (val% «main» "lx_slots_g")))
noncomputable def lsSlots (σ : Val) : ℕ := gLog (σ (.n (val% «main» "lean_sphincs_slots_g")))

/-- The DA digest of slot `k` of `da_digests`: its two cells at `g^(2k)` (child `c`'s at `k = c`,
the node's own at `k = n_children`). -/
noncomputable def daDigestAt (rd : Reader) (σ : Val) (k : ℕ) : Digest256 :=
  digestOfCells (cellAt rd (σ (.n (val% «main» "da_digests"))) (2 * k)) (cellAt rd (σ (.n (val% «main» "da_digests"))) (2 * k + 1))

/-- **A child's list's slots** in the region `[lo, lo + len)` of the coverage table, its marks in
`[a, b)`: when as many of the region's slots hold the list's first mark `a` as hold a mark of
`[a, b)` (a gap-walked list, `child_claim_list_mono`, marks every claim with `a`; or a list of at
most one claim), the slots in slot order (the gap walk's slots strictly increase); else the slot
of each mark `a + j` in turn (`child_claim_list_any` marks claim `j` with `a + j`). -/
noncomputable def kidSlots (rd : Reader) (σ : Val) (lo len a b : ℕ) : List ℕ :=
  if segCount rd σ lo len a (a + 1) = segCount rd σ lo len a b then
    (List.range len).filter fun s => decide (a ≤ markOf rd σ (lo + s) ∧ markOf rd σ (lo + s) < b)
  else (List.range (segCount rd σ lo len a b)).map fun j => slotOf rd σ lo len (a + j)

/-- **Child `c`'s statement**, read off the coverage table: of the marks in its segment
`[written[c], written[c + 1])`, the leanXMSS region's list, then the leanSPHINCS region's from
the mark after the leanXMSS ones (`kidSlots`), each the claim of its slot; its DA digest at
`da_digests · g^(2c)`; its deferred claim at `child_carried · g^(24c)`. -/
noncomputable def kidStmt (rd : Reader) (σ : Val) (c : ℕ) : NodeStatement :=
  let a := countOf rd σ c
  let b := countOf rd σ (c + 1)
  let nx := segCount rd σ 0 (lxSlots σ) a b
  ⟨⟨(kidSlots rd σ 0 (lxSlots σ) a b).map (xmssAt rd (σ (.n (val% «main» "lx_table")))),
    (kidSlots rd σ (lxSlots σ) (lsSlots σ) (a + nx) b).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))),
    daDigestAt rd σ c⟩,
   deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)⟩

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

/-- **The statement**: the declared claims at the leanXMSS and leanSPHINCS tables, the DA digest
at the slot `da_pick` of `da_digests`, the deferred claim at `defer_stmt`. -/
noncomputable def decStmt (σ : Val) (rd : Reader) : NodeStatement :=
  ⟨⟨(List.range (gLog (σ (.n (val% «main» "meta[0]"))))).map (xmssAt rd (σ (.n (val% «main» "lx_table")))),
    (List.range (gLog (σ (.n (val% «main» "meta[3]"))))).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))),
    daDigestAt rd σ (gLog (σ (.n (val% «main» "da_pick"))))⟩,
   deferOfCells (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24)⟩

/-- The number of raw leanXMSS signatures, raw leanSPHINCS signatures, direct DA checks. -/
noncomputable def nRawX (σ : Val) : ℕ := gLog (σ (.n (val% «main» "meta[2]")))
noncomputable def nRawS (σ : Val) : ℕ := gLog (σ (.n (val% «main» "meta[5]")))
noncomputable def nDirect (σ : Val) : ℕ := gLog (σ (.n (val% «main» "meta[7]")))

/-- The DA claim `da_verify` returns: its root and its challenge. -/
noncomputable def dvClaim (σ : Val) : DaClaim :=
  ⟨digestOfCells (σ (.n (val% «main» "root_0"))) (σ (.n (val% «main» "root_1"))), σ (.n (val% «main» "z"))⟩

/-- `main_loop2`'s arguments after its counter: `n_raw_x`, `lx_slots`, `cover`, `lx_table`. -/
def l2Args (σ : Val) : List E :=
  [σ (.n (val% «main» "meta[2]")), σ (.n (val% «main» "lx_slots_g")), σ (.n (val% «main» "cover")), σ (.n (val% «main» "lx_table"))]

/-- The raw leanXMSS signature of mark `j`: the claim of the slot holding the mark, with the
signature of the fields `wX` of `main_loop2`'s iteration `j` (its arguments `g^j :: l2Args σ`). -/
noncomputable def rawXmss (rd : Reader) (σ : Val) (wX : List E → LeanXmss.SignatureFields)
    (j : ℕ) : LeanXmssClaim × LeanXmss.Signature :=
  let s := slotOf rd σ 0 (lxSlots σ) j
  (xmssAt rd (σ (.n (val% «main» "lx_table"))) s, (wX (gen ^ j :: l2Args σ)).toSignature)

/-- The raw leanSPHINCS signature of mark `n_raw_x + j`, in the leanSPHINCS region (`rawXmss`). -/
noncomputable def rawSphincs (rd : Reader) (σ : Val) (wS : E → Sphincs.SignatureFields) (j : ℕ) :
    LeanSphincsClaim × Sphincs.Signature :=
  let s := slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j)
  (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table"))) s,
    (wS (σ (.n (val% «main» "lean_sphincs_table")) * gen ^ (6 * s))).toSignature)

/-- **The witness**: the children, the raw signatures by their marks (`rawXmss`, `rawSphincs`),
the matrix `da_verify` checks with the claim it returns, the batching's hints. -/
noncomputable def decWit (σ : Val) (rd : Reader) (wX : List E → LeanXmss.SignatureFields)
    (wS : E → Sphincs.SignatureFields) (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : NodeWitness :=
  ⟨(List.range (nKids σ)).map (decKid rd σ wV),
    (List.range (nRawX σ)).map (rawXmss rd σ wX),
    (List.range (nRawS σ)).map (rawSphincs rd σ wS),
    if nDirect σ = 1 then
      some (dvClaim σ, wD [σ (.n (val% «main» "byte_bits"))] [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))])
    else none,
    wA [σ (.n (val% «main» "meta[6]")), σ (.n (val% «main» "child_pi")), σ (.n (val% «main» "child_fresh")), σ (.n (val% «main» "child_carried")), σ (.n (val% «main» "defer_stmt")), σ (.n (val% «main» "s61.e.s0#1"))]⟩

/-! ## The functions, found -/

theorem find_main : coreProgram.find? fn_idx% «main» = some fn% «main» :=
  coreProgram_find?_at (j := idx% «main») rfl

theorem find_aggregate_claims : coreProgram.find? fn_idx% «aggregate_claims» = some fn% «aggregate_claims»
    :=
  coreProgram_find?_at (j := idx% «aggregate_claims») rfl

end
end LeanVM.Guest.B1.Main
