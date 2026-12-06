/-
  LeanVM.Guest.B1.Main.MainGoals

  `main`'s honest oracle and words on an honest run, which its callees' placed completeness reads
  (`hLmain`).
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainAtDefs
public import LeanVM.Guest.B1.Main.Plan
public import LeanVM.Guest.Hints
public import LeanVM.Guest.AcceptableChild
import LeanVM.Protocol.Verifier.Load

/-!
# `main`'s honest run

For a statement `s` held by a witness `w` under the IV `iv`:

* the counts of `meta` are the declared lists' lengths, their regions' duplicates (`xPlan`,
  `sPlan`), the raw signatures, the children, whether a DA matrix is checked; `da_pick` the slot
  of `da_digests` the node publishes (`daPick`);
* `hW c`: the running count before child `c`, the raw claims first, then each child's claims
  (its leanXMSS, leanSPHINCS claims);
* the coverage table's word at each slot is `g` to the global index of the claim that takes it
  (`hMarkX`, `hMarkS`): the claims are numbered the raw leanXMSS ones, the raw leanSPHINCS ones,
  then child by child;
* the tables hold the declared claims then the duplicates (`claimCells`), `da_digests` the
  children's DA digests then the own one (`hOwnDa`), the children's buffers their statements'
  digests, fresh claims and deferred claims;
* a claim's cells hold its bytes (`cellsBytes_xmssCells`, `cellsBytes_sphincsCells`), so a claim
  list's digest is its cells' (`xmssList_cells`, `sphincsList_cells`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Hints (claimCells daPick xmssCells sphincsCells)
open LeanVM.Guest.Value.Keccak (cellBytes cellsBytes)


@[expose] public section

variable (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

/-! ## Counts -/

/-- The raw signatures with their claims (the statement a parameter, as every name of an honest
run has one). -/
def hRawX (_ : NodeStatement) (w : NodeWitness) : List (LeanXmssClaim × LeanXmss.Signature) :=
  w.xmssSignatures
def hRawS (_ : NodeStatement) (w : NodeWitness) : List (LeanSphincsClaim × Sphincs.Signature) :=
  w.sphincsSignatures

/-- Child `c`'s claims' counts. -/
def hEx (c : ℕ) : ℕ := (w.children.map (·.statement.claims.xmss.length)).getD c 0
def hEs (c : ℕ) : ℕ := (w.children.map (·.statement.claims.sphincs.length)).getD c 0

/-- **The running count before child `c`.** -/
def hW : ℕ → ℕ
  | 0 => (hRawX s w).length + (hRawS s w).length
  | c + 1 => hW c + (hEx w c + hEs w c)

/-! ## Marks -/

/-- The child and the index within it of claim `k` of the children's claims, child by child. -/
def segOf : List ℕ → ℕ → ℕ × ℕ
  | [], k => (0, k)
  | l :: ls, k => if k < l then (0, k) else ((segOf ls (k - l)).1 + 1, (segOf ls (k - l)).2)

/-- Whether child `c`'s leanXMSS list takes the gap walk: its slots strictly increase
(`Hints.childSlotPushes`). -/
def hMonoX (c : ℕ) : Bool := Hints.increasing ((xPlan s w).childSlots.getD c [])

/-- Whether child `c`'s leanSPHINCS list takes the gap walk. -/
def hMonoS (c : ℕ) : Bool := Hints.increasing ((sPlan s w).childSlots.getD c [])

/-- The global index of the leanXMSS region's taker `k` (raw first, then the children's): a
child's claim on the gap walk marks its list's first count, on the other its own. -/
def hMarkX (k : ℕ) : ℕ :=
  if k < (hRawX s w).length then k
  else let p := segOf (w.children.map (·.statement.claims.xmss.length)) (k - (hRawX s w).length)
    hW s w p.1 + (if hMonoX s w p.1 then 0 else p.2)

/-- The leanSPHINCS region's. -/
def hMarkS (k : ℕ) : ℕ :=
  if k < (hRawS s w).length then (hRawX s w).length + k
  else let p := segOf (w.children.map (·.statement.claims.sphincs.length)) (k - (hRawS s w).length)
    hW s w p.1 + hEx w p.1 + (if hMonoS s w p.1 then 0 else p.2)

/-- **The coverage table's words**: each slot's taker's mark, region by region. -/
def hCover : List E :=
  ((List.range (s.claims.xmss ++ (xPlan s w).duplicates).length).map fun t =>
      gen ^ hMarkX s w ((slotsOf (xPlan s w)).idxOf t)) ++
    ((List.range (s.claims.sphincs ++ (sPlan s w).duplicates).length).map fun t =>
      gen ^ hMarkS s w ((slotsOf (sPlan s w)).idxOf t))

/-! ## The oracle and the buffers -/

/-- A DA claim's four cells: its root's, then its challenge's rate cells with the tag `0`
(`fs_pack(z_cells, 0, z, 0)`, `lean_ethereum.py`). -/
def daCells (c : DaClaim) : List E := digestCells c.daRoot ++ [c.membershipChallenge]

/-- The own DA digest: the checked claim's, or zeros. -/
def hOwnDa : Digest256 := match w.daMatrix with
  | some p => daClaimDigest p.1
  | none => zeroDigest

/-- **`main`'s honest oracle** (besides pointers). -/
def hData : MainData where
  nlx := s.claims.xmss.length
  nxd := (xPlan s w).duplicates.length
  nrx := (hRawX s w).length
  nls := s.claims.sphincs.length
  nsd := (sPlan s w).duplicates.length
  nrs := (hRawS s w).length
  nc := w.children.length
  nd := (w.daMatrix.map fun _ => 1).getD 0
  pick := daPick s w
  iv := iv
  xd := claimListDigest LeanXmss.PublicKey.bytes s.claims.xmss
  sd := claimListDigest Sphincs.PublicKey.bytes s.claims.sphincs
  sdg := statementDigest iv s
  daR := (w.daMatrix.map fun p => daCells p.1).getD [0, 0, 0]
  dap := s.claims.daDigest
  leaf := s.deferredClaim.bytecodeValue

/-- **`main`'s honest buffers' words**, in allocation order. -/
def hOwn : List (List E) :=
  [(s.claims.xmss ++ (xPlan s w).duplicates).flatMap xmssCells,
    (s.claims.sphincs ++ (sPlan s w).duplicates).flatMap sphincsCells,
    hCover s w,
    (List.range 256).map fun v => word v 0,
    (w.children.map (·.statement.claims.daDigest) ++ [hOwnDa w]).flatMap digestCells,
    w.children.flatMap (fun c => digestCells (statementDigest iv c.statement)),
    w.children.flatMap (fun c => BytecodeClaim.toWords c.freshClaim),
    w.children.flatMap (fun c => c.statement.deferredClaim.toWords),
    (List.range (w.children.length + 1)).map (fun c => gen ^ hW s w c),
    s.deferredClaim.toWords]

/-! ## A claim's cells -/

/-- A claim's bytes are 64. -/
theorem length_claimBytesOf (a b : BitVec 128) (value : BitVec 256) :
    (claimBytesOf a b value).length = 64 := by
  simp [claimBytesOf, HashSig.littleEndianBytes]

/-- A claim's cells are four. -/
theorem claimCells_length (a b : BitVec 128) (value : BitVec 256) :
    (claimCells a b value).length = 4 := by
  simp [claimCells, Hints.cellsOfBytes, length_claimBytesOf]

/-- A cell read off 16 bytes or more has the first 16 as its bytes. -/
theorem cellBytes_cellOfBytes {bytes : List UInt8} (h : 16 ≤ bytes.length) :
    cellBytes (Hints.cellOfBytes bytes) = bytes.take 16 := by
  rw [cellBytes, Hints.cellOfBytes, ofLimbs_limb0, ofLimbs_limb1, kBytes_kOfBytes (by omega),
    kBytes_kOfBytes (by rw [List.length_drop]; omega)]
  exact (List.take_add (l := bytes) (i := 8) (j := 8)).symm

private theorem cellsBytes_cellsOfBytes_aux :
    ∀ (n : ℕ) (bytes : List UInt8), bytes.length = 16 * n →
      ((List.range n).map fun i ↦ Hints.cellOfBytes (bytes.drop (16 * i))).flatMap cellBytes =
        bytes
  | 0, bytes, h => by simp_all
  | n + 1, bytes, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
    have e : ((fun i ↦ Hints.cellOfBytes (bytes.drop (16 * i))) ∘ Nat.succ) =
        fun i ↦ Hints.cellOfBytes ((bytes.drop 16).drop (16 * i)) := by
      funext i
      simp only [Function.comp, List.drop_drop]
      congr 2
      omega
    rw [e, cellsBytes_cellsOfBytes_aux n (bytes.drop 16) (by simp; omega), Nat.mul_zero,
      List.drop_zero, cellBytes_cellOfBytes (by omega), List.take_append_drop]

/-- **Bytes of a multiple of 16 are the bytes of their cells.** -/
theorem cellsBytes_cellsOfBytes {bytes : List UInt8} {n : ℕ} (h : bytes.length = 16 * n) :
    cellsBytes (Hints.cellsOfBytes bytes) = bytes := by
  rw [Hints.cellsOfBytes, cellsBytes, h, Nat.mul_div_cancel_left _ (by omega)]
  exact cellsBytes_cellsOfBytes_aux n bytes h

/-- **A claim's four cells are its 64 bytes.** -/
theorem cellsBytes_claimCells (a b : BitVec 128) (value : BitVec 256) :
    cellsBytes (claimCells a b value) = claimBytesOf a b value :=
  cellsBytes_cellsOfBytes (n := 4) (length_claimBytesOf a b value)

/-- **A leanXMSS claim's cells hold its bytes.** -/
theorem cellsBytes_xmssCells (c : LeanXmssClaim) :
    cellsBytes (xmssCells c) = claimBytes LeanXmss.PublicKey.bytes c :=
  (cellsBytes_claimCells _ _ _).trans (claimBytes_xmss c).symm

/-- **A leanSPHINCS claim's cells hold its bytes.** -/
theorem cellsBytes_sphincsCells (c : LeanSphincsClaim) :
    cellsBytes (sphincsCells c) = claimBytes Sphincs.PublicKey.bytes c :=
  (cellsBytes_claimCells _ _ _).trans (claimBytes_sphincs c).symm

/-- **The leanXMSS list's digest is its cells'.** -/
theorem xmssList_cells (l : List LeanXmssClaim) :
    claimListDigest LeanXmss.PublicKey.bytes l = keccak256 (cellsBytes (l.flatMap xmssCells)) := by
  rw [claimListDigest, claimListPreimage, cellsBytes, List.flatMap_assoc]
  exact congrArg (keccak256 <| l.flatMap ·) (funext fun c ↦ (cellsBytes_xmssCells c).symm)

/-- **The leanSPHINCS list's digest is its cells'.** -/
theorem sphincsList_cells (l : List LeanSphincsClaim) :
    claimListDigest Sphincs.PublicKey.bytes l =
      keccak256 (cellsBytes (l.flatMap sphincsCells)) := by
  rw [claimListDigest, claimListPreimage, cellsBytes, List.flatMap_assoc]
  exact congrArg (keccak256 <| l.flatMap ·) (funext fun c ↦ (cellsBytes_sphincsCells c).symm)

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s callees on an honest run

`hm`, `hLmain`: `main`'s honest oracle and words at `fp` (its buffers `hOwn`, then
`exponent_tables`' table).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (CompleteAtD Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- `main`'s honest oracle at `fp`. -/
abbrev hm : MainIn := (hData iv s w).toIn fs fp

/-- **`main`'s honest words at `fp`**: its buffers, then `exponent_tables`' table. -/
abbrev hLmain : B1.Main.Layout :=
  bufL (fp + fs fn_idx% «main») (mSizes (hData iv s w)) (hOwn iv s w) ++ etL (hData iv s w) fs fp

end
end LeanVM.Guest.B1.Main
