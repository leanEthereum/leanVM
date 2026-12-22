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
public import LeanVM.Guest.B1.Main.DigestCells
public import LeanVM.Guest.ClaimCells
import LeanVM.Protocol.Verifier.Load

/-!
# `main`'s honest run

For a statement `s` held by a witness `w` under the IV `iv`:

* the counts of `meta` are the declared lists' lengths, their regions' duplicates (`xPlan`,
  `sPlan`, `pPlan`), the raw signatures and raw leanPCS statements, the children, whether a DA matrix is checked; `da_pick` the slot
  of `da_digests` the node publishes (`daPick`);
* `hW c`: the running count before child `c`, the raw claims first, then each child's claims
  (its leanXMSS claims, its leanSPHINCS claims, its leanPCS statements); `hOpened j`: the claims the first `j`
  raw leanPCS statements open;
* the coverage table's word at each slot is `g` to the global index of the claim that takes it
  (`hMarkX`, `hMarkS`, `hMarkP`): the claims are numbered the raw leanXMSS ones, the raw leanSPHINCS ones,
  the raw leanPCS statements, then child by child; `hCover_x`, `hCover_s`, `hCover_p` read it at a slot of
  each region (`rX`, `rY`, `rP` slots);
* the tables hold the declared claims then the duplicates, a claim its five cells
  (`LeanXmssClaim.toClaim`, `LeanSphincsClaim.toClaim`), a leanPCS statement its three (`pcsStatementCells`), `da_digests` the children's DA digests
  then the own one (`hOwnDa`), the children's buffers their statements' digests, fresh claims and
  deferred claims;
* a claim list's digest is its cells' (`xmssList_cells`, `sphincsList_cells`, `pcsList_cells`); a leanPCS
  statement's three cells have zero top limbs and a zero padding lane (`pCells_top`, `pCells_pad`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Prover (daPick)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.Value.Keccak (cellsBytes)


@[expose] public section

variable (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

/-! ## Counts -/

/-- The raw signatures with their claims (the statement a parameter, as every name of an honest
run has one). -/
def hRawX (_ : NodeStatement) (w : NodeWitness) : List (LeanXmssClaim × LeanXmss.Signature) :=
  w.xmssSignatures
def hRawS (_ : NodeStatement) (w : NodeWitness) : List (LeanSphincsClaim × Sphincs.Signature) :=
  w.sphincsSignatures

/-- The raw leanPCS statements, each with its claims' bytes and openings. -/
def hRawP (_ : NodeStatement) (w : NodeWitness) : List (LeanPcs.Statement × List (Bytes × Proof)) :=
  w.pcsStatements

/-- **The claims of the first `j` raw leanPCS statements together**: the exponent of cell `j` of the chain
`pcs_opened`. -/
def hOpened (j : ℕ) : ℕ := (((hRawP s w).take j).map (·.2.length)).sum

/-- The claims of no raw leanPCS statement. -/
theorem hOpened_zero : hOpened s w 0 = 0 := by
  rw [hOpened, List.take_zero, List.map_nil, List.sum_nil]

/-- **The chain's step**: raw leanPCS statement `j` adds its claims' count. -/
theorem hOpened_succ {j : ℕ} (hj : j < (hRawP s w).length) :
    hOpened s w (j + 1) = hOpened s w j + ((hRawP s w)[j]).2.length := by
  rw [hOpened, hOpened, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- The claims of all the raw leanPCS statements: the openings' count. -/
theorem hOpened_all : hOpened s w (hRawP s w).length = (w.pcsStatements.map (·.2.length)).sum := by
  rw [hOpened, hRawP, List.take_length]

/-- Child `c`'s claims' counts. -/
def hEx (c : ℕ) : ℕ := (w.children.map (·.statement.claims.xmss.length)).getD c 0
def hEs (c : ℕ) : ℕ := (w.children.map (·.statement.claims.sphincs.length)).getD c 0
def hEp (c : ℕ) : ℕ := (w.children.map (·.statement.claims.pcs.length)).getD c 0

/-- **The running count before child `c`.** -/
def hW : ℕ → ℕ
  | 0 => (hRawX s w).length + (hRawS s w).length + (hRawP s w).length
  | c + 1 => hW c + (hEx w c + hEs w c + hEp w c)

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

/-- Whether child `c`'s leanPCS list takes the gap walk. -/
def hMonoP (c : ℕ) : Bool := Hints.increasing ((pPlan s w).childSlots.getD c [])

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

/-- The leanPCS region's: the raw statements after the raw signatures, a child's after its leanXMSS and
leanSPHINCS claims. -/
def hMarkP (k : ℕ) : ℕ :=
  if k < (hRawP s w).length then (hRawX s w).length + (hRawS s w).length + k
  else let p := segOf (w.children.map (·.statement.claims.pcs.length)) (k - (hRawP s w).length)
    hW s w p.1 + hEx w p.1 + hEs w p.1 + (if hMonoP s w p.1 then 0 else p.2)

/-- **The coverage table's words**: each slot's taker's mark, region by region. -/
def hCover : List E :=
  ((List.range (s.claims.xmss ++ (xPlan s w).duplicates).length).map fun t =>
      gen ^ hMarkX s w ((slotsOf (xPlan s w)).idxOf t)) ++
    ((List.range (s.claims.sphincs ++ (sPlan s w).duplicates).length).map fun t =>
      gen ^ hMarkS s w ((slotsOf (sPlan s w)).idxOf t)) ++
    ((List.range (s.claims.pcs ++ (pPlan s w).duplicates).length).map fun t =>
      gen ^ hMarkP s w ((slotsOf (pPlan s w)).idxOf t))

/-- The three regions' sizes. -/
abbrev rX : ℕ := s.claims.xmss.length + (xPlan s w).duplicates.length
abbrev rY : ℕ := s.claims.sphincs.length + (sPlan s w).duplicates.length
abbrev rP : ℕ := s.claims.pcs.length + (pPlan s w).duplicates.length

theorem hCover_length : (hCover s w).length = rX s w + rY s w + rP s w := by
  rw [hCover]
  simp only [List.length_append, List.length_map, List.length_range, rX, rY, rP]

/-- **The coverage word at slot `t` of the leanXMSS region.** -/
theorem hCover_x {t : ℕ} (ht : t < rX s w) :
    (hCover s w)[t]? = some (gen ^ hMarkX s w ((slotsOf (xPlan s w)).idxOf t)) := by
  rw [hCover, List.append_assoc, List.getElem?_append_left (by simpa using ht), List.getElem?_map,
    List.getElem?_range (by simpa using ht)]
  rfl

/-- **The coverage word at slot `t` of the leanSPHINCS region**, after the leanXMSS one. -/
theorem hCover_s {t : ℕ} (ht : t < rY s w) :
    (hCover s w)[rX s w + t]? = some (gen ^ hMarkS s w ((slotsOf (sPlan s w)).idxOf t)) := by
  rw [hCover, List.append_assoc, List.getElem?_append_right (by
    simp only [List.length_map, List.length_range, List.length_append, rX]; omega)]
  simp only [List.length_map, List.length_range, List.length_append, rX, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using ht), List.getElem?_map,
    List.getElem?_range (by simpa using ht)]
  rfl

/-- **The coverage word at slot `t` of the leanPCS region**, after the two others. -/
theorem hCover_p {t : ℕ} (ht : t < rP s w) :
    (hCover s w)[rX s w + rY s w + t]? = some (gen ^ hMarkP s w ((slotsOf (pPlan s w)).idxOf t)) := by
  rw [hCover, List.getElem?_append_right (by
    simp only [List.length_map, List.length_range, List.length_append, rX, rY]; omega)]
  simp only [List.length_map, List.length_range, List.length_append, rX, rY, Nat.add_sub_cancel_left]
  rw [List.getElem?_map, List.getElem?_range (by simpa using ht)]
  rfl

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
  npc := s.claims.pcs.length
  npd := (pPlan s w).duplicates.length
  nrp := (hRawP s w).length
  nc := w.children.length
  nd := (w.daMatrix.map fun _ => 1).getD 0
  pick := daPick s w
  opened := hOpened s w (hRawP s w).length
  iv := iv
  xd := claimListDigest LeanXmssClaim.bytes s.claims.xmss
  sd := claimListDigest LeanSphincsClaim.bytes s.claims.sphincs
  pd := claimListDigest pcsStatementBytes s.claims.pcs
  sdg := statementDigest iv s
  daR := (w.daMatrix.map fun p => daCells p.1).getD [0, 0, 0]
  dap := s.claims.daDigest
  leaf := s.deferredClaim.bytecodeValue

/-- **`main`'s honest buffers' words**, in allocation order. -/
def hOwn : List (List E) :=
  [(List.range ((hRawP s w).length + 1)).map (fun j => gen ^ hOpened s w j),
    (s.claims.xmss ++ (xPlan s w).duplicates).flatMap (·.toClaim.toList),
    (s.claims.sphincs ++ (sPlan s w).duplicates).flatMap (·.toClaim.toList),
    (s.claims.pcs ++ (pPlan s w).duplicates).flatMap LeanVM.Guest.Prover.pcsStatementCells,
    hCover s w,
    (w.children.map (·.statement.claims.daDigest) ++ [hOwnDa w]).flatMap digestCells,
    w.children.flatMap (fun c => digestCells (statementDigest iv c.statement)),
    w.children.flatMap (fun c => BytecodeClaim.toWords c.freshClaim),
    w.children.flatMap (fun c => c.statement.deferredClaim.toWords),
    (List.range (w.children.length + 1)).map (fun c => gen ^ hW s w c),
    s.deferredClaim.toWords]

/-! ## A claim's cells -/

/-- A leanXMSS claim's cells as the honest prover pushes them (`honestPushes`' `xCells`). -/
abbrev xCells (c : LeanXmssClaim) : List E := Hints.cellsOfBytes c.bytes

/-- A leanSPHINCS claim's cells as the honest prover pushes them (`honestPushes`' `sCells`). -/
abbrev sCells (c : LeanSphincsClaim) : List E := Hints.cellsOfBytes c.bytes

/-- A leanPCS statement's cells as the honest prover pushes them (`honestPushes`' `pcsStatementCells`). -/
abbrev pCells (c : LeanPcs.Statement) : List E := LeanVM.Guest.Prover.pcsStatementCells c

/-- **The pushed cells of a leanXMSS claim are its five cells.** -/
theorem xCells_toClaim : xCells = (·.toClaim.toList) :=
  funext fun c ↦ (LeanXmssClaim.toList_toClaim c).symm

/-- **The pushed cells of a leanSPHINCS claim are its five cells.** -/
theorem sCells_toClaim : sCells = (·.toClaim.toList) :=
  funext fun c ↦ (LeanSphincsClaim.toList_toClaim c).symm

/-- A claim's cells are five. -/
theorem claimCells_length (c : Claim) : c.toList.length = 5 := by simp

/-- **Canonical claims' cells have zero limbs `2`.** -/
theorem claimCells_top {α : Type} {f : α → Claim} (hf : ∀ c, Canonical (f c)) (l : List α) :
    ∀ x ∈ l.flatMap fun c ↦ (f c).toList, x.limb 2 = 0 := fun x hx ↦ by
  obtain ⟨c, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [Vector.getElem_toList]
  exact hf c ⟨i, by simpa using hi⟩

/-- **A list's digest is its cells'**, where an entry's bytes are its cells'. -/
theorem list_cells {α : Type} {bytes : α → List UInt8} {cells : α → List E}
    (hf : ∀ c, cellsBytes (cells c) = bytes c) (l : List α) :
    claimListDigest bytes l = keccak256 (cellsBytes (l.flatMap cells)) := by
  rw [claimListDigest, claimListPreimage, cellsBytes, List.flatMap_assoc]
  exact congrArg (keccak256 <| l.flatMap ·) (funext fun c ↦ (hf c).symm)

/-- **A claim list's digest is its cells'**, where a claim's bytes are its cells' under `f`. -/
theorem claimList_cells {α : Type} {bytes : α → List UInt8} {f : α → Claim}
    (hf : ∀ c, cellBytes (f c) = bytes c) (l : List α) :
    claimListDigest bytes l = keccak256 (cellsBytes (l.flatMap fun c ↦ (f c).toList)) :=
  list_cells (cells := fun c ↦ (f c).toList) hf l

/-- **The leanXMSS list's digest is its cells'.** -/
theorem xmssList_cells (l : List LeanXmssClaim) :
    claimListDigest LeanXmssClaim.bytes l = keccak256 (cellsBytes (l.flatMap (·.toClaim.toList))) :=
  claimList_cells LeanXmssClaim.cellBytes_toClaim l

/-- **The leanSPHINCS list's digest is its cells'.** -/
theorem sphincsList_cells (l : List LeanSphincsClaim) :
    claimListDigest LeanSphincsClaim.bytes l =
      keccak256 (cellsBytes (l.flatMap (·.toClaim.toList))) :=
  claimList_cells LeanSphincsClaim.cellBytes_toClaim l

/-! ## A leanPCS statement's cells -/

/-- **A leanPCS statement's three cells hold its `48` bytes.** -/
theorem pCells_bytes (c : LeanPcs.Statement) : cellsBytes (pCells c) = pcsStatementBytes c :=
  cellsBytes_cellsOfBytes48 (length_pcsStatementBytes c)

/-- A leanPCS statement's cells are three. -/
theorem pCells_length (c : LeanPcs.Statement) : (pCells c).length = Digest.pcsCells := by
  simp [pCells, LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes,
    length_pcsStatementBytes]

/-- **The leanPCS list's digest is its cells'.** -/
theorem pcsList_cells (l : List LeanPcs.Statement) :
    claimListDigest pcsStatementBytes l =
      keccak256 (cellsBytes (l.flatMap LeanVM.Guest.Prover.pcsStatementCells)) :=
  list_cells pCells_bytes l

/-- **A leanPCS statement's cells have zero limbs `2`.** -/
theorem pCells_top (l : List LeanPcs.Statement) :
    ∀ x ∈ l.flatMap LeanVM.Guest.Prover.pcsStatementCells, x.limb 2 = 0 := fun x hx ↦ by
  obtain ⟨c, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  simp [LeanVM.Guest.Prover.cellOfBytes, limb_ofLimbs]

/-- **The padding lane of a leanPCS statement's cells is zero**: the second lane of its last cell. -/
theorem pCells_pad (c : LeanPcs.Statement) : ((pCells c).getD 2 0).limb 1 = 0 :=
  pcsStatementCells_pad c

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
