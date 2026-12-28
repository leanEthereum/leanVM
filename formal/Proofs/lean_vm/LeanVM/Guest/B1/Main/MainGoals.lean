/-
  LeanVM.Guest.B1.Main.MainGoals

  `main`'s honest oracle and words on an honest run, which its callees' placed completeness reads
  (`hLmain`).
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainAtDefs
public import LeanVM.Guest.B1.Main.RawLeanPcsData
public import LeanVM.Guest.B1.Main.Plan
public import LeanVM.Guest.Hints
public import LeanVM.Guest.B1.Main.DigestCells
public import LeanVM.Guest.ClaimCells
import Mathlib.Data.List.GetD

/-!
# `main`'s honest run

For a statement `s` held by a witness `w` under the IV `iv`:

* the counts of `meta` are the declared lists' lengths, their regions' duplicates (`xPlan`, `sPlan`, `pPlan`), the raw
  signatures, the raw leanPCS statement and the merged one, the children, whether a DA matrix is checked; `da_pick` the slot of
  `da_digests` the node publishes (`daPick`);
* `hW c`: the running count before child `c`, the raw claims and the merged statement first, then each child's claims
  (its leanXMSS claims, its leanSPHINCS claims, its leanPCS statements);
* the tables hold the declared claims then the duplicates, a slot (`slotRows`) its claim's five cells
  (`LeanXmssClaim.toClaim`, `LeanSphincsClaim.toClaim`, a leanPCS statement's `leanPcsStatementCells`) then `MARK`
  times `g` to the global index of the claim that takes it (`hMarkX`, `hMarkS`, `hMarkP`): the claims are numbered
  the raw leanXMSS ones, the raw leanSPHINCS ones, the raw leanPCS statement, the merged one, then child by child; `da_digests`
  the children's DA digests
  then the own one (`hOwnDa`), the children's buffers their statements' digests, fresh claims and
  deferred claims;
* a claim list's digest is its cells' (`xmssList_cells`, `sphincsList_cells`, `leanPcsList_cells`); a leanPCS
  statement's five cells have zero top limbs (`pCells_top`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Prover (daPick)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Core.Value.Keccak (cellsBytes)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE SlotsAt)

@[expose] public section

variable (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

/-! ## Counts -/

/-- The raw signatures with their claims (the statement a parameter, as every name of an honest
run has one). -/
def hRawX (_ : NodeStatement) (w : NodeWitness) : List (LeanXmssClaim × LeanXmss.Signature) :=
  w.xmssSignatures
def hRawS (_ : NodeStatement) (w : NodeWitness) : List (LeanSphincsClaim × Sphincs.Signature) :=
  w.sphincsSignatures

/-- The raw leanPCS statement with its claims' bytes and opening proofs, if there is one
(`NodeWitness.rawLeanPcs`). -/
def hRawP (_ : NodeStatement) (w : NodeWitness) : List (LeanPcs.Statement × List OpenedLeanPcsClaim) :=
  w.rawLeanPcs

/-- The merged leanPCS statement, if there is one (`NodeWitness.mergedLeanPcs`). -/
def hMergeP (_ : NodeStatement) (w : NodeWitness) : List LeanPcs.Statement :=
  w.mergedLeanPcs.toList

/-- **The raw leanPCS statement's claims are the witness's.** -/
theorem rawLeanPcs_snd {w : NodeWitness} {raw : LeanPcs.Statement × List OpenedLeanPcsClaim} (h : raw ∈ w.rawLeanPcs) :
    raw.2 = w.leanPcsClaims := by
  unfold NodeWitness.rawLeanPcs at h
  generalize LeanPcs.statement (w.leanPcsClaims.map (·.claim)) = st at h
  cases st with
  | none => simp at h
  | some st => simp at h; rw [h]

/-- **A node within the deployed limits has at most `maxRawLeanPcsClaims` raw leanPCS claims**: each
weighs `12500` of the budget's `200000`. -/
theorem leanPcsClaims_le {s : NodeStatement} {w : NodeWitness} (hl : LeanVM.Guest.GuestLimits s w) : w.leanPcsClaims.length ≤ maxRawLeanPcsClaims := by
  have h := hl.withinBudget
  unfold nodeWeight nodeBudget at h
  unfold maxRawLeanPcsClaims
  omega

/-- Child `c`'s claims' counts. -/
def hEx (c : ℕ) : ℕ := (w.children.map (·.statement.claims.xmss.length)).getD c 0
def hEs (c : ℕ) : ℕ := (w.children.map (·.statement.claims.sphincs.length)).getD c 0
def hEp (c : ℕ) : ℕ := (w.children.map (·.statement.claims.leanPcs.length)).getD c 0

/-- **The running count before child `c`.** -/
def hW : ℕ → ℕ
  | 0 => (hRawX s w).length + (hRawS s w).length + (hRawP s w).length + (hMergeP s w).length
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

/-- The leanPCS region's: the raw statement then the merged one after the raw signatures, a child's
after its leanXMSS and leanSPHINCS claims. -/
def hMarkP (k : ℕ) : ℕ :=
  if k < (hRawP s w).length + (hMergeP s w).length then (hRawX s w).length + (hRawS s w).length + k
  else
    let p := segOf (w.children.map (·.statement.claims.leanPcs.length))
      (k - ((hRawP s w).length + (hMergeP s w).length))
    hW s w p.1 + hEx w p.1 + hEs w p.1 + (if hMonoP s w p.1 then 0 else p.2)

/-- **A claim table's words**: at slot `t`, its claim's cells `f`, then its mark `mk t`. -/
def slotRows {α : Type} (f : α → List E) (mk : ℕ → E) (l : List α) : List E :=
  l.zipIdx.flatMap fun p ↦ f p.1 ++ [mk p.2]

/-- **The mark of the leanXMSS region's slot `t`**, its taker's. -/
def hSlotX (t : ℕ) : E := markE * gen ^ hMarkX s w ((slotsOf (xPlan s w)).idxOf t)

/-- **The mark of the leanSPHINCS region's slot `t`**, its taker's. -/
def hSlotS (t : ℕ) : E := markE * gen ^ hMarkS s w ((slotsOf (sPlan s w)).idxOf t)

/-- **The mark of the leanPCS region's slot `t`**, its taker's. -/
def hSlotP (t : ℕ) : E := markE * gen ^ hMarkP s w ((slotsOf (pPlan s w)).idxOf t)

/-- The three regions' sizes. -/
abbrev rX : ℕ := s.claims.xmss.length + (xPlan s w).duplicates.length
abbrev rY : ℕ := s.claims.sphincs.length + (sPlan s w).duplicates.length
abbrev rP : ℕ := s.claims.leanPcs.length + (pPlan s w).duplicates.length

/-! ## The oracle and the buffers -/

/-- A DA claim's four cells: its root's, then its challenge's rate cells with the tag `0`
(`fs_pack(z_cells, 0, z, 0)`, `Guest/Program`). -/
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
  npc := s.claims.leanPcs.length
  npd := (pPlan s w).duplicates.length
  nrp := (hRawP s w).length
  nm := (hMergeP s w).length
  nc := w.children.length
  nd := (w.daMatrix.map fun _ => 1).getD 0
  pick := daPick s w
  iv := iv
  xd := claimListDigest LeanXmssClaim.bytes s.claims.xmss
  sd := claimListDigest LeanSphincsClaim.bytes s.claims.sphincs
  pd := claimListDigest leanPcsStatementBytes s.claims.leanPcs
  sdg := statementDigest iv s
  daR := (w.daMatrix.map fun p => daCells p.1).getD [0, 0, 0]
  dap := s.claims.daDigest
  leaf := s.deferredClaim.bytecodeValue

/-- **`main`'s honest buffers' words**, in allocation order. -/
def hOwn : List (List E) :=
  [slotRows (fun c : LeanXmssClaim ↦ c.toClaim.toList) (hSlotX s w) (s.claims.xmss ++ (xPlan s w).duplicates),
    slotRows (fun c : LeanSphincsClaim ↦ c.toClaim.toList) (hSlotS s w) (s.claims.sphincs ++ (sPlan s w).duplicates),
    slotRows LeanVM.Guest.Prover.leanPcsStatementCells (hSlotP s w) (s.claims.leanPcs ++ (pPlan s w).duplicates),
    (w.children.map (·.statement.claims.daDigest) ++ [hOwnDa w]).flatMap digestCells,
    w.children.flatMap (fun c => digestCells (statementDigest iv c.statement)),
    w.children.flatMap (fun c => BytecodeClaim.toWords c.freshClaim),
    w.children.flatMap (fun c => c.statement.deferredClaim.toWords),
    (List.range (w.children.length + 1)).map (fun c => markE * gen ^ hW s w c),
    s.deferredClaim.toWords]

/-! ## A claim's cells -/

/-- A leanXMSS claim's cells as the honest prover pushes them (`honestPushes`' `xCells`). -/
abbrev xCells (c : LeanXmssClaim) : List E := Hints.cellsOfBytes c.bytes

/-- A leanSPHINCS claim's cells as the honest prover pushes them (`honestPushes`' `sCells`). -/
abbrev sCells (c : LeanSphincsClaim) : List E := Hints.cellsOfBytes c.bytes

/-- A leanPCS statement's cells as the honest prover pushes them (`honestPushes`' `leanPcsStatementCells`). -/
abbrev pCells (c : LeanPcs.Statement) : List E := LeanVM.Guest.Prover.leanPcsStatementCells c

/-- **The pushed cells of a leanXMSS claim are its five cells.** -/
theorem xCells_toClaim : xCells = (·.toClaim.toList) :=
  funext fun c ↦ (LeanXmssClaim.toList_toClaim c).symm

/-- **The pushed cells of a leanSPHINCS claim are its five cells.** -/
theorem sCells_toClaim : sCells = (·.toClaim.toList) :=
  funext fun c ↦ (LeanSphincsClaim.toList_toClaim c).symm

/-- A claim's cells are five. -/
theorem claimCells_length (c : Claim) : c.toList.length = 5 := by simp

/-! ## A claim table's slots -/

/-- Entry `w·j + i` of a flattened list of `w`-entry lists. -/
theorem getD_flatMap_uniform {α : Type} {f : α → List E} {w : ℕ} :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = w) → ∀ j (hj : j < l.length), ∀ i < w,
      (l.flatMap f).getD (w * j + i) 0 = (f l[j]).getD i 0
  | [], _, j, hj, _, _ => absurd hj (by simp)
  | a :: l, hw, j, hj, i, hi => by
    rw [List.flatMap_cons]
    have ha := hw a List.mem_cons_self
    rcases j with _ | j
    · rw [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ha]; rw [Nat.mul_succ]; omega),
        ha, show w * (j + 1) + i - w = w * j + i by rw [Nat.mul_succ]; omega,
        ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_uniform l (fun b hb => hw b (List.mem_cons_of_mem _ hb)) j
        (by simpa using hj) i hi

section Slots

variable {α : Type} {f : α → List E} {mk : ℕ → E}

theorem length_slotRow {c : List E} (hc : c.length = claimCells) (m : E) : (c ++ [m]).length = slotCells := by
  rw [List.length_append, hc]; rfl

theorem length_slotRows (hf : ∀ a, (f a).length = claimCells) (l : List α) :
    (slotRows f mk l).length = slotCells * l.length := by
  rw [slotRows, List.length_flatMap, List.map_congr_left fun p _ ↦ length_slotRow (hf p.1) (mk p.2),
    List.map_const', List.sum_replicate, List.length_zipIdx, smul_eq_mul, Nat.mul_comm]

/-- A list of claims' cells are five a claim. -/
theorem length_claimRows (hf : ∀ a, (f a).length = claimCells) (l : List α) :
    (l.flatMap f).length = claimCells * l.length := by
  rw [List.length_flatMap, List.map_congr_left fun c _ ↦ hf c, List.map_const',
    List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- **A claim table holds at slot `t`** its claim's cells, then its mark. -/
theorem slotRows_slot (hf : ∀ a, (f a).length = claimCells) {rd : Reader} {p : E} {l : List α}
    (h : ReadsAt rd p (slotRows f mk l)) {t : ℕ} {c : α} (ht : l[t]? = some c) :
    (∀ i < claimCells, LoadHolds rd p (slotCells * t + i) ((f c).getD i 0)) ∧
      LoadHolds rd p (slotCells * t + claimCells) (mk t) := by
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  have hr := readsAt_flatMap_of l.zipIdx (fun a _ ↦ length_slotRow (hf a.1) _) h t (by simpa using htl)
  simp only [List.getElem_zipIdx, Nat.zero_add] at hr
  have hl : (f l[t]).length = claimCells := hf _
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have := hr i (by rw [length_slotRow hl]; exact hi.trans (by decide))
    rw [loadHolds_mul_gen_pow, List.getElem_append_left (by omega)] at this
    rwa [List.getD_eq_getElem _ _ (by omega)]
  · have := hr claimCells (by rw [length_slotRow hl]; decide)
    rw [loadHolds_mul_gen_pow, List.getElem_append_right (by omega)] at this
    simpa [hl] using this

/-- **A claim table holds its first claims' cells** in consecutive slots. -/
theorem slotRows_slotsAt (hf : ∀ a, (f a).length = claimCells) {rd : Reader} {p : E} {A B : List α}
    (h : ReadsAt rd p (slotRows f mk (A ++ B))) : SlotsAt rd p (A.flatMap f) := by
  intro i hi
  have hlen := length_claimRows hf A
  have hj : i / claimCells < A.length := Nat.div_lt_of_lt_mul (hlen ▸ hi)
  have hc : i % claimCells < claimCells := Nat.mod_lt _ (by decide)
  have := (slotRows_slot hf h (t := i / claimCells) (c := A[i / claimCells])
    (by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj])).1 _ hc
  rw [← getD_flatMap_uniform A (fun a _ ↦ hf a) _ hj _ hc,
    Nat.div_add_mod, List.getD_eq_getElem _ _ hi] at this
  exact this

end Slots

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

/-- **A leanPCS statement's five cells hold its `80` bytes.** -/
theorem pCells_bytes (c : LeanPcs.Statement) : cellsBytes (pCells c) = leanPcsStatementBytes c :=
  cellsBytes_cellsOfBytes80 (length_leanPcsStatementBytes c)

/-- **The leanPCS list's digest is its cells'.** -/
theorem leanPcsList_cells (l : List LeanPcs.Statement) :
    claimListDigest leanPcsStatementBytes l =
      keccak256 (cellsBytes (l.flatMap LeanVM.Guest.Prover.leanPcsStatementCells)) :=
  list_cells pCells_bytes l

/-- **A leanPCS statement's cells have zero limbs `2`.** -/
theorem pCells_top (l : List LeanPcs.Statement) :
    ∀ x ∈ l.flatMap LeanVM.Guest.Prover.leanPcsStatementCells, x.limb 2 = 0 := fun x hx ↦ by
  obtain ⟨c, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  simp [LeanVM.Guest.Prover.cellOfBytes, limb_ofLimbs]

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s callees on an honest run

`hm`, `hLmain`: `main`'s honest oracle and words at `fp` (its buffers `hOwn`, then
`exponent_tables`' table).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (Returns bufL)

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
