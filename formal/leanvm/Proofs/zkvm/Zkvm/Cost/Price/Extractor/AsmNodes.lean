module

public import Zkvm.Cost.Price.Extractor.AsmSponge
public import Zkvm.Extraction.AgreementSet.Fast.Preimage
public import Isa.Semantics.Lemmas
public import Zkvm.FiatShamir.WithHash

/-!
# Price models: the replay's paths and the preimage index

The models (`AsmKit.lean`) of `AgreementSet/Fast/{Block,Replay,Preimage}.lean`: a path's entries
(`nodeKey`, `writeNode`), the replay (`replayStepD`, `replayInitD`, `replayD`), a block read off
two packed states (`laneOf`, `blockBytesP`, `topLane`, `topByte`, `topLen`, `unpadLenP`), the
index (`pathBytesD`, `evalAtD`, `preStepD`, `preIndexD`, `preimageInD`) and
`transcriptIndexD`. No state is unpacked: a number of at most `keyLimbs` limbs costs `bigOp` an
operation, `bigMod l` a remainder by a number of `l` limbs.

* `pathBytesM k`: `k` ancestors, each read once (three entries) and its block's bytes off the
  packed states (`blockBytesPM`). A lookup of `len` bytes walks at most `len / 136 + 1` of them
  (the path's length is `136` per ancestor, at most `len + 136`).
* `evalAtM`: four entries, the block unpadded on its number (`unpadLenPM`: a scan of `17` lanes,
  then `8` bytes), no list of bytes.
* **`transcriptIndexM_le`**: `perQueryM` per query and `indexBaseM`, the replay and the index of
  `N` queries' at most `N + 1` paths (`replayD_paths_le`), each path unpadded once (`nodes_eq`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## Numbers of a state's size -/

/-- An operation on numbers of at most `keyLimbs` limbs: both fetched, at most `keyLimbs` limb
operations (`Op.price`), put. -/
def bigOp : ℕ := 2 * fetch + keyLimbs + put

/-- A remainder of a number of at most `keyLimbs` limbs by one of `l`: the quotient and the
product, at most `keyLimbs·l` limb operations each, the difference (`Op.price`). -/
def bigMod (l : ℕ) : ℕ := 2 * fetch + 2 * keyLimbs * l + keyLimbs + put

/-- `laneOf n i`: the shift, the low `64` bits (a remainder by `2^64`, two limbs). -/
def laneOfM : ℕ := call 2 + word + bigOp + bigMod 2 + body

/-! ## Paths as entries -/

/-- `nodeKey j f`. -/
def nodeKeyM : ℕ := call 2 + 2 * num + gTagKey + body

/-- An entry of a path read. -/
def entryM : ℕ := nodeKeyM + dget

/-- `writeNode d j out inp parent len`: four entries. -/
def writeNodeM : ℕ := call 6 + 4 * (nodeKeyM + dset) + body

/-- `blockBytesP s x`: the `xor`, per rate lane its word and its bytes appended. -/
def blockBytesPM : ℕ :=
  call 2 + bigOp + letIn + range 17 + loop 17 (lam + laneOfM + wordBytesM + nth 8) + body

/-! ## The replay -/

/-- A forward query: its input looked up, its capacity's path, both edges recorded, and a new
path written. -/
def fwdBranchM : ℕ :=
  gPack + gTagKey + dget + num + case + gCapKey + gTagKey + dget + letIn +
    2 * (gPack + gTagKey + dset) + letIn + num + case + num + nodeKeyM + dget + letIn +
    gCapKey + gTagKey + num + dset + 2 * gPack + 3 * num + writeNodeM + ctor 2

/-- An inverse query: its output looked up, both edges recorded. -/
def invBranchM : ℕ := gPack + gTagKey + dget + num + case + 2 * (gPack + gTagKey + dset) + ctor 2

/-- `replayStepD d n q`. -/
def replayStepM : ℕ := call 3 + 2 * opt + max fwdBranchM invBranchM + body

/-- `replayInitD d`: the root's state, its capacity's key, the entry. -/
def replayInitM : ℕ := call 1 + arrReplicate 25 + gCapKey + gTagKey + dset + ctor 2 + body

/-- `replayD T d n` on `N` queries. -/
def replayM : ℕ → ℕ
  | 0 => opt + ctor 2 + body
  | N + 1 => replayM N + (2 * opt + call 3 + replayStepM + call 3 + body)

/-! ## Unpadding a block -/

/-- `topLane V n`, `n` rounds: a shift, a test. -/
def topLaneM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => topLaneM n + (natCase + word + bigOp + num + case + call 2 + ctor 1 + body)

/-- `topByte u n`, `n` rounds: a shift, a test. -/
def topByteM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => topByteM n + (natCase + word + bigOp + num + case + call 2 + ctor 1 + body)

/-- `topLen V`: the lane, its shift, its byte, the length. -/
def topLenM : ℕ :=
  call 1 + call 2 + topLaneM 17 + opt + word + bigOp + call 2 + topByteM 8 + opt + 2 * word +
    ctor 1 + body

/-- `unpadLenP s x`: the block's number (a remainder by `2^1088`, `18` limbs), its top bit, the
rest scanned. -/
def unpadLenPM : ℕ :=
  call 2 + 2 * bigOp + bigMod 18 + letIn + bigOp + num + case + 2 * bigOp + bigMod 18 + call 1 +
    topLenM + body

/-! ## The index -/

/-- `pathBytesD d i acc` over `k` ancestors: per ancestor its parent read, its block's states
read and the block prepended. -/
def pathBytesM : ℕ → ℕ
  | 0 => call 3 + entryM + letIn + num + case + body
  | k + 1 => pathBytesM k +
      (entryM + letIn + num + case + 2 * entryM + call 2 + blockBytesPM + nth 136 + call 3 + body)

/-- `evalAtD d L i`: the path's parent and length, its block unpadded off the packed states, the
digest's four lanes. -/
def evalAtM : ℕ :=
  call 3 + 2 * (entryM + letIn) + 4 * num + case + 2 * entryM + call 2 + unpadLenPM + opt +
    3 * num + case + entryM + letIn + 4 * (call 2 + laneOfM) + arrOfList 4 + ctor 2 + ctor 1 +
    body

/-- `preStepD L i d`. -/
def preStepM : ℕ := call 3 + evalAtM + opt + gDigestKey + gTagKey + letIn + dget + num + case +
  num + dset + body

/-- `preIndexD L n d` over `n` paths. -/
def preIndexM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => preIndexM n + (natCase + call 3 + preStepM + call 3 + body)

/-- `preimageInD d dg len`: the entry, the path's bytes, `len` of them. -/
def preimageInM (len : ℕ) : ℕ :=
  call 3 + gDigestKey + gTagKey + dget + letIn + 2 * num + case + call 3 +
    pathBytesM (len / 136 + 1) + nth len + ctor 1 + body

/-- `transcriptIndexD T L d` on `N` queries, `P` paths. -/
def transcriptIndexM (N P : ℕ) : ℕ :=
  call 3 + replayInitM + opt + call 3 + replayM N + opt + call 3 + preIndexM P + body

/-! ## Closed forms -/

theorem replayM_eq (N : ℕ) :
    replayM N = N * (2 * opt + call 3 + replayStepM + call 3 + body) + (opt + ctor 2 + body) :=
  rec_eq (fun _ ↦ rfl) _

theorem preIndexM_eq (n : ℕ) :
    preIndexM n = n * (natCase + call 3 + preStepM + call 3 + body) + (natCase + body) :=
  rec_eq (fun _ ↦ rfl) _

theorem pathBytesM_eq (k : ℕ) : pathBytesM k =
    k * (entryM + letIn + num + case + 2 * entryM + call 2 + blockBytesPM + nth 136 + call 3 +
      body) + (call 3 + entryM + letIn + num + case + body) :=
  rec_eq (fun _ ↦ rfl) _

theorem preIndexM_mono {n n' : ℕ} (h : n ≤ n') : preIndexM n ≤ preIndexM n' := by
  rw [preIndexM_eq n, preIndexM_eq n']
  have := Nat.mul_le_mul_right (natCase + call 3 + preStepM + call 3 + body) h
  omega

/-! ## The paths' count -/

open LeanVM.Extraction.AgreementSet.Direct Common LeanVM.Semantics in
/-- The replay writes at most one path a query. -/
theorem replayD_paths_le : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) (d : Dict)
    (n : ℕ), (replayD T d n).2 ≤ n + T.length
  | [], _, _ => le_rfl
  | q :: T, d, n => by
    have hs : (replayStepD d n q).2 ≤ n + 1 := by
      obtain ⟨q, z⟩ := q
      cases q <;> simp only [replayStepD] <;> split_ifs <;> simp
    rw [replayD, List.length_cons]
    rcases h : replayStepD d n q with ⟨d', n'⟩
    rw [h] at hs
    have := replayD_paths_le T d' n'
    dsimp only at hs ⊢
    omega

/-- A query's price in the index: its replay step, its path's index step. -/
def perQueryM : ℕ :=
  (2 * opt + call 3 + replayStepM + call 3 + body) + (natCase + call 3 + preStepM + call 3 + body)

/-- The index's price but its queries'. -/
def indexBaseM : ℕ :=
  call 3 + replayInitM + opt + call 3 + (opt + ctor 2 + body) + opt + call 3 +
    (natCase + call 3 + preStepM + call 3 + body) + (natCase + body) + body

/-- **The transcript's index**, `N` queries, at most `N + 1` paths (`replayD_paths_le`). -/
theorem transcriptIndexM_le (N P : ℕ) (hP : P ≤ N + 1) :
    transcriptIndexM N P ≤ N * perQueryM + indexBaseM := by
  have h := preIndexM_mono hP
  rw [preIndexM_eq (N + 1)] at h
  unfold transcriptIndexM perQueryM indexBaseM
  rw [replayM_eq]
  ring_nf at h ⊢
  omega

/-- The models at `A = 3`: a block unpadded `2^13.4`, a query `2^16.6`, an ancestor walked
`2^18.2` (its block's `136` bytes as a list). -/
theorem nodes_eq : unpadLenPM = 10642 ∧ perQueryM = 98841 ∧ indexBaseM = 37724 ∧
    pathBytesM 1 - pathBytesM 0 = 301610 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
