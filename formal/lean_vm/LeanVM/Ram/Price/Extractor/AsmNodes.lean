module

public import LeanVM.Ram.Price.Extractor.AsmSponge
public import LeanVM.Protocol.Extraction.AS.Fast.Nodes

/-!
# Price models: the replay's paths and the preimage index

The models (`AsmKit.lean`) of `AS/Fast/Nodes.lean`: a path's entries (`nodeKey`, `nodeD`,
`writeNode`), the replay (`replayStepN`, `replayInitN`, `replayN`), the index (`pathBytesN`,
`evalAtN`, `preStepN`, `preIndexN`, `preimageInN`) and `transcriptIndexN`, with `blockBytes`.

* A path read (`nodeDM`) unpacks both its states, and `pathBytesN` reads its path five times per
  ancestor: `pathBytesM k`, `k` ancestors, about `k·2^19.3`. A lookup of `len` bytes walks at
  most `len / 136 + 1` of them (the path's length is `136` per ancestor, at most `len + 136`).
* **`transcriptIndexM_le`**: `2^20.6` per query and `2^20.6`, the replay and the index of `N`
  queries' at most `N + 1` paths (`replayN_paths_le`), each path unpadded (`gUnpad = 2^20`)
  once (`nodes_eq`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## Paths as entries -/

/-- `nodeKey j f`. -/
def nodeKeyM : ℕ := call 2 + 2 * num + gTagKey + body

/-- `nodeD d j`: four entries, two states unpacked. -/
def nodeDM : ℕ := call 2 + 4 * (nodeKeyM + dget) + 2 * gUnpack + ctor 4 + body

/-- `writeNode d j out inp parent len`: four entries. -/
def writeNodeM : ℕ := call 6 + 4 * (nodeKeyM + dset) + body

/-- `blockBytes s x`: per rate lane, two lanes, the `xor`, its bytes appended. -/
def blockBytesM : ℕ := call 2 + range 17 + loop 17 (2 * laneM + word + wordBytesM + nth 8) + body

/-! ## The replay -/

/-- A forward query: its input looked up, its capacity's path, both edges recorded, and a new
path written. -/
def fwdBranchM : ℕ :=
  gPack + gTagKey + dget + num + case + gCapKey + gTagKey + dget + letIn +
    2 * (gPack + gTagKey + dset) + letIn + num + case + num + nodeKeyM + dget + letIn +
    gCapKey + gTagKey + num + dset + 2 * gPack + 3 * num + writeNodeM + ctor 2

/-- An inverse query: its output looked up, both edges recorded. -/
def invBranchM : ℕ := gPack + gTagKey + dget + num + case + 2 * (gPack + gTagKey + dset) + ctor 2

/-- `replayStepN d n q`. -/
def replayStepM : ℕ := call 3 + 2 * opt + max fwdBranchM invBranchM + body

/-- `replayInitN d`: the root's state, its capacity's key, the entry. -/
def replayInitM : ℕ := call 1 + arrReplicate 25 + gCapKey + gTagKey + dset + ctor 2 + body

/-- `replayN T d n` on `N` queries. -/
def replayM : ℕ → ℕ
  | 0 => opt + ctor 2 + body
  | N + 1 => replayM N + (2 * opt + call 3 + replayStepM + call 3 + body)

/-! ## The index -/

/-- `pathBytesN d i acc` over `k` ancestors: per ancestor, the path read five times, its block
prepended. -/
def pathBytesM : ℕ → ℕ
  | 0 => call 3 + nodeDM + num + case + body
  | k + 1 => pathBytesM k +
      (5 * nodeDM + num + case + call 2 + blockBytesM + nth 136 + call 3 + body)

/-- `evalAtN d L i`: the path and its parent read, the block unpadded, the digest. -/
def evalAtM : ℕ :=
  call 3 + nodeDM + letIn + 4 * num + case + nodeDM + call 2 + blockBytesM + gUnpad + opt +
    nth 136 + 3 * num + case + 4 * get + arrOfList 4 + ctor 2 + ctor 1 + body

/-- `preStepN L i d`. -/
def preStepM : ℕ := call 3 + evalAtM + opt + gDigestKey + gTagKey + letIn + dget + num + case +
  num + dset + body

/-- `preIndexN L n d` over `n` paths. -/
def preIndexM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => preIndexM n + (natCase + call 3 + preStepM + call 3 + body)

/-- `preimageInN d dg len`: the entry, the path's bytes, `len` of them. -/
def preimageInM (len : ℕ) : ℕ :=
  call 3 + gDigestKey + gTagKey + dget + letIn + 2 * num + case + call 3 +
    pathBytesM (len / 136 + 1) + nth len + ctor 1 + body

/-- `transcriptIndexN T L d` on `N` queries, `P` paths. -/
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
    k * (5 * nodeDM + num + case + call 2 + blockBytesM + nth 136 + call 3 + body) +
      (call 3 + nodeDM + num + case + body) :=
  rec_eq (fun _ ↦ rfl) _

theorem preIndexM_mono {n n' : ℕ} (h : n ≤ n') : preIndexM n ≤ preIndexM n' := by
  rw [preIndexM_eq n, preIndexM_eq n']
  have := Nat.mul_le_mul_right (natCase + call 3 + preStepM + call 3 + body) h
  omega

/-! ## The paths' count -/

open LeanVM.Extraction.AS.Direct Common LeanVM.Semantics in
/-- The replay writes at most one path a query. -/
theorem replayN_paths_le : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) (d : Dict)
    (n : ℕ),
    (replayN T d n).2 ≤ n + T.length
  | [], _, _ => le_rfl
  | q :: T, d, n => by
    have hs : (replayStepN d n q).2 ≤ n + 1 := by
      obtain ⟨q, z⟩ := q
      cases q <;> simp only [replayStepN] <;> split_ifs <;> simp
    rw [replayN, List.length_cons]
    rcases h : replayStepN d n q with ⟨d', n'⟩
    rw [h] at hs
    have := replayN_paths_le T d' n'
    dsimp only at hs ⊢
    omega

/-- A query's price in the index: its replay step, its path's index step. -/
def perQueryM : ℕ :=
  (2 * opt + call 3 + replayStepM + call 3 + body) + (natCase + call 3 + preStepM + call 3 + body)

/-- The index's price but its queries'. -/
def indexBaseM : ℕ :=
  call 3 + replayInitM + opt + call 3 + (opt + ctor 2 + body) + opt + call 3 +
    (natCase + call 3 + preStepM + call 3 + body) + (natCase + body) + body

/-- **The transcript's index**, `N` queries, at most `N + 1` paths (`replayN_paths_le`). -/
theorem transcriptIndexM_le (N P : ℕ) (hP : P ≤ N + 1) :
    transcriptIndexM N P ≤ N * perQueryM + indexBaseM := by
  have h := preIndexM_mono hP
  rw [preIndexM_eq (N + 1)] at h
  unfold transcriptIndexM perQueryM indexBaseM
  rw [replayM_eq]
  ring_nf at h ⊢
  omega

/-- The models at `A = 3`: a path read `2^16`, a query `2^20.6` (its path unpadded,
`gUnpad = 2^20`), an ancestor walked `2^19.3`. -/
theorem nodes_eq : nodeDM = 67575 ∧ perQueryM = 1564406 ∧ indexBaseM = 1503289 ∧
    pathBytesM 1 - pathBytesM 0 = 634057 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext
