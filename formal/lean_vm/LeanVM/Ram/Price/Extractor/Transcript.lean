module

public import LeanVM.Ram.Price.Extractor.Transforms
public import LeanVM.Protocol.Extraction.AS.Fast.Preimage

/-!
# Price models: the transcript's dictionary

The models of the transcript's tables in the dictionary (`Protocol/Extraction/AS/Fast/{Keys,
Forward,Replay,Preimage}.lean`) over `N` queries: the keys (`packLanes`, `packState`, `capKey`,
`digestKey`, `tagKey`), the first forward answers (`fwdStepD`, `fwdIndexD`), the replay
(`replayInit`, `replayStep`, `replayD`) and the preimage index (`evalAt`, `preStep`,
`preIndex`, `transcriptIndexD`).

A key has at most `26` limbs (a packed state, `1600` bits, shifted by the tag's `8`), so an
operation on keys costs at most `big` and a dictionary access `dget` or `dset`
(`dictGet_le`, `dictSet_le`).

`replayStep` extends the paths' array with `Array.push`, which the new compiler has no rule for
(`Ram/Rules/CoreArrays.lean`: a push is a list and `ofList`, or a dictionary): its price on an
array of `p` paths is the argument `pushP p`. Through the list it is `pushCopy p = 57·p + 88`,
quadratic over the replay; with the paths in the dictionary (a table keyed by the path's index,
as `tagCap`), a constant.

* `fwdIndexDM_eq`: `fwdIndexD` costs `27353` a query (`2^14.7`), `54` more;
* `replayDM_le`: the replay `47503` a query and its push;
* `preIndexM_eq`: the preimage index `1323565` a path (`2^20.3`): the last block's bytes
  (`blockBytes`, `2^17.8`) and their unpadding on byte lists (`unpadM`, `2^20`);
* **`transcriptIndexDM_le`**: with `pushP p ≤ P` for `1 ≤ p ≤ N`,
  `transcriptIndexD ≤ N·(1371068 + P) + 1334847`, about `2^20.4·N` with a constant push;
  through the list (`transcriptIndexDM_copy_le`) `N·(1371405 + 496·N) + 1334847`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price
open LeanVM.Machine (limbs)

@[expose] public section

/-! ## Keys -/

/-- An operation on numbers of at most `27` limbs (an `or`'s three, a product's by `2^64`). -/
def big : ℕ := 2 * fetch + 3 * 27 + put

/-- The dictionary's value at a key of at most `27` limbs (`Price.dictGet`). -/
def dget : ℕ := fetch + (2 * 27 + 1 + A) + (27 + A) + put

/-- The dictionary's key of at most `27` limbs set (`Price.dictSet`). -/
def dset : ℕ := 2 * fetch + (2 * 27 + 1 + A) + (27 + A) + put

theorem dictGet_le {k : ℕ} (h : limbs (k + 1) ≤ 27) : Price.dictGet k ≤ dget := by
  unfold Price.dictGet Price.dictCell dget
  omega

theorem dictSet_le {k : ℕ} (h : limbs (k + 1) ≤ 27) : Price.dictSet k ≤ dset := by
  unfold Price.dictSet Price.dictCell dset
  omega

/-- `packLanes l` on `n` lanes. -/
def packLanesM : ℕ → ℕ
  | 0 => case + body
  | n + 1 => packLanesM n + case + fields 2 + call 1 + 2 * big + body

/-- `packState s`: the vector's list, its `25` lanes packed. -/
def packStateM : ℕ := arrToList 25 + call 1 + packLanesM 25 + body

/-- `tagKey t k`: the shift, the `or`. -/
def tagKeyM : ℕ := 2 * big + body

/-- `capKey s`: the packed state, shifted. -/
def capKeyM : ℕ := call 1 + packStateM + big + body

/-- `digestKey d len`: the digest's `4` lanes, the length shifted above. -/
def digestKeyM : ℕ := arrToList 4 + call 1 + packLanesM 4 + 2 * big + body

/-- A state's key in a table: `tagKey t (packState x)`. -/
def keyM : ℕ := call 1 + packStateM + call 2 + tagKeyM

/-- A capacity's key in a table: `tagKey t (capKey x)`. -/
def capKeyKeyM : ℕ := call 1 + capKeyM + call 2 + tagKeyM

/-! ## The first forward answers -/

/-- `fwdStepD d q`, the forward branch: the key twice, the test, the answer packed, the set. -/
def fwdStepDM : ℕ :=
  2 * case + fields 2 + fields 1 + 2 * keyM + dget + big + case + call 1 + packStateM + big + dset +
    body

/-- `fwdIndexD qs d` on `n` queries. -/
def fwdIndexDM : ℕ → ℕ
  | 0 => case + body
  | n + 1 => fwdIndexDM n + case + fields 2 + 2 * call 2 + fwdStepDM + body

/-! ## The replay -/

/-- `Node.root`: two zero states. -/
def rootM : ℕ := 2 * arrReplicate 25 + ctor 4

/-- `nodeAt ns i`: the entry in bounds, or the root. -/
def nodeAtM : ℕ := arrSize + word + case + arrGet + ctor 1 + rootM + case + fields 1 + call 2 + body

/-- `replayStep d ns q`, the forward branch with a new path (the dearer): the edge's marks, the
capacity's path, the new path pushed (`pushP` on the array). -/
def replayStepM (pushP : ℕ) : ℕ :=
  2 * case + fields 2 + fields 1 + keyM + dget + big + case + capKeyKeyM + dget + letIn + 2 * keyM +
    2 * dset + letIn + big + case + capKeyKeyM + arrSize + word + dset + pushP + call 2 + nodeAtM +
    field + 3 * word + ctor 4 + ctor 2 + body

/-- `replayD qs d ns` on `n` queries from `p` paths: at most one path a query. -/
def replayDM (pushP : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => case + ctor 2 + body
  | n + 1, p => replayDM pushP n (p + 1) + 2 * (case + fields 2 + call 3) + replayStepM (pushP p) +
      body

/-- `replayInit d`: the root's capacity marked, the array of the root. -/
def replayInitM : ℕ :=
  rootM + field + capKeyKeyM + dset + rootM + arrOfList 1 + ctor 2 + body

/-- `Array.push` through the list: the array's list, the list's array. -/
def pushCopy (p : ℕ) : ℕ := arrToList p + loop p 0 + arrOfList (p + 1)

/-! ## The preimage index -/

/-- `wordBytes w`: `8` shifts. -/
def wordBytesM : ℕ := range 8 + loop 8 (4 * word) + call 1 + body

/-- `blockBytes s x`: `17` lanes' `xor`, `8` bytes each, appended. -/
def blockBytesM : ℕ :=
  range 17 + loop 17 (2 * (call 2 + arrGet) + word + call 1 + wordBytesM + loop 8 0) + body

/-- `keccakUnpaddedFast` on one block: `stripPad` (two reversals, the zeros dropped),
`keccakPadded` (the length, `take`, `drop`, `padBlock`'s append, zeros and two `modify`s), the
comparison: at most `14` passes over the `136` bytes. -/
def unpadM : ℕ := 14 * loop 136 (2 * word + 2 * case) + 6 * word + 2 * case + body

/-- `evalAt ns L i`: the node, its parent's, the block's bytes unpadded, the digest. -/
def evalAtM : ℕ :=
  2 * (call 2 + nodeAtM) + 2 * letIn + 4 * word + case + field + call 2 + blockBytesM + call 1 +
    unpadM + 2 * case + fields 1 + loop 136 0 + 4 * word + case + 4 * arrGet + arrOfList 4 +
    ctor 2 + ctor 1 + lam + body

/-- `preStep ns L i d`: the evaluation, its key, the code set. -/
def preStepM : ℕ :=
  call 3 + evalAtM + 2 * case + fields 2 + call 2 + digestKeyM + call 2 + tagKeyM + letIn + dget +
    big + case + word + dset + body

/-- `preIndex ns L n d`: paths `n - 1, …, 0`. -/
def preIndexM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => preIndexM n + natCase + 2 * call 4 + preStepM + body

/-- `transcriptIndexD T L d` on `N` queries: the replay from the root, at most `N + 1` paths
indexed. -/
def transcriptIndexDM (pushP : ℕ → ℕ) (N : ℕ) : ℕ :=
  call 1 + replayInitM + 2 * (case + fields 2) + call 3 + replayDM pushP N 1 + call 4 + arrSize +
    preIndexM (N + 1) + ctor 2 + body

/-! ## Bounds -/

theorem fwdStepDM_eq : fwdStepDM = 27185 := by decide

/-- **The first forward answers**: `27353` a query. -/
theorem fwdIndexDM_eq : ∀ n, fwdIndexDM n = 27353 * n + 54
  | 0 => by simp only [fwdIndexDM]; price_norm
  | n + 1 => by
    rw [fwdIndexDM, fwdIndexDM_eq n, fwdStepDM_eq]
    price_norm
    ring

set_option maxRecDepth 10000 in
theorem replayStepM_eq (P : ℕ) : replayStepM P = P + 47258 := by
  have e : replayStepM P = P + replayStepM 0 := by unfold replayStepM; omega
  have h0 : replayStepM 0 = 47258 := by decide
  omega

/-- **The replay**: `47503` a query and the push, from `p` paths. -/
theorem replayDM_le {pushP : ℕ → ℕ} {P : ℕ} : ∀ n p, (∀ q, p ≤ q → q < p + n → pushP q ≤ P) →
    replayDM pushP n p ≤ n * (47503 + P) + 91
  | 0, _, _ => by simp only [replayDM]; price_norm; omega
  | n + 1, p, h => by
    have ih := replayDM_le n (p + 1) fun q h1 h2 ↦ h q (by omega) (by omega)
    have := h p le_rfl (by omega)
    rw [replayDM, replayStepM_eq]
    price_norm
    nlinarith

theorem preStepM_eq : preStepM = 1323317 := by decide

/-- **The preimage index**: `1323565` a path (`unpadM`'s byte lists, about `2^20`). -/
theorem preIndexM_eq : ∀ n, preIndexM n = 1323565 * n + 110
  | 0 => by simp only [preIndexM]; price_norm
  | n + 1 => by
    rw [preIndexM, preIndexM_eq n, preStepM_eq]
    price_norm
    ring

theorem replayInitM_eq : replayInitM = 10739 := by decide

/-- **The transcript's dictionary** on `N` queries, a push at most `P`: `O(N)`. -/
theorem transcriptIndexDM_le {pushP : ℕ → ℕ} {P N : ℕ} (hP : ∀ p, 1 ≤ p → p ≤ N → pushP p ≤ P) :
    transcriptIndexDM pushP N ≤ N * (1371068 + P) + 1334847 := by
  have h := replayDM_le N 1 fun q h1 h2 ↦ hP q h1 (by omega)
  unfold transcriptIndexDM
  rw [preIndexM_eq, replayInitM_eq]
  price_norm
  nlinarith

theorem pushCopy_eq (p : ℕ) : pushCopy p = 496 * p + 337 := by
  unfold pushCopy
  price_norm
  ring

/-- With the push through the list, the replay is quadratic. -/
theorem transcriptIndexDM_copy_le (N : ℕ) :
    transcriptIndexDM pushCopy N ≤ N * (1371405 + 496 * N) + 1334847 := by
  have := transcriptIndexDM_le (pushP := pushCopy) (P := 496 * N + 337) (N := N)
    fun p _ hp ↦ by rw [pushCopy_eq]; omega
  nlinarith

/-! ## The models under the functions' names, for the link `f.price ≤ f.priceModel` -/

abbrev _root_.LeanVM.Extraction.AS.Direct.fwdIndexD.priceModel := @fwdIndexDM
abbrev _root_.LeanVM.Extraction.AS.Direct.replayStep.priceModel := @replayStepM
abbrev _root_.LeanVM.Extraction.AS.Direct.replayD.priceModel := @replayDM
abbrev _root_.LeanVM.Extraction.AS.Direct.preIndex.priceModel := @preIndexM
abbrev _root_.LeanVM.Extraction.AS.Direct.transcriptIndexD.priceModel := @transcriptIndexDM

end

end LeanVM.Ram.Price.Ext
