module

public import LeanVM.Ram.Price.Extractor.Transforms
public import LeanVM.Protocol.Extraction.AS.Fast.Nodes

/-!
# Price models: the transcript's dictionary

The models of the transcript's tables in the dictionary (`Protocol/Extraction/AS/Fast/{Keys,
Forward,Nodes}.lean`) over `N` queries: the keys (`packLanes`, `tagKey`, `capKey`, `digestKey`,
`nodeKey`), the first forward answers (`fwdStepD`, `fwdIndexD`), the replay with its paths in the
dictionary (`replayInitN`, `replayStepN`, `replayN`, the paths' fields `nodeD`, `writeNode`), the
preimage index (`evalAtN`, `preStepN`, `preIndexN`) and its lookup (`preimageInN`, walking a
path's parents in `pathBytesN`).

A key or a value of the dictionary has at most `27` limbs (a packed state, `1600` bits, shifted
by the tag's `8`; a path's length; a count of paths), so an operation on them costs at most `big`
and a dictionary access `dgetT` or `dsetT` (`dictGetT_le`, `dictSetT_le`). A list function on `n`
elements costs at most `listM n`, `cell` a round (`List.length`, `++`, `take`, `drop`, `reverse`,
`replicate`, `beq`, `modify`'s walk). A model mirrors the code's dearest branch.

* `fwdIndexDM_eq`: the first forward answers, `28841` a query;
* `replayNM_eq`: the replay, `71135` a query;
* `preIndexNM_eq`: the preimage index, `1083860` a path, mostly the block's bytes and their
  unpadding on byte lists (`blockBytesTM`, `unpadM`);
* **`transcriptIndexNM_eq`**: `transcriptIndexN` on `N` queries, `1154995·N + 1094872`;
* `preimageInNM_eq`: a lookup, `466810` a block of its path, `310` a byte of its message and
  `45477`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price
open LeanVM.Machine (limbs)
open LeanVM.Protocol.KeccakHash (rate)

@[expose] public section

/-! ## Keys and values -/

/-- An operation on numbers of at most `27` limbs: an `or`'s three, a product's of at most
`81` limbs. -/
def big : ℕ := 2 * fetch + 3 * 27 + put

/-- The dictionary's value at a key of at most `27` limbs (`Price.dictGet`). -/
def dgetT : ℕ := fetch + (2 * 27 + 1 + A) + (27 + A) + put

/-- The dictionary's key of at most `27` limbs set (`Price.dictSet`). -/
def dsetT : ℕ := 2 * fetch + (2 * 27 + 1 + A) + (27 + A) + put

theorem dictGetT_le {k : ℕ} (h : limbs (k + 1) ≤ 27) : Price.dictGet k ≤ dgetT := by
  unfold Price.dictGet Price.dictCell dgetT
  omega

theorem dictSetT_le {k : ℕ} (h : limbs (k + 1) ≤ 27) : Price.dictSet k ≤ dsetT := by
  unfold Price.dictSet Price.dictCell dsetT
  omega

/-- `packLanes l` on `n` lanes: per lane `2^64`, the product and the sum. -/
def packLanesM : ℕ → ℕ
  | 0 => case + body
  | n + 1 => packLanesM n + word + 2 * big + call 1 + fields 2 + case + body

/-- `packState s`, inline: the vector's list, its `25` lanes packed. -/
def packStateM : ℕ := arrToList 25 + packLanesM 25 + call 1

/-- `tagKey t k`: the shift, the `or`. -/
def tagKeyM : ℕ := 2 * big + body

/-- A state's key in a table, `tagKey t (packState x)`. -/
def keyM : ℕ := packStateM + tagKeyM + call 2

/-- `capKey s`: the packed state, shifted. -/
def capKeyM : ℕ := packStateM + word + big + body

/-- A capacity's key in a table, `tagKey t (capKey x)`. -/
def capTagM : ℕ := capKeyM + call 1 + tagKeyM + call 2

/-- `digestKey d len`: the length shifted, the digest's `4` lanes packed, the `or`. -/
def digestKeyM : ℕ := word + 2 * big + arrToList 4 + packLanesM 4 + call 1 + body

/-- `nodeKey j f`: `4·j + f`, tagged. -/
def nodeKeyTM : ℕ := 2 * big + tagKeyM + call 2 + body

/-- `laneOf n i`: the shift, the mask. -/
def laneOfM : ℕ := word + 2 * big + body

/-- `unpackState n`: `25` lanes. -/
def unpackStateM : ℕ := ofFn 25 (laneOfM + call 2 + body) + body

/-- `nodeD d j`: four fields read, two states unpacked. -/
def nodeDTM : ℕ :=
  4 * (nodeKeyTM + call 2 + dgetT) + 2 * (unpackStateM + call 1) + ctor 4 + 4 * letIn + body

/-- `writeNode d j …`: four fields set. -/
def writeNodeTM : ℕ := 4 * (nodeKeyTM + call 2 + dsetT) + 3 * letIn + body

/-- `Node.root`: two zero states. -/
def rootTM : ℕ := 2 * arrReplicate 25 + ctor 4 + body

/-! ## Lists -/

/-- A round of a list function: the dispatch, a cell, the recursive call, two index
operations. -/
def cell : ℕ := 2 * word + call 3 + ctor 2 + 2 * fields 2 + 3 * case + letIn + body

/-- A list function on `n` elements. -/
def listM (n : ℕ) : ℕ := n * cell + cell

/-- `List.dropWhile` on `n` elements, the predicate a word's test. -/
def dropWhileM (n : ℕ) : ℕ := n * (word + body + apply 1 + cell) + cell

/-- `List.modifyHead` with a word's function. -/
def modHeadM : ℕ := word + 2 * body + apply 1 + ctor 2 + fields 2 + case

/-- `List.modify`'s walk to entry `n`, then `modifyHead`. -/
def modifyM (n : ℕ) : ℕ := listM n + closure 0 + modHeadM + call 2 + body + apply 1

/-! ## The first forward answers -/

/-- `fwdStepD d q`, the forward branch: the key twice, the test, the answer packed, the set. -/
def fwdStepDM : ℕ :=
  2 * keyM + dgetT + 2 * big + letIn + packStateM + dsetT + 3 * case + fields 1 + fields 2 + body

/-- `fwdIndexD qs d` on `n` queries. -/
def fwdIndexDM : ℕ → ℕ
  | 0 => case + body
  | n + 1 => fwdIndexDM n + fwdStepDM + 2 * call 2 + fields 2 + case + body

/-! ## The replay -/

/-- `replayStepN d n q`, a forward query extending a path (the dearest branch): the edge's
marks, its capacity's path and length, the new path written. -/
def replayStepNM : ℕ :=
  3 * keyM + 3 * dgetT + 3 * dsetT + 2 * capTagM + 7 * big + 2 * packStateM + nodeKeyTM +
    call 2 + writeNodeTM + call 6 + ctor 2 + 6 * letIn + 4 * case + fields 1 + fields 2 + body

/-- `replayN qs d n` on `k` queries. -/
def replayNM : ℕ → ℕ
  | 0 => ctor 2 + case + body
  | k + 1 => replayNM k + replayStepNM + 2 * call 3 + 2 * fields 2 + 2 * case + body

/-- `replayInitN d`: the root's capacity marked. -/
def replayInitNM : ℕ := rootTM + call 0 + field + capKeyM + call 1 + tagKeyM + call 2 + dsetT +
  ctor 2 + letIn + body

/-! ## The preimage index -/

/-- `wordBytes w`: `8` shifts. -/
def wordBytesTM : ℕ :=
  closure cap + (8 * step + word + case + body) + call 2 + (8 * (5 * word + body + step) + case +
    body) + call 2 + body

/-- `blockBytes s x`: `17` lanes' `xor`, `8` bytes each, flattened. -/
def blockBytesTM : ℕ :=
  closure cap + (17 * step + word + case + body) + call 2 +
    (17 * (2 * arrGet + word + wordBytesTM + call 1 + body + step) + case + body) + call 2 +
    (17 * (call 1 + listM 8 + call 2 + fields 2 + case + body) + case + body) + call 1 + body

/-- `stripPad` on `rate` bytes, both branches. -/
def stripM : ℕ :=
  3 * listM rate + 4 * call 2 + word + closure 0 + dropWhileM rate + call 2 + listM 1 + 2 * case +
    fields 2 + body

/-- `padBlock` on at most `rate` bytes. -/
def padBlockTM : ℕ :=
  2 * closure 0 + 2 * word + 2 * (listM rate + call 1) + 2 * (listM rate + call 2) +
    2 * (modifyM rate + call 3) + body

/-- `keccakPadded` on at most `rate` bytes. -/
def paddedM : ℕ :=
  2 * (listM rate + call 1) + 4 * word + 2 * (listM rate + call 2) + padBlockTM + call 1 +
    listM rate + call 2 + body

/-- `keccakUnpaddedFast` on a block: strip, pad back, compare. -/
def unpadM : ℕ := stripM + call 1 + paddedM + call 1 + listM rate + call 2 + ctor 1 + case + letIn +
  body

/-- `evalAtN d L i`: the path and its parent, the block's bytes unpadded, the digest. -/
def evalAtNM : ℕ :=
  nodeDTM + call 2 + field + big + (field + word + big + case) + case + (field + nodeDTM + call 2 +
    2 * field + blockBytesTM + call 2 + unpadM + call 1 + letIn + (field + 3 * big + listM rate +
    call 1 + case + (field + 2 * big + listM rate + call 1 + 4 * (field + arrGet) + 4 * ctor 2 +
    arrOfList 4 + ctor 2 + ctor 1) + case + fields 1) + case) + case + letIn + body

/-- `preStepN L i d`: the evaluation, its key, the code set. -/
def preStepNM : ℕ :=
  evalAtNM + call 3 + (digestKeyM + call 2 + tagKeyM + call 2 + dgetT + big + letIn + big + case +
    dsetT + letIn + fields 2) + case + fields 1 + case + body

/-- `preIndexN L n d`: paths `n - 1, …, 0`. -/
def preIndexNM : ℕ → ℕ
  | 0 => word + case + body
  | n + 1 => preIndexNM n + 2 * big + preStepNM + 2 * call 3 + letIn + case + body

/-- `transcriptIndexN T L d` on `N` queries: the replay from the root, at most `N + 1` paths
indexed. -/
def transcriptIndexNM (N : ℕ) : ℕ :=
  replayInitNM + call 1 + replayNM N + call 3 + preIndexNM (N + 1) + call 3 + 2 * fields 2 +
    2 * case + body

/-! ## The preimage lookup -/

/-- A block of `pathBytesN`'s walk: the path and its parent read, the block's bytes prepended. -/
def pathStepM : ℕ :=
  5 * (nodeDTM + call 2) + 5 * field + big + 5 * letIn + blockBytesTM + listM rate + 2 * call 2 +
    call 3 + case + body

/-- The walk's root: the path read, its parent tested. -/
def pathBaseM : ℕ := nodeDTM + call 2 + field + big + letIn + case + body

/-- `preimageInN d dg len`, a path of `B` blocks: the key, the walk, the message's `len`
bytes. -/
def preimageInNM (B len : ℕ) : ℕ :=
  digestKeyM + call 2 + tagKeyM + call 2 + dgetT + big + (big + B * pathStepM + pathBaseM +
    call 3 + listM len + call 2 + ctor 1 + letIn) + case + letIn + body

/-! ## Closed forms -/

theorem fwdStepDM_eq : fwdStepDM = 28673 := by decide +kernel

/-- **The first forward answers**: `28841` a query. -/
theorem fwdIndexDM_eq : ∀ n, fwdIndexDM n = 28841 * n + 54
  | 0 => by simp only [fwdIndexDM]; price_norm
  | n + 1 => by
    rw [fwdIndexDM, fwdIndexDM_eq n, fwdStepDM_eq]
    price_norm
    ring

theorem replayStepNM_eq : replayStepNM = 70890 := by decide +kernel

/-- **The replay**: `71135` a query. -/
theorem replayNM_eq : ∀ n, replayNM n = 71135 * n + 91
  | 0 => by simp only [replayNM]; price_norm
  | n + 1 => by
    rw [replayNM, replayNM_eq n, replayStepNM_eq]
    price_norm
    ring

theorem preStepNM_eq : preStepNM = 1083482 := by decide +kernel

/-- **The preimage index**: `1083860` a path. -/
theorem preIndexNM_eq : ∀ n, preIndexNM n = 1083860 * n + 76
  | 0 => by simp only [preIndexNM]; price_norm
  | n + 1 => by
    rw [preIndexNM, preIndexNM_eq n, preStepNM_eq]
    unfold big
    price_norm
    ring

theorem replayInitNM_eq : replayInitNM = 10567 := by decide +kernel

/-- **The transcript's dictionary** on `N` queries: `O(N)`. -/
theorem transcriptIndexNM_eq (N : ℕ) : transcriptIndexNM N = 1154995 * N + 1094872 := by
  unfold transcriptIndexNM
  rw [replayNM_eq, preIndexNM_eq, replayInitNM_eq]
  price_norm
  ring

theorem pathStepM_eq : pathStepM = 466810 := by decide +kernel

theorem pathBaseM_eq : pathBaseM = 42538 := by decide +kernel

/-- **A preimage lookup**: `466810` a block of the path, `310` a byte of the message. -/
theorem preimageInNM_eq (B len : ℕ) : preimageInNM B len = 466810 * B + 310 * len + 45477 := by
  have h0 : preimageInNM 0 0 = 45477 := by decide +kernel
  have hc : cell = 310 := by decide +kernel
  have e : preimageInNM B len = pathStepM * B + cell * len + preimageInNM 0 0 := by
    unfold preimageInNM listM
    ring
  rw [e, h0, hc, pathStepM_eq]

/-! ## The models under the functions' names, for the link `f.price ≤ f.priceModel` -/

abbrev _root_.LeanVM.Extraction.AS.Direct.fwdIndexD.priceModel := @fwdIndexDM
abbrev _root_.LeanVM.Extraction.AS.Direct.replayStepN.priceModel := @replayStepNM
abbrev _root_.LeanVM.Extraction.AS.Direct.replayN.priceModel := @replayNM
abbrev _root_.LeanVM.Extraction.AS.Direct.preIndexN.priceModel := @preIndexNM
abbrev _root_.LeanVM.Extraction.AS.Direct.transcriptIndexN.priceModel := @transcriptIndexNM
abbrev _root_.LeanVM.Extraction.AS.Direct.preimageInN.priceModel := @preimageInNM

end

end LeanVM.Ram.Price.Ext
