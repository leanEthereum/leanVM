module

public import X86.Pilot.NodeAggCallees
public import X86.Pilot.GPow
public import X86.Pilot.DropCall2Program

/-!
# `Node::__aggregate_with`: the contract

`aggregation::node::__aggregate_with::<StableProver>` as `fv_entry::prove` calls it (`Node_aggregate_with`, blobs
`None` and `OutputClaims::All` folded in by LTO). Arguments: RDI the result's slot (232 bytes), RSI the guest
(`Program`: the stacked bytecode's pointer at 112 and length at 120, the Fiat-Shamir IV's 32 bytes at 128), RDX:RCX
the children (160 bytes each: the claims' leanXMSS vector at 0 and leanSPHINCS vector at 24, of 64-byte claims, the
DA commitment's tag at 48 and root at 49; the proof at 88, its point's vector at 88), R8 and R9 the raw leanXMSS and
leanSPHINCS vectors' headers (moved in: 2468- and 7804-byte signers, each the key's 32 bytes then the message's),
`log_inv_rate` at `RSP + 8`.

The result (`Ok`): the claims at 0 (the two vectors of 64-byte claims, the commitment's tag at 48 and root at 49),
the `AggregateProof` at 88 (the point's vector, then the `verifier::Proof` at 112), the prover's statistics at 160.
These are the layouts `ToBytes2` and `ToBytes` read (`self` the slot, and the slot plus 88), so the bridge's
`claimsOf` and `aggProofOf` of the machine with RSI at those addresses read `OutAt`'s values.

`inOf m` reads the model's input, `progV F m.dmem (gP m)` the guest as `prove` reads it; `Pre` assumes the Rust's
success (`run` of them is a value, the caller's `fvProve ≠ .error .prove`), so every error exit is refuted. `F` is
the callees' models: `count` pinned to `g_pow` here (`FnsOk`), the others by their contracts (`NodeAggCallees`,
hypotheses of the proof). `PreX` is what the callees' contracts need beyond the node's own reads: the loaded image,
the labels, the bytes the guest and the children's proofs are read through apart from the node's writes. `K` is the
stack below the return address, `Kc` the callees'.
-/

namespace X86.Pilot.NodeAggDefs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees

@[expose] public section

section
variable [XHostV] [AllocModel]

/-! ## The entry's values -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def gP (m : MachineData) : BitVec 64 := reg m .rsi
def chP (m : MachineData) : BitVec 64 := reg m .rdx
def nCh (m : MachineData) : Nat := (reg m .rcx).toNat
def rxH (m : MachineData) : BitVec 64 := reg m .r8
def rsH (m : MachineData) : BitVec 64 := reg m .r9
def rate (m : MachineData) : Nat := (word m.dmem (rspOf m + 8#64)).toNat

/-- The stacked bytecode's pointer and length. -/
def tblP (m : MachineData) : BitVec 64 := word m.dmem (gP m + 112#64)
def nTbl (m : MachineData) : Nat := (word m.dmem (gP m + 120#64)).toNat

/-- Child `i`. -/
def chA (m : MachineData) (i : Nat) : BitVec 64 := chP m + BitVec.ofNat 64 (160 * i)

def childOf (m : MachineData) (i : Nat) : ChildV where
  xmss := claimsV m.dmem (chA m i)
  sphincs := claimsV m.dmem (chA m i + 24#64)
  da := daAt m.dmem (chA m i + 48#64)
  point := vecV m.dmem (chA m i + 88#64)

/-- Raw signer `j`'s claim: the first 64 bytes of its element. -/
def rawClaims (d : DataMem) (v : BitVec 64) (e : Nat) : List Claim :=
  (List.range (lenAt d v)).map fun j => bytesAt d (ptrAt d v + BitVec.ofNat 64 (e * j)) 64

/-- Raw signer `j`'s element: its `e` bytes. -/
def rawEls (d : DataMem) (v : BitVec 64) (e : Nat) : List (List UInt8) :=
  (List.range (lenAt d v)).map fun j => bytesAt d (ptrAt d v + BitVec.ofNat 64 (e * j)) e

/-- The stacked bytecode's words. -/
def tblWords (m : MachineData) : List (BitVec 64) :=
  (List.range (nTbl m)).map fun i => word m.dmem (tblP m + BitVec.ofNat 64 (8 * i))

/-- **The model's input** at the entry. -/
def inOf (m : MachineData) : In where
  rate := rate m
  nTable := nTbl m
  iv := bytesAt m.dmem (gP m + 128#64) 32
  table := tblWords m
  nOps := lenAt m.dmem (gP m)
  children := (List.range (nCh m)).map (childOf m)
  proofs := (List.range (nCh m)).map fun i => proofOf m.dmem (chA m i + 112#64)
  xmss := rawClaims m.dmem (rxH m) 2468
  sphincs := rawClaims m.dmem (rsH m) 7804
  xmssEl := rawEls m.dmem (rxH m) 2468
  sphincsEl := rawEls m.dmem (rsH m) 7804

/-- `g_pow(n)`, as its contract states it on the entry's memory. -/
def gpowAt (m : MachineData) (n : Nat) : BitVec 64 :=
  GPow.gpowM { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) }

/-- The models pinned here: `count` is `g_pow`'s word. -/
structure FnsOk (m : MachineData) (F : Fns) : Prop where
  count : ∀ n < 2 ^ 32, F.count n = ADModel.ofW (gpowAt m n)

/-- The streams' names and their labels (`.Lanon.7a49…` items): `meta` (4), `fs_seed` (5), `signers_split` (17),
`claims` (22), `dup_claims` (21), `raw_index` and `sp_raw_index` (through the table at 6 and 7), `child_meta` (13),
`child_mono` (18), `child_claim_gap` (20), `child_claim_index` (19), `child_defer` (14), `child_da` (15),
`leaf_defer` (8), `da_pick` (12). -/
def nameLabels : List (String × String) :=
  [("meta", "4"), ("fs_seed", "5"), ("signers_split", "17"), ("claims", "22"), ("dup_claims", "21"),
    ("child_meta", "13"), ("child_mono", "18"), ("child_claim_gap", "20"), ("child_claim_index", "19"),
    ("child_defer", "14"), ("child_da", "15"), ("leaf_defer", "8"), ("da_pick", "12")]

def labA (k : String) : BitVec 64 := (Labels.label (".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced." ++ k)).toBitVec

/-- The names' bytes at their labels (the image's). -/
def NamesAt (d : DataMem) : Prop := ∀ p ∈ nameLabels, bytesAt d (labA p.2) (nm p.1).length = nm p.1

/-- The raw vectors' blocks, freed by the function. -/
def rawBlks (m : MachineData) : List (BitVec 64 × Nat) := [blkR m.dmem (rxH m) 2468, blkR m.dmem (rsH m) 7804]

/-- The read-only ranges: the guest, the table, the children, each child's vectors' blocks, the raw headers. -/
def roL (m : MachineData) : List (BitVec 64 × Nat) :=
  [(gP m, 160), (tblP m, 8 * nTbl m), (chP m, 160 * nCh m), (rxH m, 24), (rsH m, 24)] ++
    (List.range (nCh m)).flatMap fun i =>
      [blkR m.dmem (chA m i) 64, blkR m.dmem (chA m i + 24#64) 64, blkR m.dmem (chA m i + 88#64) 16]

/-- The ranges the function may write: the slot, the stack below the return address, the stack argument, the raw
blocks, the registry. -/
def wrL (K : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(outOf m, 232), (W K m, stack + K + 8), (rspOf m + 8#64, 16)] ++ rawBlks m ++ [(base, size)]

/-! ## The contract -/

/-- A range read past the entry: data memory, not wrapping, apart from every writable range. -/
def RoOk (K : Nat) (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ w ∈ wrL K m, r.2 ≠ 0 → w.2 ≠ 0 → Apart r.1 r.2 w.1 w.2

/-- **What the callees need beyond the node's reads**: the loaded image at the binary's addresses, apart from the
writable ranges; the labels below `2 ^ 32`; the guest's bytes (`guestFoot`) and each child's proof's (`proofFoot`)
read-only. -/
structure PreX (K : Nat) (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  bin : X86.Code.image.AtBinary
  lab : LabelsLow
  imgA : ImgApart (wrL K m)
  gFoot : ∀ r ∈ guestFoot m.dmem (gP m), RoOk K m r
  pFoot : ∀ i < nCh m, ∀ r ∈ proofFoot m.dmem (chA m i + 112#64), RoOk K m r

/-- **The precondition.** -/
structure Pre (K Kc : Nat) (F : Fns) (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  kLo : 1424 + Kc ≤ K
  aMap : Mapped m.dmem (rspOf m + 8#64) 16 ∧ NoWrap (rspOf m + 8#64) 16
  /-- The stack argument's end is an address. -/
  aLt : (rspOf m).toNat + 24 ≤ 2 ^ 64
  oMap : Mapped m.dmem (outOf m) 232 ∧ NoWrap (outOf m) 232
  wSep : Sep (wrL K m)
  roMap : ∀ r ∈ roL m, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  roSep : ∀ r ∈ roL m, ∀ w ∈ wrL K m, r.2 ≠ 0 → w.2 ≠ 0 → Apart r.1 r.2 w.1 w.2
  /-- The read-only ranges are distinct objects: the guest, the table, the children, the raw headers, the children's
  vectors' blocks. -/
  roAll : Sep (roL m)
  /-- Each child's DA commitment is a valid `Option`: its tag byte 0 or 1. -/
  tags : ∀ i < nCh m, (m.dmem.get? (chA m i + 48#64)).getD 0 ≤ 1
  vecs : VecAt m.dmem (rxH m) 2468 ∧ VecAt m.dmem (rsH m) 7804 ∧ ∀ i < nCh m, VecAt m.dmem (chA m i) 64 ∧
    VecAt m.dmem (chA m i + 24#64) 64 ∧ VecAt m.dmem (chA m i + 88#64) 16
  names : NamesAt m.dmem
  df : m.df = false
  /-- The table: `2^vars` words (`bytecode_vars` is its length's trailing zeros). -/
  pow2 : nTbl m = 2 ^ vars (inOf m)
  fok : FnsOk m F
  x : PreX K m
  /-- The Rust's success. -/
  ok : (run F (progV F m.dmem (gP m)) (inOf m)).isSome

/-- **The result at `o`** holds `r`: the claims, the DA commitment, the point, the proof. -/
def OutAt (d : DataMem) (o : BitVec 64) (r : Out) : Prop :=
  VecAt d o 64 ∧ claimsV d o = r.xmss ∧ VecAt d (o + 24#64) 64 ∧ claimsV d (o + 24#64) = r.sphincs ∧
    daAt d (o + 48#64) = r.da ∧ VecAt d (o + 88#64) 16 ∧ vecV d (o + 88#64) = r.point ∧
    ProofAt d (o + 112#64) r.proof

/-- The drop glues the caller runs on the result: `AggregateClaims`' (`self` the slot) and `AggregateProof`'s (`self`
the slot plus 88). -/
def claimsDrop : DropCall.Callee := DropVec2.vec2C
def proofDrop : DropCall.Callee :=
  DropCallSeq.seqCallee2 DropCallSeq.aggProof aggProofC aggProof_off aggProof_ao aggProof_hC

/-- **A drop ready on the result** at `self`: at any machine with RDI `self`, the result's memory, DF clear and a stack
window (`C.K + 8` bytes from `RSP - C.K`) not wrapping, apart from the registry and the slot, data memory at the entry
outside the raw blocks, the drop's precondition holds, and the blocks it frees were not data memory at the entry. -/
def DropReady (C : DropCall.Callee) (m m' : MachineData) (self : BitVec 64) : Prop :=
  ∀ d : MachineData, reg d .rdi = self → d.dmem = m'.dmem → d.df = false → C.K ≤ (rspOf d).toNat →
    NoWrap (rspOf d - BitVec.ofNat 64 C.K) (C.K + 8) → Apart (rspOf d - BitVec.ofNat 64 C.K) (C.K + 8) base size →
    Apart (rspOf d - BitVec.ofNat 64 C.K) (C.K + 8) (outOf m) 232 →
    (∀ i < C.K + 8, (m.dmem.get? (rspOf d - BitVec.ofNat 64 C.K + BitVec.ofNat 64 i)).isSome ∧
      ¬InAny (rawBlks m) (rspOf d - BitVec.ofNat 64 C.K + BitVec.ofNat 64 i)) →
    C.Q d ∧ ∀ b ∈ C.blk d, ∀ t < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 t) = none

/-- **The postcondition**: the result is the model's; every byte outside the writable ranges and bytes not data
memory as it was; data memory outside the raw blocks kept, the callee-saved registers kept; the registry's entries
for data memory outside the raw blocks kept; the result's two drop glues ready (`DropReady`). -/
def Post (K : Nat) (F : Fns) (m m' : MachineData) : Prop :=
  (∃ o, run F (progV F m.dmem (gP m)) (inOf m) = some o ∧ OutAt m'.dmem (outOf m) o) ∧
    SameOutside m.dmem m'.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧
    SavedOut m m' (InAny (rawBlks m)) ∧
    (∀ q, (m.dmem.get? q).isSome → ¬InAny (rawBlks m) q → live m'.dmem q = live m.dmem q) ∧
    DropReady claimsDrop m m' (outOf m) ∧ DropReady proofDrop m m' (outOf m + 88#64)

end

end

end X86.Pilot.NodeAggDefs
