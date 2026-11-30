module

public import X86.Pilot.NodeAggModel
public import X86.Pilot.PushKit
public import X86.Pilot.MallocKit

/-!
# `Node::__aggregate_with`'s unproved callees: their contracts

The callees no program theorem covers yet, stated over the model's `Fns` (`NodeAggModel`), each in one shape: from an
entry with `K` bytes of stack whose arguments decode (`A`), the ranges it reads and writes data memory, the written
ones apart from each other, the registry and the stack (`CPre`), it returns with its result as the model's value
(`R`), every byte outside its writes, the registry, its stack and bytes not data memory as it was, data memory outside
the blocks it frees kept (`CPost`).

- `PlanH`: `Region::plan(scheme, raw, children, None)` (`Plan`): RDI the result (96 bytes, four vectors), RSI the
  scheme, RDX:RCX the raw claims, R8:R9 the children's claim lists (48-byte `[Vec<Claim>; 2]`).
- `BSumsH`: `bytecode_sums(table, point)` (`Deferred_bytecode_sums`): RDI a fresh vector, RSI:RDX the table, RCX:R8
  the point.
- `FromSumsH`: `DeferredBytecodeClaim::from_sums(point, sums)` (`From_sums`): RDI the claim (40 bytes), RSI the
  point's header (moved), RDX:RCX the sums.
- `CellsH`: `DeferredBytecodeClaim::cells` (`Cells`): RDI a fresh vector, RSI the claim.
- `SdH`: `statement_digest(guest, lists, da, defer)` (`Statement_statement_digest`): RDI two elements, RSI the guest,
  RDX the lists, RCX the commitment (a tag byte, 32 bytes), R8 the claim.
- `DaH`: `verifier::da::digest` (`Da_digest`, proved: `F.daDigest` is pinned through this form).
- `PushCountH`, `ExtendH`: `Hints::push_count`, `Hints::extend` (`Push_count`, `Extend`), over `ADCallees.HintsAt`.
- `TaskH`: the pool's task (`New_call`, closure of `P::map_collect`): items `s..e` of the output `F.wit`.
- `BatchH`: `aggregate_deferred_claims` (`Deferred_aggregate_deferred_claims`, whose interface `ADCuts` states over
  `ADModel`): the hints and the reduced claim, `F.batch`.
- `ProveH`: `StableProver::prove` then its error mapped (`Prove_2`): the proof, `F.prove`.

The argument layouts are the binary's at the calls in `Node_aggregate_with`; the results' layouts (the region's field
order, the proof's) are drafts to be checked against each callee's proof.
-/

namespace X86.Pilot.NodeAggCallees

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel

@[expose] public section

section
variable [XHost] [AllocModel]

/-! ## Decoders -/

/-- The `n` claims of 64 bytes at `p`. -/
def claimsB (d : DataMem) (p : BitVec 64) (n : Nat) : List Claim :=
  (List.range n).map fun i => bytesAt d (p + BitVec.ofNat 64 (64 * i)) 64

/-- A vector of claims. -/
def claimsV (d : DataMem) (v : BitVec 64) : List Claim := claimsB d (ptrAt d v) (lenAt d v)

/-- A vector of words, as numbers. -/
def natsV (d : DataMem) (v : BitVec 64) : List Nat :=
  (List.range (lenAt d v)).map fun i => (word d (ptrAt d v + BitVec.ofNat 64 (8 * i))).toNat

/-- **A region at `o`**: its four vectors. -/
def RegionAt (d : DataMem) (o : BitVec 64) (r : Region) : Prop :=
  VecAt d o 64 ∧ claimsV d o = r.signers ∧ VecAt d (o + 24#64) 64 ∧ claimsV d (o + 24#64) = r.dups ∧
    VecAt d (o + 48#64) 8 ∧ natsV d (o + 48#64) = r.rawOrder ∧ VecAt d (o + 72#64) 8 ∧
    natsV d (o + 72#64) = r.slots

/-- A deferred claim at `o`: its point's vector, its value. -/
def DeferAt (d : DataMem) (o : BitVec 64) (c : Defer) : Prop :=
  VecAt d o 16 ∧ vecV d o = c.1 ∧ word128 d (o + 24#64) = c.2

/-- The DA commitment at `p`: a tag byte, then the root. -/
def daAt (d : DataMem) (p : BitVec 64) : Option Root :=
  if (d.get? p).getD 0 = 1 then some (bytesAt d (p + 1#64) 32) else none

/-- The streams' word pairs at `p`. -/
def pairsAt (d : DataMem) (p : BitVec 64) (n : Nat) : List (BitVec 64 × BitVec 64) :=
  (List.range n).map fun i => (word d (p + BitVec.ofNat 64 (16 * i)), word d (p + BitVec.ofNat 64 (16 * i + 8)))

/-- **A proof at `o`** (`verifier::Proof`): the stream (pointer at 8, length at 16), the phases (pointer at 32,
length at 56, 24-byte headers of 56-byte Merkle paths, `ToBytes.pathAt`). -/
def ProofAt (d : DataMem) (o : BitVec 64) (p : ProofV) : Prop :=
  pairsAt d (word d (o + 8#64)) (word d (o + 16#64)).toNat = p.stream ∧
    ((List.range (word d (o + 40#64)).toNat).map fun k =>
      let ph := word d (o + 32#64) + BitVec.ofNat 64 (24 * k)
      (List.range (word d (ph + 16#64)).toNat).map fun j =>
        ToBytes.pathAt d (word d (ph + 8#64) + BitVec.ofNat 64 (56 * j))) = p.phases

/-! ## The shape -/

/-- What a callee may change: its writes `wr`, the registry, its stack, bytes not data memory. -/
def Frame (K : Nat) (m : MachineData) (wr : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  InAny wr q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none

/-- **A callee's precondition**: `K` bytes of stack, the ABI's alignment, its arguments `A`, the ranges it reads
(`rd`) and writes (`wr`) mapped, the written ones apart from each other, the stack and the registry. -/
structure CPre (K : Nat) (A : MachineData → Prop) (rd wr : MachineData → List (BitVec 64 × Nat))
    (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  args : A m
  rMap : ∀ r ∈ rd m ++ wr m, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  sep : Sep (wr m ++ [(W K m, stack + K + 8), (base, size)])

/-- **A callee's postcondition**: its result `R`, every byte outside its frame as it was, data memory outside the
blocks `fr` it frees kept, the callee-saved registers kept. -/
def CPost (K : Nat) (wr fr : MachineData → List (BitVec 64 × Nat)) (R : MachineData → MachineData → Prop)
    (m m' : MachineData) : Prop :=
  R m m' ∧ SameOutside m.dmem m'.dmem (Frame K m (wr m)) ∧ SavedOut m m' (InAny (fr m))

/-- A fresh vector at `o` in `m'`: a vector whose block was not data memory in `m`. -/
def FreshVec (m m' : MachineData) (o : BitVec 64) (e : Nat) : Prop :=
  VecAt m'.dmem o e ∧ NewBlk m.dmem 0 0 (blkR m'.dmem o e)

def a1 (m : MachineData) : BitVec 64 := reg m .rdi
def a2 (m : MachineData) : BitVec 64 := reg m .rsi
def a3 (m : MachineData) : BitVec 64 := reg m .rdx
def a4 (m : MachineData) : BitVec 64 := reg m .rcx
def a5 (m : MachineData) : BitVec 64 := reg m .r8
def a6 (m : MachineData) : BitVec 64 := reg m .r9

variable (F : Fns) (K : Nat)

/-! ## `Region::plan` -/

namespace PlanH
/-- The children's lists of the scheme. -/
def lists (m : MachineData) : List (List Claim) :=
  (List.range (a6 m).toNat).map fun i => claimsV m.dmem (a5 m + BitVec.ofNat 64 (48 * i + 24 * (a2 m).toNat))
def raw (m : MachineData) : List Claim := claimsB m.dmem (a3 m) (a4 m).toNat
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a3 m, 64 * (a4 m).toNat), (a5 m, 48 * (a6 m).toNat)]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 96)]
def A (m : MachineData) : Prop := (a2 m).toNat ≤ 1 ∧ (F.plan (raw m) (lists m)).isSome
def R (m m' : MachineData) : Prop := ∃ r, F.plan (raw m) (lists m) = some r ∧ RegionAt m'.dmem (a1 m) r ∧
  ∀ o ∈ [0, 24, 48, 72], FreshVec m m' (a1 m + BitVec.ofNat 64 o) (if o < 48 then 64 else 8)
abbrev Pre := CPre K (A F) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end PlanH

/-! ## `bytecode_sums` -/

namespace BSumsH
def pt (m : MachineData) : List V := elV m.dmem (a4 m) (a5 m).toNat
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, 8 * (a3 m).toNat), (a4 m, 16 * (a5 m).toNat)]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 24)]
def R (m m' : MachineData) : Prop := FreshVec m m' (a1 m) 16 ∧ vecV m'.dmem (a1 m) = F.sums (pt m)
abbrev Pre := CPre K (fun _ => True) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end BSumsH

/-! ## `from_sums` -/

namespace FromSumsH
def pt (m : MachineData) : List V := vecV m.dmem (a2 m)
def sums (m : MachineData) : List V := elV m.dmem (a3 m) (a4 m).toNat
def rd (m : MachineData) : List (BitVec 64 × Nat) :=
  [(a2 m, 24), blkR m.dmem (a2 m) 16, (a3 m, 16 * (a4 m).toNat)]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 40)]
def A (m : MachineData) : Prop := VecAt m.dmem (a2 m) 16 ∧ 10 ≤ lenAt m.dmem (a2 m) ∧ (a4 m).toNat = 1024
def R (m m' : MachineData) : Prop :=
  DeferAt m'.dmem (a1 m) (pt m, F.value (pt m) (sums m)) ∧ ptrAt m'.dmem (a1 m) = ptrAt m.dmem (a2 m)
abbrev Pre := CPre K A rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end FromSumsH

/-! ## `DeferredBytecodeClaim::cells` -/

namespace CellsH
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, 40), blkR m.dmem (a2 m) 16]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 24)]
def A (m : MachineData) : Prop := VecAt m.dmem (a2 m) 16
def R (m m' : MachineData) : Prop := FreshVec m m' (a1 m) 16 ∧
  vecV m'.dmem (a1 m) = F.dcells (vecV m.dmem (a2 m), word128 m.dmem (a2 m + 24#64))
abbrev Pre := CPre K A rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end CellsH

/-! ## `statement_digest` -/

namespace SdH
def rd (m : MachineData) : List (BitVec 64 × Nat) :=
  [(a2 m, 160), (a3 m, 48), (a4 m, 33), (a5 m, 40), blkR m.dmem (a5 m) 16, blkR m.dmem (a3 m) 64,
    blkR m.dmem (a3 m + 24#64) 64]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 32)]
def A (m : MachineData) : Prop := VecAt m.dmem (a3 m) 64 ∧ VecAt m.dmem (a3 m + 24#64) 64 ∧ VecAt m.dmem (a5 m) 16
def R (m m' : MachineData) : Prop :=
  elV m'.dmem (a1 m) 2 = F.digest (claimsV m.dmem (a3 m)) (claimsV m.dmem (a3 m + 24#64)) (daAt m.dmem (a4 m))
    (vecV m.dmem (a5 m), word128 m.dmem (a5 m + 24#64))
abbrev Pre := CPre K A rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end SdH

/-! ## `da::digest` -/

namespace DaH
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, 33)]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 32)]
def R (m m' : MachineData) : Prop := bytesAt m'.dmem (a1 m) 32 = F.daDigest (daAt m.dmem (a2 m))
abbrev Pre := CPre K (fun _ => True) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end DaH

/-! ## `Hints::push_count`, `Hints::extend` -/

namespace PushCountH
def name (m : MachineData) : List UInt8 := bytesAt m.dmem (a2 m) (a3 m).toNat
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, (a3 m).toNat)]
def wr (hs : List Strm) (m : MachineData) : List (BitVec 64 × Nat) := (a1 m, 24) :: hBlksOf m.dmem (a1 m) hs
def A (hs : List Strm) (m : MachineData) : Prop := HintsAt m.dmem (a1 m) hs ∧ hs.length < 2 ^ 32
def R (hs : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (a1 m) (hPush hs (name m) [F.count (a4 m).toNat])
abbrev Pre (hs : List Strm) := CPre K (A hs) rd (wr hs)
abbrev Post (hs : List Strm) := CPost K (wr hs) (fun m => hBlksOf m.dmem (a1 m) hs) (R F hs)
end PushCountH

namespace ExtendH
def wr (hs os : List Strm) (m : MachineData) : List (BitVec 64 × Nat) :=
  (a1 m, 24) :: (a2 m, 24) :: hBlksOf m.dmem (a1 m) hs ++ hBlksOf m.dmem (a2 m) os
def A (hs os : List Strm) (m : MachineData) : Prop := HintsAt m.dmem (a1 m) hs ∧ HintsAt m.dmem (a2 m) os
def R (hs os : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (a1 m) (hExt hs os) ∧ HintsAt m'.dmem (a2 m) (os.map fun s => (s.1, []))
abbrev Pre (hs os : List Strm) := CPre K (A hs os) (fun _ => []) (wr hs os)
abbrev Post (hs os : List Strm) := CPost K (wr hs os)
  (fun m => hBlksOf m.dmem (a1 m) hs ++ hBlksOf m.dmem (a2 m) os) (R hs os)
end ExtendH

/-! ## The pool's task -/

namespace TaskH
/-- Item `i`'s slot: a `Result<(Vec<F128>, Hints), AggregateError>` of 48 bytes in the output at the closure's word
`72`; `Ok` holds the point's vector at 0 and the hints at 24. -/
def slot (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (a1 m + 72#64) + BitVec.ofNat 64 (48 * i)
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(slot m (a2 m).toNat, 48 * ((a3 m).toNat - (a2 m).toNat))]
def R (m m' : MachineData) : Prop := ∀ i, (a2 m).toNat ≤ i → i < (a3 m).toNat →
  match F.wit i with
  | some (p, hs) =>
    FreshVec m m' (slot m i) 16 ∧ vecV m'.dmem (slot m i) = p ∧ HintsAt m'.dmem (slot m i + 24#64) hs
  | none => True
abbrev Pre := CPre K (fun _ => True) (fun _ => []) wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end TaskH

/-! ## `aggregate_deferred_claims` -/

namespace BatchH
def pis (m : MachineData) : List (List V) :=
  (List.range (a5 m).toNat).map fun i => elV m.dmem (a4 m + BitVec.ofNat 64 (32 * i)) 2
def cls (m : MachineData) : List Defer :=
  (List.range (word m.dmem (rspOf m + 8#64)).toNat).map fun i =>
    (vecV m.dmem (a6 m + BitVec.ofNat 64 (40 * i)), word128 m.dmem (a6 m + BitVec.ofNat 64 (40 * i + 24)))
def sv (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + 16#64)
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 64), (sv m, 24), blkR m.dmem (sv m) 16]
def A (m : MachineData) : Prop := VecAt m.dmem (sv m) 16 ∧ (F.batch (pis m) (cls m) (vecV m.dmem (sv m))).isSome
def R (m m' : MachineData) : Prop := ∃ hs c, F.batch (pis m) (cls m) (vecV m.dmem (sv m)) = some (hs, c) ∧
  HintsAt m'.dmem (a1 m) hs ∧ DeferAt m'.dmem (a1 m + 24#64) c
abbrev Pre := CPre K (A F) (fun _ => []) wr
abbrev Post := CPost K wr (fun m => [blkR m.dmem (sv m) 16]) (R F)
end BatchH

/-! ## `prove` -/

namespace ProveH
/-- The hints, passed as a slice (RDX:RCX): any vector header naming it. -/
def HsAt (m : MachineData) (s : List Strm) : Prop :=
  ∃ v, ptrAt m.dmem v = a3 m ∧ lenAt m.dmem v = (a4 m).toNat ∧ HintsAt m.dmem v s
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 120)]
def A (m : MachineData) : Prop := ∃ s, HsAt m s ∧ (F.prove s (elV m.dmem (a5 m) 2) (a6 m).toNat).isSome
def R (m m' : MachineData) : Prop := ∃ s p, HsAt m s ∧
  F.prove s (elV m.dmem (a5 m) 2) (a6 m).toNat = some p ∧ ProofAt m'.dmem (a1 m) p
abbrev Pre := CPre K (A F) (fun m => [(a5 m, 32)]) wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end ProveH

end

end

end X86.Pilot.NodeAggCallees
